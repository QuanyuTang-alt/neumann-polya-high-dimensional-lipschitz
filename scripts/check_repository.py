"""Check the repository layout, Lean import closure and statement-only holes.

Run from a Git checkout using Python 3.9 or newer. Lean, the axiom audit and
Comparator do the mathematical checks. This script only checks source hygiene.
"""

from pathlib import Path
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TARGETS = ["NeumannPolya.sharpIndices", "NeumannPolya.sharpGoal", "NeumannPolya.spectrum"]
BLOCKED = re.compile(r"\b(?:admit|sorry|sorryAx|native_decide|ofReduceBool)\b|^\s*(?:(?:private|public|unsafe) )*axioms?\b", re.M)
HEADER = re.compile(r"^(?:(?:\s+)|(?:--[^\n]*\n)|(?:/-(?![!/]).*?-/))*module\s", re.S)
IMPORT = re.compile(r"^(?:public |meta )*import (?:all )?([\w.']+)", re.M)
FORBIDDEN_SUFFIXES = {
    ".tex", ".pdf", ".zip", ".tgz", ".tar", ".gz", ".7z", ".rar", ".olean",
    ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace",
    ".ir", ".log", ".ndjson", ".private", ".server",
}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    raw = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT
    )
    files = sorted(Path(s.decode()) for s in raw.split(b"\0") if s)
    required = {"Challenge.lean", "Solution.lean", "comparator.json", "formalization.yaml",
                "lakefile.lean", "lake-manifest.json", "lean-toolchain", "README.md", "LICENSE",
                "PROOF_GUIDE.md", "NOTICE", "verification/Audit.lean", "scripts/audit.py",
                ".github/workflows/ci.yml"}
    check(required <= {str(p) for p in files}, "Missing a required project file.")
    for doc in ["README.md", "PROOF_GUIDE.md"]:
        for target in re.findall(r"\]\(([^)#]+)\)", (ROOT / doc).read_text(encoding="utf-8")):
            check(target.startswith("https://") or Path(target) in files,
                  f"Untracked link {target} in {doc}")
    check(Path("lakefile.toml") not in files, "More than one Lakefile.")
    check(sum((ROOT / p).stat().st_size for p in files) <= 500 * 2**20, "Snapshot over 500 MiB.")
    check((ROOT / "formalization.yaml").stat().st_size <= 256 * 1024, "Metadata over 256 KiB.")
    config = json.loads((ROOT / "comparator.json").read_text())
    check(config == {"challenge_module": "Challenge", "solution_module": "Solution",
                     "theorem_names": TARGETS, "definition_names": [],
                     "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]},
          "Unexpected Comparator settings.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        check(pkg["type"] == "git" and re.fullmatch("[a-f0-9]{40}", pkg["rev"])
              and re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", pkg["url"]),
              f"Check the pin for {pkg['name']}.")
    deps = {}
    sources = {}
    size = 0
    longest = 0
    for p in files:
        path = ROOT / p
        check(path.is_file() and not path.is_symlink(), f"Non-regular file {p}")
        check(p.suffix.lower() not in FORBIDDEN_SUFFIXES
              and p.parts[0] not in {".lake", ".gitmodules", "research", "manuscript"},
              f"Excluded file {p}")
        text = path.read_text(encoding="utf-8")
        check(not text.startswith("version https://git-lfs.github.com/spec/"), f"LFS pointer at {p}")
        if p.suffix != ".lean":
            continue
        lines = text.count("\n") + int(bool(text) and not text.endswith("\n"))
        size += lines
        longest = max(longest, lines)
        check(lines <= 10000, f"Over 10,000 lines in {p}")
        if p.name != "lakefile.lean":
            check(HEADER.match(text), f"Missing module header in {p}")
        if p == Path("Challenge.lean"):
            check(path.stat().st_size <= 100 * 1024 and lines <= 1000,
                  "Challenge exceeds the hard limit.")
            check(BLOCKED.findall(text) == ["sorry"] * len(TARGETS),
                  "Unexpected statement holes.")
            check(text.count(" := by\n  sorry\n") == len(TARGETS),
                  "Expected a separate statement placeholder per theorem.")
        else:
            error = BLOCKED.search(text)
            if error:
                raise SystemExit(f"{p}:{text.count(chr(10), 0, error.start())+1}: {error[0]}")
        if p.name == "lakefile.lean" or p.parts[0] == "verification":
            continue
        mod = ".".join(p.with_suffix("").parts)
        deps[mod] = IMPORT.findall(text)
        sources[mod] = text
    check(deps["Challenge"] and all(d.startswith("Mathlib.") for d in deps["Challenge"]),
          "The statement must be independent of the proof project.")
    work = ["Solution"]
    seen = set()
    while work:
        m = work.pop()
        if m in seen or m.startswith("Mathlib."):
            continue
        check(m != "Challenge" and m in deps, f"Unexpected proof import {m}")
        seen.add(m)
        work.extend(deps[m])
    check(seen == set(sources) - {"Challenge"}, "Unreachable project sources.")
    for name in TARGETS:
        pattern = rf"^theorem {name.split('.')[-1]}\b.*? := by\n"
        pair = [re.findall(pattern, sources[m], flags=re.S | re.M) for m in ["Challenge", "Solution"]]
        check(len(pair[0]) == 1 and pair[0] == pair[1], f"Check statement of {name}")
    print(f"Checked {len(files)} files, {len(seen)} proof modules, {size} Lean lines.")
    print(f"Longest Lean file has {longest} lines. Challenge imports only Mathlib.")
    print("No proof holes or added axioms in the proof sources.")


if __name__ == "__main__":
    main()

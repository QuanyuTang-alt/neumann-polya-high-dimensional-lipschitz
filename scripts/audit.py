"""Check the transitive axiom dependencies of all project declarations with Lean."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    sources = [ROOT / "HighDimensionalNeumannPolya.lean"]
    for folder in ["NeumannProduct", "HighDimensionalNeumannPolya"]:
        sources.extend(sorted((ROOT / folder).rglob("*.lean")))
    modules = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources]
    text = (ROOT / "verification" / "Audit.lean").read_text(encoding="utf-8")
    marker = "import all Solution\n"
    if text.count(marker) != 1:
        raise SystemExit("Expected one full import of Solution in the audit.")
    already = set(re.findall(r"^import all ([\w.]+)$", text, flags=re.M))
    imports = "".join(f"import all {m}\n" for m in modules if m not in already)
    # Import private constants for this diagnostic only. No proof imports the audit.
    text = text.replace(marker, marker + imports)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as scratch:
        driver = Path(scratch) / "FullAudit.lean"
        driver.write_text(text, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", str(driver)],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
    sys.stdout.write(result.stdout)
    if result.returncode != 0:
        raise SystemExit(result.returncode)
    summary = re.search(
        r"Audited (\d+) declarations in (\d+) project modules, (\d+) private names",
        result.stdout,
    )
    if not summary or int(summary[2]) != len(modules) + 1 or int(summary[3]) == 0:
        raise SystemExit("Incomplete audit of the project modules or private declarations.")


if __name__ == "__main__":
    main()

module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Neumann Pólya inequality on Lipschitz domains in sufficiently high dimensions

Theorems 1.1 and 1.2 of Xiang He, Quanyu Tang, and Zuoqin Wang, with a
companion statement identifying the min–max levels with the weak Neumann spectrum.
This is the Mathlib-only statement file for Comparator. The proofs are
in `Solution.lean`, independently of this file.

The domain is open by type. Nonemptiness, connectedness, boundedness and
the local graph condition are the only other domain requirements. There
is no bound on the chart constants common to different domains.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped ENNReal Distributions InnerProductSpace

namespace NeumannPolya

/-- Real Euclidean space with its usual norm and Lebesgue measure. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The horizontal coordinates when the vertical axis is the k-th axis. -/
def horizontal (k : Fin d) (x : Point d) : EuclideanSpace ℝ {i : Fin d // i ≠ k} :=
  WithLp.toLp 2 (fun i => x i.val)

/-- A bounded connected Lipschitz domain. `IsConnected` includes
nonemptiness. At each boundary point a translation and an orthogonal
map put the domain locally above a Lipschitz graph. -/
def IsDomain (Ω : Opens (Point d)) : Prop :=
  IsConnected (Ω : Set (Point d)) ∧ Bornology.IsBounded (Ω : Set (Point d)) ∧
  ∀ p ∈ frontier (Ω : Set (Point d)),
    ∃ (e : Point d ≃ₗᵢ[ℝ] Point d) (k : Fin d) (r : ℝ) (K : NNReal)
      (g : EuclideanSpace ℝ {i : Fin d // i ≠ k} → ℝ),
      0 < r ∧ g 0 = 0 ∧ LipschitzOnWith K g (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g (horizontal k (e (x - p))) < (e (x - p)) k

/-- The complex L² space on Ω, modulo equality almost everywhere. -/
abbrev L2 (Ω : Opens (Point d)) := Lp ℂ 2 (volume.restrict (Ω : Set (Point d)))

/-- Vectors of d L² functions, with the sum of the squared component norms. -/
abbrev Grad (Ω : Opens (Point d)) := PiLp 2 (fun _ : Fin d => L2 Ω)

/-- A function and its candidate gradient. -/
abbrev Pair (Ω : Opens (Point d)) := WithLp 2 (L2 Ω × Grad Ω)

/-- Weak derivatives, tested against smooth compactly supported real
functions. The identities hold in ℂ, hence test both real and imaginary parts. -/
def IsWeakGradient (Ω : Opens (Point d)) (u : L2 Ω) (g : Grad Ω) : Prop :=
  ∀ (i : Fin d) (φ : 𝓓(Ω, ℝ)),
    (∫ x in (Ω : Set (Point d)), (fderiv ℝ φ x (EuclideanSpace.single i 1)) • u x) =
    -(∫ x in (Ω : Set (Point d)), φ x • g i x)

/-- H¹(Ω) represented by pairs (u, ∇u). The set being spanned is already
a subspace, as confirmed by `spectrum`. There is no zero trace condition. -/
def formDomain (Ω : Opens (Point d)) : Submodule ℂ (Pair Ω) :=
  Submodule.span ℂ {z | IsWeakGradient Ω z.fst z.snd}

/-- The Neumann min–max value on (j+1)-dimensional complex subspaces
of H¹. For z = (u, ∇u) the quotient is ∫|∇u|² / ∫|u|². -/
def level (Ω : Opens (Point d)) (j : ℕ) : ℝ≥0∞ :=
  ⨅ S : {S : Submodule ℂ (formDomain Ω) //
      FiniteDimensional ℂ S ∧ Module.finrank ℂ S = j + 1},
    ⨆ u : {u : S.val // u ≠ 0},
      let z : Pair Ω := u.val.val.val
      ENNReal.ofReal (‖z.snd‖ ^ 2 / ‖z.fst‖ ^ 2)

/-- The j-th Neumann eigenvalue, starting at j = 0.
Finiteness and the multiplicity convention are part of `spectrum`. -/
def mu (Ω : Opens (Point d)) (j : ℕ) : ℝ := (level Ω j).toReal

/-- The weak Neumann eigenspace at s, including the zero vector.
The form equation tests against every H¹ function. -/
def eigenspace (Ω : Opens (Point d)) (s : ℝ) : Set (L2 Ω) :=
  {u | ∃ g, IsWeakGradient Ω u g ∧ ∀ v h, IsWeakGradient Ω v h →
    ⟪h, g⟫_ℂ = ⟪v, (s : ℂ) • u⟫_ℂ}

/-- The strict count, including index zero and counting repetitions. -/
def N (Ω : Opens (Point d)) (E : ℝ) : ℕ := {j : ℕ | mu Ω j < E}.ncard

/-- Lebesgue volume in real units. -/
def vol (Ω : Opens (Point d)) : ℝ := (volume (Ω : Set (Point d))).toReal

/-- Volume of the Euclidean unit ball. -/
def omega (d : ℕ) : ℝ := (volume (Metric.ball (0 : Point d) 1)).toReal

/-- The Weyl term. The exponent is real, also for odd d. -/
def W (Ω : Opens (Point d)) (E : ℝ) : ℝ :=
  omega d * vol Ω / (2 * Real.pi) ^ d * E ^ ((d : ℝ) / 2)

/-- Fraction of heat lost from Ω in the whole space at time t = d/(8E).
By Plancherel the integral is the heat content of the indicator.
Mathlib uses the Fourier phase −2πi x·ξ, hence the factor 4π². -/
def alpha (Ω : Opens (Point d)) (hΩ : IsDomain Ω) (E : ℝ) : ℝ :=
  let χ : Lp (α := Point d) ℂ 2 volume :=
    indicatorConstLp 2 Ω.isOpen.measurableSet hΩ.2.1.measure_lt_top.ne (1 : ℂ)
  let t := (d : ℝ) / (8 * E)
  1 - (∫ ξ, Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) * ‖(𝓕 χ : Lp (α := Point d) ℂ 2 volume) ξ‖ ^ 2) / vol Ω

/-- Spectral conventions in Section 1. The levels are finite and tend
to infinity. Zero is simple. Each eigenspace at a nonnegative value s
has an orthonormal basis indexed by exactly the occurrences of s. -/
theorem spectrum (d : ℕ) (hd : 2 ≤ d) (Ω : Opens (Point d)) (hΩ : IsDomain Ω) :
    (∀ z : Pair Ω, z ∈ formDomain Ω ↔ IsWeakGradient Ω z.fst z.snd) ∧
    (∀ j, level Ω j ≠ ∞) ∧ mu Ω 0 = 0 ∧ 0 < mu Ω 1 ∧
    Monotone (mu Ω) ∧ Tendsto (mu Ω) atTop atTop ∧
    (∀ E, {j : ℕ | mu Ω j < E}.Finite) ∧
    ∀ s : ℝ, 0 ≤ s → ∃ e : {j : ℕ // mu Ω j = s} → L2 Ω,
      Orthonormal ℂ e ∧ (Submodule.span ℂ (Set.range e) : Set (L2 Ω)) = eigenspace Ω s := by
  sorry

/-- Theorem 1.1 (`sharp:indices`). The dimension threshold works for
all bounded Lipschitz domains and every positive index at once. -/
theorem sharpIndices :
    ∃ dStar : ℕ, 2 ≤ dStar ∧ ∀ d : ℕ, dStar ≤ d →
      ∀ Ω : Opens (Point d), IsDomain Ω → ∀ j : ℕ, 1 ≤ j →
        mu Ω j < 4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * vol Ω)) ^ (2 / (d : ℝ)) := by
  sorry

/-- Theorem 1.2 (`sharp:goal`). For each 0 < c < 1 the threshold
depends only on c. The second comparison is strict. -/
theorem sharpGoal :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ (Ω : Opens (Point d)) (hΩ : IsDomain Ω), ∀ E : ℝ, 0 < E →
        (1 + c * alpha Ω hΩ E) * W Ω E ≤ (N Ω E : ℝ) ∧
        W Ω E < (1 + c * alpha Ω hΩ E) * W Ω E := by
  sorry

end NeumannPolya

module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.CStarAlgebra.Classes

public import HighDimensionalNeumannPolya

/-! # Proofs of the independently stated Neumann Pólya inequalities

The definitions agree with the Mathlib-only Challenge. The bridge
lemmas connect its min–max description to the spectral construction. -/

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

namespace Bridge

open HighDimensionalNeumannPolya

/-- Pack exactly the geometric data of the statement into the domain
used to construct the compact resolvent. -/
def domain (Ω : Opens (Point d)) (hΩ : IsDomain Ω) : LipschitzDomain d :=
  ⟨Ω, hΩ.1, hΩ.2.1, hΩ.2.2⟩

/-- Each dimension under consideration has domains satisfying these hypotheses. -/
theorem ball {d : ℕ} (hd : 0 < d) (x : Point d) {r : ℝ} (hr : 0 < r) :
    IsDomain (d := d) ⟨Metric.ball x r, Metric.isOpen_ball⟩ :=
  (NeumannProduct.isBoundedLipschitzDomain_ball hd x hr).2

variable (Ω : Opens (Point d))

theorem graph_eq : formDomain Ω = ComplexNeumann.Sobolev Ω := by
  change Submodule.span ℂ (ComplexNeumann.Sobolev Ω : Set (ComplexNeumann.Ambient Ω)) = _
  exact Submodule.span_eq _

theorem level_eq (j : ℕ) : level Ω j = ComplexNeumann.variationalLevel Ω j := by
  let minMax (V : Submodule ℂ (Pair Ω)) :=
    ⨅ S : {S : Submodule ℂ V // FiniteDimensional ℂ S ∧ Module.finrank ℂ S = j + 1},
      ⨆ u : {u : S.val // u ≠ 0},
        let z : Pair Ω := u.val.val.val
        ENNReal.ofReal (‖z.snd‖ ^ 2 / ‖z.fst‖ ^ 2)
  refine (congrArg minMax (graph_eq Ω)).trans ?_
  unfold minMax
  unfold ComplexNeumann.variationalLevel ComplexNeumann.upperRayleigh ComplexNeumann.rayleigh
  simp_rw [ComplexNeumann.energySq_eq_norm_sq, ComplexNeumann.massSq_eq_norm_sq]
  rfl

/-- The H¹ min–max levels are exactly the ordered eigenvalues of the
operator defined by the closed gradient form. -/
theorem mu_eq (hΩ : IsDomain Ω) (hd : 0 < d) : mu Ω = (domain Ω hΩ).mu := by
  funext j
  rw [mu, level_eq]
  change (ComplexNeumann.variationalLevel (domain Ω hΩ).domain j).toReal = _
  rw [(domain Ω hΩ).variationalLevel_eq_mu hd, ENNReal.toReal_ofReal
    ((domain Ω hΩ).mu_nonneg hd j)]

theorem N_eq (hΩ : IsDomain Ω) (hd : 0 < d) (E : ℝ) :
    N Ω E = (domain Ω hΩ).N E := by
  rw [N, mu_eq Ω hΩ hd]
  rfl

theorem alpha_eq (hΩ : IsDomain Ω) {E : ℝ} (hE : 0 < E) :
    alpha Ω hΩ E = (domain Ω hΩ).alpha E hE := rfl

theorem W_eq (hΩ : IsDomain Ω) (E : ℝ) :
    W Ω E = (domain Ω hΩ).W E := rfl

/-- The strict count crosses j precisely after the j-th eigenvalue. -/
theorem mu_lt_iff (hΩ : IsDomain Ω) (hd : 0 < d) (j : ℕ) {E : ℝ} (hE : 0 < E) :
    mu Ω j < E ↔ j < N Ω E := by
  rw [mu_eq Ω hΩ hd, N_eq Ω hΩ hd]
  exact (domain Ω hΩ).mu_lt_iff_lt_N hd j hE

/-- Even if the first positive eigenvalue is repeated, its strict
sublevel contains exactly the index of the constant eigenfunction. -/
theorem count_at_first_positive (hΩ : IsDomain Ω) (hd : 0 < d) :
    N Ω (mu Ω 1) = 1 := by
  have hp : 0 < mu Ω 1 := by
    rw [mu_eq Ω hΩ hd]
    exact (domain Ω hΩ).mu_pos hd le_rfl
  have hz : mu Ω 0 = 0 := by
    rw [mu_eq Ω hΩ hd]
    exact (domain Ω hΩ).mu_zero hd
  have hl : 0 < N Ω (mu Ω 1) := (mu_lt_iff Ω hΩ hd 0 hp).mp (hz.trans_lt hp)
  have hu : ¬1 < N Ω (mu Ω 1) :=
    fun h => (lt_irrefl (mu Ω 1)) ((mu_lt_iff Ω hΩ hd 1 hp).mpr h)
  omega

/-- The alternative Gamma-function expression for the Weyl term. -/
theorem W_gamma (hΩ : IsDomain Ω) (hd : 0 < d) {E : ℝ} (hE : 0 < E) :
    W Ω E = vol Ω * E ^ ((d : ℝ) / 2) /
      ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2)) := by
  rw [W_eq Ω hΩ, (domain Ω hΩ).W_eq_weyl hE, weyl_eq_gamma hd hE]
  rfl

/-- The Fourier formula in the statement is exactly the normalized
loss of free heat for the indicator in the ambient space. -/
theorem alpha_inner (hΩ : IsDomain Ω) {E : ℝ} (hE : 0 < E) :
    let χ := domainIndicator Ω hΩ.2.1.measure_lt_top
    alpha Ω hΩ E = 1 - RCLike.re ⟪χ, freeHeat (heatTime d E hE) χ⟫_ℂ / vol Ω :=
  heatLoss_eq_inner Ω hΩ.2.1.measure_lt_top E hE

theorem alpha_bounds (hΩ : IsDomain Ω) (hd : 0 < d) {E : ℝ} (hE : 0 < E) :
    0 < alpha Ω hΩ E ∧ alpha Ω hΩ E < 1 := by
  rw [alpha_eq Ω hΩ hE]
  exact ⟨(domain Ω hΩ).alpha_pos hd hE, (domain Ω hΩ).alpha_lt_one hE⟩

/-- Identify all weak eigenvectors, in both directions, using the
representation of the operator by its closed form. -/
theorem eigenspace_eq (s : ℝ) :
    eigenspace Ω s = (ComplexNeumann.neumannOperatorEigenspace Ω s : Set (L2 Ω)) := by
  ext u
  rw [SetLike.mem_coe, ComplexNeumann.mem_neumannOperatorEigenspace_iff]
  constructor
  · rintro ⟨g, hg, he⟩
    let U : ComplexNeumann.Sobolev Ω := ⟨WithLp.toLp 2 (u, g), hg⟩
    apply (ComplexNeumann.neumannOperator_form_representation Ω U ((s : ℂ) • u)).mpr
    intro V
    exact he V.val.fst V.val.snd V.property
  · rintro ⟨hu, he⟩
    obtain ⟨U, hv, hw⟩ := ComplexNeumann.operator_form_witness Ω ⟨u, hu⟩
    change U.val.fst = u at hv
    refine ⟨U.val.snd, hv ▸ U.property, ?_⟩
    intro v h hh
    let V : ComplexNeumann.Sobolev Ω := ⟨WithLp.toLp 2 (v, h), hh⟩
    exact (hw V).trans (by rw [he]; rfl)

end Bridge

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
  have hd' : 0 < d := by omega
  let D := Bridge.domain Ω hΩ
  rw [Bridge.mu_eq Ω hΩ hd']
  refine ⟨?_, ?_, D.mu_zero hd', D.mu_pos hd' le_rfl, D.mu_monotone hd',
    D.mu_tendsto_atTop hd', D.finite_strict_sublevel hd', ?_⟩
  · intro z
    rw [Bridge.graph_eq]
    rfl
  · intro j
    rw [Bridge.level_eq]
    change HighDimensionalNeumannPolya.ComplexNeumann.variationalLevel D.domain j ≠ ∞
    rw [D.variationalLevel_eq_mu hd']
    exact ENNReal.ofReal_ne_top
  · intro s hs
    obtain ⟨e, he, hspan⟩ := D.eigenbasis_at hd' hs
    refine ⟨e, he, ?_⟩
    rw [Bridge.eigenspace_eq]
    exact congrArg (fun S : Submodule ℂ (HighDimensionalNeumannPolya.ComplexNeumann.L2 D.domain) =>
      (S : Set (HighDimensionalNeumannPolya.ComplexNeumann.L2 D.domain))) hspan

/-- Theorem 1.1 (`sharp:indices`). The dimension threshold works for
all bounded Lipschitz domains and every positive index at once. -/
theorem sharpIndices :
    ∃ dStar : ℕ, 2 ≤ dStar ∧ ∀ d : ℕ, dStar ≤ d →
      ∀ Ω : Opens (Point d), IsDomain Ω → ∀ j : ℕ, 1 ≤ j →
        mu Ω j < 4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * vol Ω)) ^ (2 / (d : ℝ)) := by
  obtain ⟨dStar, hdStar, h⟩ := HighDimensionalNeumannPolya.sharpIndices
  refine ⟨dStar, hdStar, ?_⟩
  intro d hd Ω hΩ j hj
  rw [Bridge.mu_eq Ω hΩ (by omega)]
  exact h d hd (Bridge.domain Ω hΩ) j hj

/-- Theorem 1.2 (`sharp:goal`). For each 0 < c < 1 the threshold
depends only on c. The second comparison is strict. -/
theorem sharpGoal :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ (Ω : Opens (Point d)) (hΩ : IsDomain Ω), ∀ E : ℝ, 0 < E →
        (1 + c * alpha Ω hΩ E) * W Ω E ≤ (N Ω E : ℝ) ∧
        W Ω E < (1 + c * alpha Ω hΩ E) * W Ω E := by
  intro c hc hc'
  obtain ⟨d₀, hd₀, h⟩ := HighDimensionalNeumannPolya.sharpGoal c hc hc'
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd Ω hΩ E hE
  rw [Bridge.N_eq Ω hΩ (by omega), Bridge.W_eq Ω hΩ, Bridge.alpha_eq Ω hΩ hE]
  exact h d hd (Bridge.domain Ω hΩ) E hE

end NeumannPolya

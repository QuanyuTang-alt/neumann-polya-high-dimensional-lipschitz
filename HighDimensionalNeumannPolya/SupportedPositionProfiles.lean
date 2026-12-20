module

public import HighDimensionalNeumannPolya.SingleSupportedPositionTrace

/-!
The three actual supported position operators, with their common rows and
literal displacement coefficients. The heat replacement error retains its
linear factor in tau before any square or trace is taken.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

inductive PositionKernelKind
  | square
  | damped
  | error

def PositionKernelKind.degree : PositionKernelKind → ℕ
  | .square | .damped => 1
  | .error => 2

def PositionKernelKind.amplitude (τ : ℝ≥0) : PositionKernelKind → ℝ
  | .square | .damped => 1
  | .error => τ / 2

def PositionKernelKind.coefficient (τ : ℝ≥0) (k : PositionKernelKind)
    (v : Point d) : ℝ :=
  match k with
  | .square => momentumLength v ^ 2
  | .damped => dampedDisplacement τ (momentumLength v ^ 2)
  | .error => momentumLength v ^ 2 - dampedDisplacement τ (momentumLength v ^ 2)

theorem PositionKernelKind.degree_pos (k : PositionKernelKind) : 1 ≤ k.degree := by
  cases k <;> norm_num [degree]

theorem PositionKernelKind.amplitude_nonneg (τ : ℝ≥0) (k : PositionKernelKind) :
    0 ≤ k.amplitude τ := by
  cases k <;> simp only [amplitude] <;> positivity

theorem PositionKernelKind.coefficient_nonneg {τ : ℝ≥0} (hτ : 0 < τ)
    (k : PositionKernelKind) (v : Point d) : 0 ≤ k.coefficient τ v := by
  cases k
  · exact sq_nonneg _
  · exact dampedDisplacement_nonneg hτ (sq_nonneg _)
  · exact sub_nonneg.mpr (dampedDisplacement_le hτ _)

theorem PositionKernelKind.coefficient_le {τ : ℝ≥0} (hτ : 0 < τ)
    (k : PositionKernelKind) (v : Point d) :
    k.coefficient τ v ≤ k.amplitude τ * momentumLength v ^ (2 * k.degree) := by
  cases k
  · change momentumLength v ^ 2 ≤ 1 * momentumLength v ^ 2
    rw [one_mul]
  · change dampedDisplacement (τ : ℝ) (momentumLength v ^ 2) ≤ 1 * momentumLength v ^ 2
    rw [one_mul]
    exact dampedDisplacement_le hτ _
  · change momentumLength v ^ 2 - dampedDisplacement (τ : ℝ) (momentumLength v ^ 2) ≤
      (τ : ℝ) / 2 * momentumLength v ^ 4
    exact (dampedDisplacement_error_le hτ (sq_nonneg (momentumLength v))).trans_eq (by
      rw [← pow_mul]
      change (τ : ℝ) * momentumLength v ^ 4 / 2 =
        (τ : ℝ) / 2 * momentumLength v ^ 4
      rw [mul_div_right_comm])

theorem PositionKernelKind.coefficient_neg (τ : ℝ≥0) (k : PositionKernelKind)
    (v : Point d) : k.coefficient τ (-v) = k.coefficient τ v := by
  cases k <;> simp only [coefficient, momentumLength_neg]

def supportedProfileOperator (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind) : FreeL2 d →L[ℂ] FreeL2 d :=
  match k with
  | .square => supportedSquarePositionOperator Ω hf hg hsf hsg
  | .damped => supportedDampedOperator Ω hτ hf hg hsf hsg
  | .error => supportedSquarePositionOperator Ω hf hg hsf hsg -
      supportedDampedOperator Ω hτ hf hg hsf hsg

def supportedProfileRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind) : Point d → FreeL2 d :=
  match k with
  | .square => supportedSquarePositionRow Ω hfinite hf hg hsf hsg
  | .damped => supportedDampedRow Ω hfinite hτ hf hg hsf hsg
  | .error => fun ξ => supportedSquarePositionRow Ω hfinite hf hg hsf hsg ξ -
      supportedDampedRow Ω hfinite hτ hf hg hsf hsg ξ

def supportedProfileKernel (Ω : Opens (Point d)) (τ : ℝ≥0) (f g : Point d → ℝ)
    (k : PositionKernelKind) (ξ η : Point d) : ℂ :=
  (physicalRealSymbol f ξ : ℂ) *
    ((k.coefficient τ (ξ - η) : ℂ) * positionKernel Ω ξ η) *
      (physicalRealSymbol g η : ℂ)

theorem supportedProfileOperator_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind) (u : FreeL2 d) :
    supportedProfileOperator Ω hτ hf hg hsf hsg k u =ᵐ[volume]
      fun ξ => ⟪supportedProfileRow Ω hfinite hτ hf hg hsf hsg k ξ, u⟫_ℂ := by
  cases k
  · exact supportedSquarePositionOperator_rows Ω hfinite hf hg hsf hsg u
  · exact supportedDampedOperator_rows Ω hfinite hτ hf hg hsf hsg u
  · filter_upwards [Lp.coeFn_sub (supportedSquarePositionOperator Ω hf hg hsf hsg u)
        (supportedDampedOperator Ω hτ hf hg hsf hsg u),
      supportedSquarePositionOperator_rows Ω hfinite hf hg hsf hsg u,
      supportedDampedOperator_rows Ω hfinite hτ hf hg hsf hsg u] with ξ hs hQ hS
    change (supportedSquarePositionOperator Ω hf hg hsf hsg u -
      supportedDampedOperator Ω hτ hf hg hsf hsg u) ξ = _
    rw [hs]
    change supportedSquarePositionOperator Ω hf hg hsf hsg u ξ -
      supportedDampedOperator Ω hτ hf hg hsf hsg u ξ = _
    rw [hQ, hS]
    exact (inner_sub_left _ _ _).symm

theorem supportedProfileRow_conj_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (k : PositionKernelKind) (ξ : Point d) :
    supportedProfileRow Ω hfinite hτ hf hg hsf hsg k ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (supportedProfileKernel Ω τ f g k ξ η) := by
  cases k
  · simpa only [supportedProfileRow, supportedProfileKernel, PositionKernelKind.coefficient,
      Complex.ofReal_pow, supportedSquarePositionKernel] using
      supportedSquarePositionRow_conj_kernel Ω hfinite hf hg hsf hsg ξ
  · exact supportedDampedRow_conj_kernel Ω hfinite hτ hf hg hsf hsg ξ
  · filter_upwards [Lp.coeFn_sub (supportedSquarePositionRow Ω hfinite hf hg hsf hsg ξ)
        (supportedDampedRow Ω hfinite hτ hf hg hsf hsg ξ),
      supportedSquarePositionRow_conj_kernel Ω hfinite hf hg hsf hsg ξ,
      supportedDampedRow_conj_kernel Ω hfinite hτ hf hg hsf hsg ξ] with η hs hQ hS
    change (supportedSquarePositionRow Ω hfinite hf hg hsf hsg ξ -
      supportedDampedRow Ω hfinite hτ hf hg hsf hsg ξ) η = _
    rw [hs]
    change supportedSquarePositionRow Ω hfinite hf hg hsf hsg ξ η -
      supportedDampedRow Ω hfinite hτ hf hg hsf hsg ξ η = _
    rw [hQ, hS, ← map_sub]
    congr 1
    simp only [supportedSquarePositionKernel, supportedDampedKernel,
      supportedProfileKernel, PositionKernelKind.coefficient]
    push_cast
    ring

theorem measurable_supportedProfileKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0)
    {f g : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (k : PositionKernelKind) :
    Measurable (Function.uncurry (supportedProfileKernel Ω τ f g k)) := by
  cases k
  · have he : supportedProfileKernel Ω τ f g .square = supportedSquarePositionKernel Ω f g := by
      funext ξ η
      simp only [supportedProfileKernel, PositionKernelKind.coefficient,
        Complex.ofReal_pow, supportedSquarePositionKernel]
    rw [he]
    exact measurable_supportedSquarePositionKernel Ω hfinite hf hg
  · exact measurable_supportedDampedKernel Ω hfinite τ hf hg
  · have he : Function.uncurry (supportedProfileKernel Ω τ f g .error) =
        fun z : Point d × Point d => supportedSquarePositionKernel Ω f g z.1 z.2 -
          supportedDampedKernel Ω τ f g z.1 z.2 := by
      funext z
      simp only [Function.uncurry, supportedSquarePositionKernel, supportedDampedKernel,
        supportedProfileKernel, PositionKernelKind.coefficient]
      push_cast
      ring
    rw [he]
    exact (measurable_supportedSquarePositionKernel Ω hfinite hf hg).sub
      (measurable_supportedDampedKernel Ω hfinite τ hf hg)

theorem supportedProfileOperator_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t T C D : ℝ} {N M : ℕ} {f g : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : PhysicalSupported ε t f) (hsg : PhysicalSupported ε t g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfc : PhysicalPolynomialControl ε t N C f)
    (hgc : PhysicalPolynomialControl ε t M D g) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) (he : ‖e‖ = 1) (k : PositionKernelKind) :
    IsHilbertSchmidt (supportedProfileOperator Ω hτ hf hg hsf hsg k) := by
  cases k
  · exact (supportedSquarePositionOperator_heat_le Ω hfinite hpos hd hf hg hsf hsg
      hC hD hfc hgc ht htT hp e he).trans_lt ENNReal.ofReal_lt_top
  · exact supportedDampedOperator_isHilbertSchmidt Ω hfinite hpos hd hτ hf hg hsf hsg
      hC hD hfc hgc ht htT hp e he
  · exact (supportedDampingError_heat_le Ω hfinite hpos hd hτ hf hg hsf hsg
      hC hD hfc hgc ht htT hp e he).trans_lt ENNReal.ofReal_lt_top

end HighDimensionalNeumannPolya

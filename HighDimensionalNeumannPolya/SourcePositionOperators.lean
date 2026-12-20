module

public import HighDimensionalNeumannPolya.SourcePositionProfiles
public import HighDimensionalNeumannPolya.SupportedSquareTraceClass

/-!
Actual complex source sandwiches of the squared displacement, heat
replacement, and their difference. The enlarged shell accounts for the
source support X ≥ -1. Rows identify the literal kernels and their
Hilbert--Schmidt squares. All three sandwiches are trace class with
zero trace, independently of a dimension or heat-content estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem complexSourceBoundedSymbol_frozenSupported
    {ε : ℝ≥0} {t : ℝ} {f : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : ComplexPhysicalSourceSupported ε t f)
    (ξ : Point d) (hξ : frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ < 0) :
    (complexSourceBoundedSymbol hf hs).symbol ξ = 0 := by
  apply hs
  rw [physicalXSymbol_physicalMomentum]
  unfold frozenXSymbol at hξ ⊢
  linarith only [hξ]

def complexSourcePositionOperator (Ω : Opens (Point d)) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g)
    (k : PositionKernelKind) : FreeL2 d →L[ℂ] FreeL2 d :=
  match k with
  | .square => (complexSourceBoundedSymbol hf hsf).operator volume *
      (shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε (t + 1)) *
        (complexSourceBoundedSymbol hg hsg).operator volume)
  | .damped => (complexSourceBoundedSymbol hf hsf).operator volume *
      (dampedPositionOperator Ω τ hτ * (complexSourceBoundedSymbol hg hsg).operator volume)
  | .error => (complexSourceBoundedSymbol hf hsf).operator volume *
      (shellDoubleCommutator Ω (supportedMomentumShellTime (d := d) ε (t + 1)) *
        (complexSourceBoundedSymbol hg hsg).operator volume) -
      (complexSourceBoundedSymbol hf hsf).operator volume *
        (dampedPositionOperator Ω τ hτ * (complexSourceBoundedSymbol hg hsg).operator volume)

def complexSourcePositionRow (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g)
    (k : PositionKernelKind) : Point d → FreeL2 d :=
  match k with
  | .square => multiplierSandwichRow (complexSourceBoundedSymbol hf hsf)
      (complexSourceBoundedSymbol hg hsg)
        (shellDoubleCommutatorRow Ω hfinite (supportedMomentumShellTime (d := d) ε (t + 1)))
  | .damped => multiplierSandwichRow (complexSourceBoundedSymbol hf hsf)
      (complexSourceBoundedSymbol hg hsg) (dampedPositionRow Ω hfinite τ hτ)
  | .error => fun ξ =>
      multiplierSandwichRow (complexSourceBoundedSymbol hf hsf)
        (complexSourceBoundedSymbol hg hsg)
          (shellDoubleCommutatorRow Ω hfinite
            (supportedMomentumShellTime (d := d) ε (t + 1))) ξ -
      multiplierSandwichRow (complexSourceBoundedSymbol hf hsf)
        (complexSourceBoundedSymbol hg hsg) (dampedPositionRow Ω hfinite τ hτ) ξ

theorem complexSourcePositionKernel_square_eq_sandwich (Ω : Opens (Point d))
    (τ : ℝ≥0) {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g) (ξ η : Point d) :
    (complexSourceBoundedSymbol hf hsf).symbol ξ *
      shellDoubleCommutatorKernel Ω (supportedMomentumShellTime (d := d) ε (t + 1)) ξ η *
        (complexSourceBoundedSymbol hg hsg).symbol η =
      complexSourcePositionKernel Ω τ f g .square ξ η := by
  have h := momentumDoubleCommutator_supported_kernel ε (t + 1)
    (complexSourceBoundedSymbol hf hsf) (complexSourceBoundedSymbol hg hsg)
    (complexSourceBoundedSymbol_frozenSupported hf hsf)
    (complexSourceBoundedSymbol_frozenSupported hg hsg)
    (positionKernel Ω) ξ η
  change _ = f (physicalMomentum ξ) *
    (((momentumLength (ξ - η) ^ 2 : ℝ) : ℂ) * positionKernel Ω ξ η) * g (physicalMomentum η)
  have he : momentumLength (η - ξ) = momentumLength (ξ - η) := by
    rw [show η - ξ = -(ξ - η) by abel, momentumLength_neg]
  simpa only [complexSourceBoundedSymbol, shellDoubleCommutatorKernel,
    momentumDoubleCommutatorKernel, Complex.ofReal_pow, he] using h

theorem complexSourcePositionKernel_error_eq_sub (Ω : Opens (Point d))
    (τ : ℝ≥0) (f g : Point d → ℂ) (ξ η : Point d) :
    complexSourcePositionKernel Ω τ f g .error ξ η =
      complexSourcePositionKernel Ω τ f g .square ξ η -
        complexSourcePositionKernel Ω τ f g .damped ξ η := by
  simp only [complexSourcePositionKernel, PositionKernelKind.coefficient, Complex.ofReal_sub]
  ring

theorem complexSourcePositionOperator_rows (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g)
    (k : PositionKernelKind) (u : FreeL2 d) :
    complexSourcePositionOperator Ω hτ hf hg hsf hsg k u =ᵐ[volume]
      fun ξ => ⟪complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg k ξ, u⟫_ℂ := by
  have hQ := multiplierSandwich_rows (complexSourceBoundedSymbol hf hsf)
    (complexSourceBoundedSymbol hg hsg) _ _
    (shellDoubleCommutator_rows Ω hfinite (supportedMomentumShellTime (d := d) ε (t + 1))) u
  have hS := multiplierSandwich_rows (complexSourceBoundedSymbol hf hsf)
    (complexSourceBoundedSymbol hg hsg) _ _ (dampedPositionOperator_rows Ω hfinite hτ) u
  have hQ' : complexSourcePositionOperator Ω hτ hf hg hsf hsg .square u =ᵐ[volume]
      fun ξ => ⟪complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .square ξ, u⟫_ℂ := hQ
  have hS' : complexSourcePositionOperator Ω hτ hf hg hsf hsg .damped u =ᵐ[volume]
      fun ξ => ⟪complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .damped ξ, u⟫_ℂ := hS
  cases k
  · exact hQ'
  · exact hS'
  · filter_upwards [Lp.coeFn_sub
      (complexSourcePositionOperator Ω hτ hf hg hsf hsg .square u)
      (complexSourcePositionOperator Ω hτ hf hg hsf hsg .damped u), hQ', hS']
      with ξ hs hq hs'
    change (complexSourcePositionOperator Ω hτ hf hg hsf hsg .square u -
      complexSourcePositionOperator Ω hτ hf hg hsf hsg .damped u) ξ = _
    rw [hs]
    change complexSourcePositionOperator Ω hτ hf hg hsf hsg .square u ξ -
      complexSourcePositionOperator Ω hτ hf hg hsf hsg .damped u ξ = _
    rw [hq, hs']
    exact (inner_sub_left _ _ _).symm

theorem complexSourcePositionRow_conj_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g)
    (k : PositionKernelKind) (ξ : Point d) :
    complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg k ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (complexSourcePositionKernel Ω τ f g k ξ η) := by
  have hQ := multiplierSandwichRow_coeFn (complexSourceBoundedSymbol hf hsf)
    (complexSourceBoundedSymbol hg hsg) _ _
    (shellDoubleCommutatorRow_coeFn Ω hfinite
      (supportedMomentumShellTime (d := d) ε (t + 1))) ξ
  have hS := multiplierSandwichRow_coeFn (complexSourceBoundedSymbol hf hsf)
    (complexSourceBoundedSymbol hg hsg) _ _ (dampedPositionRow_conj_kernel Ω hfinite hτ) ξ
  have hQ' : complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .square ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (complexSourcePositionKernel Ω τ f g .square ξ η) :=
    hQ.trans (Filter.Eventually.of_forall fun η => by
      dsimp only
      rw [complexSourcePositionKernel_square_eq_sandwich Ω τ hf hg hsf hsg ξ η])
  have hS' : complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .damped ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (complexSourcePositionKernel Ω τ f g .damped ξ η) := hS
  cases k
  · exact hQ'
  · exact hS'
  · filter_upwards [Lp.coeFn_sub
      (complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .square ξ)
      (complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .damped ξ), hQ', hS']
      with η hs hq hs'
    change (complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .square ξ -
      complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .damped ξ) η = _
    rw [hs]
    change complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .square ξ η -
      complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg .damped ξ η = _
    rw [hq, hs', ← map_sub, complexSourcePositionKernel_error_eq_sub]

theorem complexSourcePositionOperator_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g)
    (k : PositionKernelKind) (u : FreeL2 d) :
    complexSourcePositionOperator Ω hτ hf hg hsf hsg k u =ᵐ[volume]
      fun ξ => ∫ η, complexSourcePositionKernel Ω τ f g k ξ η * u η :=
  rows_integralKernel _ (complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg k) _
    (complexSourcePositionOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (complexSourcePositionRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k) u

theorem complexSourcePositionOperator_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g) (k : PositionKernelKind) :
    hilbertSchmidtSq (complexSourcePositionOperator Ω hτ hf hg hsf hsg k) =
      complexSourcePositionKernelSq Ω τ f g k :=
  hilbertSchmidtSq_of_rows_kernel _ (complexSourcePositionRow Ω hfinite hτ hf hg hsf hsg k) _
    (complexSourcePositionOperator_rows Ω hfinite hτ hf hg hsf hsg k)
    (complexSourcePositionRow_conj_kernel Ω hfinite hτ hf hg hsf hsg k)

theorem continuous_positionKernelCoefficient (τ : ℝ≥0) (k : PositionKernelKind) :
    Continuous (k.coefficient τ (d := d)) := by
  have hq := continuous_momentumLength (d := d) |>.pow 2
  have hτ : Continuous (fun v : Point d => dampedDisplacement τ (momentumLength v ^ 2)) := by
    unfold dampedDisplacement
    exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul hq))).div_const _
  cases k
  · exact hq
  · exact hτ
  · exact hq.sub hτ

theorem measurable_complexSourcePositionKernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (τ : ℝ≥0)
    {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g) (k : PositionKernelKind) :
    Measurable (Function.uncurry (complexSourcePositionKernel Ω τ f g k)) := by
  have hp : Continuous (physicalMomentum (d := d)) := by
    unfold physicalMomentum
    fun_prop
  exact (((hf.comp hp).measurable.comp measurable_fst).mul
    ((Complex.measurable_ofReal.comp
      ((continuous_positionKernelCoefficient τ k).comp
        (continuous_fst.sub continuous_snd)).measurable).mul
      (measurable_positionKernel_joint Ω hfinite))).mul
        ((hg.comp hp).measurable.comp measurable_snd)

theorem complexSourcePositionOperator_trace_zero (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ≥0} {t : ℝ} {f g : Point d → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g) (k : PositionKernelKind) :
    IsTraceClass (complexSourcePositionOperator Ω hτ hf hg hsf hsg k) ∧
      operatorTrace (complexSourcePositionOperator Ω hτ hf hg hsf hsg k) = 0 := by
  let l := complexSourceBoundedSymbol hf hsf
  let u := complexSourceBoundedSymbol hg hsg
  have hl := complexSourceBoundedSymbol_frozenSupported hf hsf
  have hu := complexSourceBoundedSymbol_frozenSupported hg hsg
  have hQ := frozenSupported_squareSandwich_trace_zero Ω hfinite ε (t + 1) l u hl hu
  have hlc : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ < 0 →
      l.conjugate.symbol ξ = 0 := by
    intro ξ hξ
    change (starRingEnd ℂ) (l.symbol ξ) = 0
    rw [hl ξ hξ, map_zero]
  have hS := dampedPositionSandwich_trace_zero Ω hfinite hτ l.conjugate u
    (frozenSupported_memLp ε (t + 1) l.conjugate hlc)
    (frozenSupported_memLp ε (t + 1) u hu)
  have hc : l.conjugate.conjugate.operator volume = l.operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    exact starRingEnd_self_apply _
  rw [hc] at hS
  have hQ' : IsTraceClass (complexSourcePositionOperator Ω hτ hf hg hsf hsg .square) ∧
      operatorTrace (complexSourcePositionOperator Ω hτ hf hg hsf hsg .square) = 0 := by
    simpa only [complexSourcePositionOperator, mul_assoc] using hQ
  have hS' : IsTraceClass (complexSourcePositionOperator Ω hτ hf hg hsf hsg .damped) ∧
      operatorTrace (complexSourcePositionOperator Ω hτ hf hg hsf hsg .damped) = 0 := hS
  cases k
  · exact hQ'
  · exact hS'
  · refine ⟨hQ'.1.sub hS'.1, ?_⟩
    change operatorTrace (complexSourcePositionOperator Ω hτ hf hg hsf hsg .square -
      complexSourcePositionOperator Ω hτ hf hg hsf hsg .damped) = 0
    rw [operatorTrace_sub hQ'.1 hS'.1, hQ'.2, hS'.2, sub_self]

end HighDimensionalNeumannPolya

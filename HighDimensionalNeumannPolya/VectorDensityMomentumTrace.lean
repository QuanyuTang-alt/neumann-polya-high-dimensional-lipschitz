module

public import HighDimensionalNeumannPolya.VectorDensityTraceBound
public import HighDimensionalNeumannPolya.SpatialCutoffGradientKernel
public import HighDimensionalNeumannPolya.OperatorNormTriangles
public import HighDimensionalNeumannPolya.TraceContinuity

/-!
The vector trace factorization applied to actual supported physical
momentum endpoints. Both endpoint terms of the gradient commutator
are estimated, retaining the entire vector spatial L¹ norm.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set FourierTransform
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem boundedSymbolMul_memLp_right (l u : BoundedSymbol (Point d))
    (hu : MemLp u.symbol 2 volume) :
    MemLp (boundedSymbolMul l u).symbol 2 volume := by
  apply hu.of_le_mul (c := l.bound)
  · exact (boundedSymbolMul l u).measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => by
      change ‖l.symbol ξ * u.symbol ξ‖ ≤ (l.bound : ℝ) * ‖u.symbol ξ‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (l.norm_le ξ) (norm_nonneg _)

theorem boundedSymbol_conjugate_memLp (l : BoundedSymbol (Point d))
    (hl : MemLp l.symbol 2 volume) : MemLp l.conjugate.symbol 2 volume :=
  hl.congr_norm l.conjugate.measurable.aestronglyMeasurable
    (Eventually.of_forall fun _ξ => (Complex.norm_conj _).symm)

theorem boundedSymbol_double_conjugate_operator (l : BoundedSymbol (Point d)) :
    l.conjugate.conjugate.operator volume = l.operator volume :=
  BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ξ => starRingEnd_self_apply _)

def momentumEndpointSymbol (ε : ℝ≥0) (t : ℝ) (l : BoundedSymbol (Point d))
    (i : Fin d) : BoundedSymbol (Point d) :=
  boundedSymbolMul l.conjugate (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i)

theorem momentumEndpointSymbol_memLp (ε : ℝ≥0) (t : ℝ)
    (l : BoundedSymbol (Point d)) (hl : MemLp l.symbol 2 volume) (i : Fin d) :
    MemLp (momentumEndpointSymbol ε t l i).symbol 2 volume := by
  have h := boundedSymbolMul_memLp_right
    (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i) l.conjugate
    (boundedSymbol_conjugate_memLp l hl)
  exact MemLp.ae_eq (Eventually.of_forall fun ξ => mul_comm _ _) h

theorem momentumEndpointSymbol_direction (ε : ℝ≥0) (t : ℝ)
    (l : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (v ξ : Point d) :
    (∑ i : Fin d, (v i : ℂ) * (momentumEndpointSymbol ε t l i).symbol ξ) =
      (starRingEnd ℂ) (l.symbol ξ) * (⟪physicalMomentum ξ, v⟫_ℝ : ℂ) := by
  by_cases hx : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · simp only [momentumEndpointSymbol, boundedSymbolMul, BoundedSymbol.conjugate,
      shellMomentumSymbol_of_pos _ _ _ (frozenSupport_largerShell_pos ε t ξ hx)]
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (v i : ℂ) * ((starRingEnd ℂ) (l.symbol ξ) * momentumSymbol i ξ) =
      (starRingEnd ℂ) (l.symbol ξ) * ((v i * physicalMomentum ξ i : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
    change (v i : ℂ) * ((starRingEnd ℂ) (l.symbol ξ) * (physicalMomentum ξ i : ℂ)) =
      (starRingEnd ℂ) (l.symbol ξ) * ((v i : ℂ) * (physicalMomentum ξ i : ℂ))
    ring
  · simp only [momentumEndpointSymbol, boundedSymbolMul, BoundedSymbol.conjugate,
      hl ξ (lt_of_not_ge hx), map_zero, zero_mul, mul_zero, Finset.sum_const_zero]

theorem momentumEndpointSymbol_direction_norm_sq (ε : ℝ≥0) (t : ℝ)
    (l : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (v ξ : Point d) :
    ‖∑ i : Fin d, (v i : ℂ) * (momentumEndpointSymbol ε t l i).symbol ξ‖ ^ 2 =
      ‖l.symbol ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2 := by
  rw [momentumEndpointSymbol_direction ε t l hl v ξ, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, mul_pow]

theorem vectorDensityEndpointOperator_momentum_eq (q : BoundedVectorDensity d)
    (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d)) :
    vectorDensityEndpointOperator q (momentumEndpointSymbol ε t l) u =
      ∑ i : Fin d, l.operator volume *
        (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i).operator volume *
          fourierConjugateSymbol (q.component i) * u.operator volume := by
  unfold vectorDensityEndpointOperator
  apply Finset.sum_congr rfl
  intro i _
  have he : (momentumEndpointSymbol ε t l i).conjugate.operator volume =
      l.operator volume *
        (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i).operator volume := by
    rw [← boundedSymbolMul_operator]
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro ξ
    simp only [momentumEndpointSymbol, boundedSymbolMul, BoundedSymbol.conjugate, map_mul,
      starRingEnd_self_apply]
    have hr : (starRingEnd ℂ)
        ((shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i).symbol ξ) =
          (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i).symbol ξ := by
      by_cases hx : 0 < shellX d (supportedMomentumShellTime (d := d) ε t) ξ
      · simp only [shellMomentumSymbol,
          indicator_of_mem (show ξ ∈ {ξ | 0 < shellX d (supportedMomentumShellTime ε t) ξ}
            from hx), Complex.conj_ofReal]
      · simp only [shellMomentumSymbol,
          indicator_of_notMem
            (show ξ ∉ {ξ | 0 < shellX d (supportedMomentumShellTime ε t) ξ} from hx), map_zero]
    rw [hr]
  rw [he]

theorem vectorDensity_momentum_left_traceNorm_le (q : BoundedVectorDensity d)
    (hq : Integrable q.value) (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d))
    (hl2 : MemLp l.symbol 2 volume) (hu2 : MemLp u.symbol 2 volume)
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hdir : ∀ v : Point d,
      (∫ ξ : Point d, ‖l.symbol ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ≤ M * ‖v‖ ^ 2) :
    IsTraceClass (vectorDensityEndpointOperator q (momentumEndpointSymbol ε t l) u) ∧
      traceNorm (vectorDensityEndpointOperator q (momentumEndpointSymbol ε t l) u) ≤
        Real.sqrt M * Real.sqrt (∫ ξ : Point d, ‖u.symbol ξ‖ ^ 2) * ∫ x : Point d, ‖q.value x‖ := by
  apply vectorDensityEndpointOperator_traceNorm_le q hq _ u
    (fun i => momentumEndpointSymbol_memLp ε t l hl2 i) hu2 hM
  intro v
  simpa only [momentumEndpointSymbol_direction_norm_sq ε t l hl v] using hdir v

private theorem adjoint_four_factors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B C D L U : H →L[ℂ] H)
    (hA : A.adjoint = U) (hB : B.adjoint = B) (hC : C.adjoint = C) (hD : D.adjoint = L) :
    (A * B * C * D).adjoint = L * C * B * U := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    hA, hB, hC, hD, ContinuousLinearMap.comp_assoc]

theorem vectorDensity_momentum_right_adjoint_eq (q : BoundedVectorDensity d)
    (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d)) :
    (vectorDensityEndpointOperator q (momentumEndpointSymbol ε t u.conjugate) l.conjugate).adjoint =
      ∑ i : Fin d, l.operator volume * fourierConjugateSymbol (q.component i) *
        (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i).operator volume *
          u.operator volume := by
  rw [vectorDensityEndpointOperator_momentum_eq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hq := (fourierDensity_selfAdjoint (q.component i)
    (fun _ => Complex.conj_ofReal _)).adjoint_eq
  have hm := (shellMomentumMultiplier_selfAdjoint
    (supportedMomentumShellTime (d := d) ε t) i).adjoint_eq
  exact adjoint_four_factors _ _ _ _ _ _
    ((u.conjugate.adjoint_operator volume).trans (boundedSymbol_double_conjugate_operator u))
    hm hq
    ((l.conjugate.adjoint_operator volume).trans (boundedSymbol_double_conjugate_operator l))

def vectorDensityGradientCommutator (q : BoundedVectorDensity d) (ε : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d)) : FreeL2 d →L[ℂ] FreeL2 d :=
  l.operator volume *
    (∑ i : Fin d, multiplierCommutator
      (shellMomentumSymbol (supportedMomentumShellTime (d := d) ε t) i)
      (fourierConjugateSymbol (q.component i))) * u.operator volume

theorem vectorDensityGradientCommutator_two_endpoints (q : BoundedVectorDensity d)
    (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d)) :
    vectorDensityGradientCommutator q ε t l u =
      vectorDensityEndpointOperator q (momentumEndpointSymbol ε t l) u -
        (vectorDensityEndpointOperator q (momentumEndpointSymbol ε t u.conjugate) l.conjugate).adjoint := by
  rw [vectorDensityEndpointOperator_momentum_eq, vectorDensity_momentum_right_adjoint_eq]
  simp only [vectorDensityGradientCommutator, multiplierCommutator,
    ← ContinuousLinearMap.mul_def, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_assoc]

theorem vectorDensityGradientCommutator_traceNorm_le (q : BoundedVectorDensity d)
    (hq : Integrable q.value) (ε : ℝ≥0) (t : ℝ) (l u : BoundedSymbol (Point d))
    (hl2 : MemLp l.symbol 2 volume) (hu2 : MemLp u.symbol 2 volume)
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hdir₁ : ∀ v : Point d,
      (∫ ξ : Point d, ‖l.symbol ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ≤ M₁ * ‖v‖ ^ 2)
    (hdir₂ : ∀ v : Point d,
      (∫ ξ : Point d, ‖u.symbol ξ‖ ^ 2 * |⟪physicalMomentum ξ, v⟫_ℝ| ^ 2) ≤ M₂ * ‖v‖ ^ 2) :
    IsTraceClass (vectorDensityGradientCommutator q ε t l u) ∧
      traceNorm (vectorDensityGradientCommutator q ε t l u) ≤
        (Real.sqrt M₁ * Real.sqrt (∫ ξ : Point d, ‖u.symbol ξ‖ ^ 2) +
          Real.sqrt M₂ * Real.sqrt (∫ ξ : Point d, ‖l.symbol ξ‖ ^ 2)) *
            ∫ x : Point d, ‖q.value x‖ := by
  have h₁ := vectorDensity_momentum_left_traceNorm_le q hq ε t l u hl2 hu2 hl hM₁ hdir₁
  have h₂ := vectorDensity_momentum_left_traceNorm_le q hq ε t u.conjugate l.conjugate
    (boundedSymbol_conjugate_memLp u hu2) (boundedSymbol_conjugate_memLp l hl2)
    (fun ξ hx => by
      change (starRingEnd ℂ) (u.symbol ξ) = 0
      rw [hu ξ hx, map_zero]) hM₂ (fun v => by
        simpa only [BoundedSymbol.conjugate, Complex.norm_conj] using hdir₂ v)
  rw [vectorDensityGradientCommutator_two_endpoints]
  refine ⟨h₁.1.sub h₂.1.adjoint, (traceNorm_sub_le h₁.1 h₂.1.adjoint).trans ?_⟩
  rw [traceNorm_adjoint]
  apply (add_le_add h₁.2 h₂.2).trans_eq
  simp only [BoundedSymbol.conjugate, Complex.norm_conj]
  ring

end HighDimensionalNeumannPolya

module

public import HighDimensionalNeumannPolya.OriginalCutoffNumerator
public import HighDimensionalNeumannPolya.SymbolKernelRows
public import HighDimensionalNeumannPolya.FiniteKernelRows
public import HighDimensionalNeumannPolya.SupportedSquarePosition

/-!
The actual gradient correction has its literal first-displacement
kernel on all frequency L². After supported endpoint multiplication,
the auxiliary bounded shell momenta become the physical momenta.
No kernel-identification or trace premise is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped InnerProductSpace NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}

def spatialCutoffGradientRow (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (t : ℝ) (ξ : Point d) : FreeL2 d :=
  (starRingEnd ℂ) (-1 : ℂ) •
    symbolRow (spatialCutoffQ0Symbol hf hL)
      (integrableBoundedSymbol_memLp _
        (spatialCutoffCoefficientSymbols_integrable hf hL hfinite).2.1) ξ +
    (starRingEnd ℂ) Complex.I • ∑ i : Fin d,
      multiplierCommutatorRow (shellMomentumSymbol t i)
        (symbolRow (spatialCutoffQ1Symbol hf hL i)
          (integrableBoundedSymbol_memLp _
            ((spatialCutoffCoefficientSymbols_integrable hf hL hfinite).2.2 i))) ξ

def spatialCutoffGradientShellKernel (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (t : ℝ) (ξ η : Point d) : ℂ :=
  -(𝓕 (spatialCutoffQ0Symbol hf hL).symbol (ξ - η)) +
    Complex.I * ∑ i : Fin d,
      ((shellMomentumSymbol t i).symbol ξ - (shellMomentumSymbol t i).symbol η) *
        𝓕 (spatialCutoffQ1Symbol hf hL i).symbol (ξ - η)

def spatialCutoffGradientKernel (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ξ η : Point d) : ℂ :=
  -(𝓕 (spatialCutoffQ0Symbol hf hL).symbol (ξ - η)) +
    Complex.I * ∑ i : Fin d, (momentumSymbol i ξ - momentumSymbol i η) *
      𝓕 (spatialCutoffQ1Symbol hf hL i).symbol (ξ - η)

theorem spatialCutoffGradientOperator_rows
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (t : ℝ) (v : FreeL2 d) :
    spatialCutoffGradientOperator hf hL t v =ᵐ[volume]
      fun ξ => ⟪spatialCutoffGradientRow hf hL hfinite t ξ, v⟫_ℂ := by
  have hq := spatialCutoffCoefficientSymbols_integrable hf hL hfinite
  have h₀ := fourierConjugateSymbol_rows (spatialCutoffQ0Symbol hf hL)
    (integrableBoundedSymbol_memLp _ hq.2.1) (fun _ => Complex.conj_ofReal _)
  have h₁ (i : Fin d) := multiplierCommutator_rows (shellMomentumSymbol t i) _ _
    (fourierConjugateSymbol_rows (spatialCutoffQ1Symbol hf hL i)
      (integrableBoundedSymbol_memLp _ (hq.2.2 i)) (fun _ => Complex.conj_ofReal _))
  have hn : (-1 : ℂ) • fourierConjugateSymbol (spatialCutoffQ0Symbol hf hL) =
      -fourierConjugateSymbol (spatialCutoffQ0Symbol hf hL) :=
    neg_one_smul ℂ (fourierConjugateSymbol (spatialCutoffQ0Symbol hf hL))
  simpa only [spatialCutoffGradientOperator, spatialCutoffQ0Operator,
    spatialCutoffQ1Operator, spatialCutoffGradientRow, hn] using
    operatorAdd_rows _ _ _ _ (operatorSmul_rows (-1 : ℂ) _ _ h₀)
      (operatorSmul_rows Complex.I _ _
        (operatorFinsetSum_rows Finset.univ _ _ (fun i _ => h₁ i))) v

theorem spatialCutoffGradientRow_conj_kernel
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (t : ℝ) (ξ : Point d) :
    spatialCutoffGradientRow hf hL hfinite t ξ =ᵐ[volume]
      fun η => (starRingEnd ℂ) (spatialCutoffGradientShellKernel hf hL t ξ η) := by
  have hq := spatialCutoffCoefficientSymbols_integrable hf hL hfinite
  have h₀ := symbolRow_conj_kernel (spatialCutoffQ0Symbol hf hL)
    (integrableBoundedSymbol_memLp _ hq.2.1) hq.2.1 (fun _ => Complex.conj_ofReal _)
  have h₁ (i : Fin d) := multiplierCommutatorRow_coeFn (shellMomentumSymbol t i) _ _
    (symbolRow_conj_kernel (spatialCutoffQ1Symbol hf hL i)
      (integrableBoundedSymbol_memLp _ (hq.2.2 i)) (hq.2.2 i)
        (fun _ => Complex.conj_ofReal _))
  simpa only [spatialCutoffGradientRow, spatialCutoffGradientShellKernel, neg_one_mul] using
    rowAdd_conj_kernel _ _ _ _ (rowSmul_conj_kernel (-1) _ _ h₀)
      (rowSmul_conj_kernel Complex.I _ _
        (rowFinsetSum_conj_kernel Finset.univ _ _ (fun i _ => h₁ i))) ξ

theorem spatialCutoffGradient_supported_kernel
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L) (ε : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0)
    (ξ η : Point d) :
    l.symbol ξ *
      spatialCutoffGradientShellKernel hf hL (supportedMomentumShellTime (d := d) ε t) ξ η *
        u.symbol η =
      l.symbol ξ * spatialCutoffGradientKernel hf hL ξ η * u.symbol η := by
  by_cases hξ : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ
  · by_cases hη : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t η
    · simp only [spatialCutoffGradientShellKernel, spatialCutoffGradientKernel,
        shellMomentumSymbol_of_pos _ _ _ (frozenSupport_largerShell_pos ε t ξ hξ),
        shellMomentumSymbol_of_pos _ _ _ (frozenSupport_largerShell_pos ε t η hη)]
    · simp only [hu η (lt_of_not_ge hη), mul_zero]
  · simp only [hl ξ (lt_of_not_ge hξ), zero_mul]

theorem spatialCutoffGradientSandwich_kernel_and_hilbertSchmidtSq
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0) (t : ℝ)
    (l u : BoundedSymbol (Point d))
    (hl : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → l.symbol ξ = 0)
    (hu : ∀ ξ, frozenXSymbol ε ((d : ℝ) / 2) t ξ < 0 → u.symbol ξ = 0) :
    let A := l.operator volume *
      spatialCutoffGradientOperator hf hL (supportedMomentumShellTime (d := d) ε t) *
        u.operator volume
    let K := fun ξ η => l.symbol ξ * spatialCutoffGradientKernel hf hL ξ η * u.symbol η
    (∀ v : FreeL2 d, A v =ᵐ[volume] fun ξ => ∫ η, K ξ η * v η) ∧
      hilbertSchmidtSq A = ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal (‖K ξ η‖ ^ 2) := by
  let t' := supportedMomentumShellTime (d := d) ε t
  let a := multiplierSandwichRow l u (spatialCutoffGradientRow hf hL hfinite t')
  have hr := multiplierSandwich_rows l u _ _
    (spatialCutoffGradientOperator_rows hf hL hfinite t')
  have hk (ξ : Point d) : a ξ =ᵐ[volume] fun η => (starRingEnd ℂ)
      (l.symbol ξ * spatialCutoffGradientKernel hf hL ξ η * u.symbol η) := by
    exact (multiplierSandwichRow_coeFn l u _ _
      (spatialCutoffGradientRow_conj_kernel hf hL hfinite t') ξ).trans
        (Eventually.of_forall fun η => congrArg (starRingEnd ℂ)
          (spatialCutoffGradient_supported_kernel hf hL ε t l u hl hu ξ η))
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
    And.intro (rows_integralKernel _ a _ hr hk) (hilbertSchmidtSq_of_rows_kernel _ a _ hr hk)

end HighDimensionalNeumannPolya

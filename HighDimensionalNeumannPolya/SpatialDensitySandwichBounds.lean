module

public import HighDimensionalNeumannPolya.SourceCutoffFiniteReconstruction

/-!
Ordinary Fourier sandwiches of an actual integrable spatial density.
The single endpoint estimate uses the mixed Fourier factor. The two
endpoint estimate uses its literal kernel and the zero displacement
degree of the Gaussian overlap bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace Filter FourierTransform
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem norm_freeFourierCLM_le_one :
    ‖fourierCLM ℂ (FreeL2 d)‖ ≤ 1 := by
  refine (fourierCLM ℂ (FreeL2 d)).opNorm_le_bound zero_le_one ?_
  intro u
  change ‖(𝓕 u : FreeL2 d)‖ ≤ 1 * ‖u‖
  rw [Lp.norm_fourier_eq, one_mul]

theorem fourierDensity_rightLocalized_norm_le
    (q n : BoundedSymbol (Point d)) (hq : MemLp q.symbol 2 volume)
    (hn : MemLp n.symbol 2 volume) :
    hilbertSchmidtNorm (fourierConjugateSymbol q * n.operator volume) ≤
      Real.sqrt (∫ x, ‖q.symbol x‖ ^ 2) *
        Real.sqrt (∫ ξ, ‖n.symbol ξ‖ ^ 2) := by
  have h := hilbertSchmidtNorm_comp_left_le
    (mixedFourierFactor_isHilbertSchmidt q n hq hn) (fourierCLM ℂ (FreeL2 d))
  rw [fourier_mixedFactor_eq] at h
  exact h.trans ((mul_le_mul_of_nonneg_right norm_freeFourierCLM_le_one
    (hilbertSchmidtNorm_nonneg _)).trans_eq (by
      rw [one_mul, mixedFourierFactor_hilbertSchmidtNorm q n hq hn]))

theorem fourierDensity_leftLocalized_estimate
    (q l : BoundedSymbol (Point d)) (hq : MemLp q.symbol 2 volume)
    (hl : MemLp l.symbol 2 volume)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x) :
    IsHilbertSchmidt (l.operator volume * fourierConjugateSymbol q) ∧
      hilbertSchmidtNorm (l.operator volume * fourierConjugateSymbol q) ≤
        Real.sqrt (∫ x, ‖q.symbol x‖ ^ 2) *
          Real.sqrt (∫ ξ, ‖l.symbol ξ‖ ^ 2) := by
  have hlc : MemLp l.conjugate.symbol 2 volume := hl.congr_norm
    l.conjugate.measurable.aestronglyMeasurable
    (Eventually.of_forall fun ξ => (Complex.norm_conj _).symm)
  have hs := fourierDensity_rightLocalized_isHilbertSchmidt q l.conjugate hq hlc
  have hb := fourierDensity_rightLocalized_norm_le q l.conjugate hq hlc
  have he : (fourierConjugateSymbol q * l.conjugate.operator volume).adjoint =
      l.operator volume * fourierConjugateSymbol q := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      l.conjugate.adjoint_operator, (fourierDensity_selfAdjoint q hreal).adjoint_eq]
    have hh : l.conjugate.conjugate.operator volume = l.operator volume :=
      BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun ξ => starRingEnd_self_apply _)
    rw [hh]
    rfl
  refine ⟨by rw [← he]; exact hs.adjoint, ?_⟩
  rw [← he, hilbertSchmidtNorm_adjoint]
  simpa only [BoundedSymbol.conjugate, Complex.norm_conj] using hb

set_option maxHeartbeats 800000 in
theorem integrableDensity_sandwich_kernel_and_hilbertSchmidtSq
    (q l u : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x) :
    (∀ f : FreeL2 d,
      (l.operator volume * fourierConjugateSymbol q * u.operator volume) f =ᵐ[volume]
        fun ξ => ∫ η, l.symbol ξ * 𝓕 q.symbol (ξ - η) * u.symbol η * f η) ∧
      hilbertSchmidtSq (l.operator volume * fourierConjugateSymbol q * u.operator volume) =
        ∫⁻ ξ : Point d, ∫⁻ η : Point d,
          ENNReal.ofReal (‖l.symbol ξ * 𝓕 q.symbol (ξ - η) * u.symbol η‖ ^ 2) := by
  have hq₂ := integrableBoundedSymbol_memLp q hq
  have hr := fourierConjugateSymbol_rows q hq₂ hreal
  have hk := symbolRow_conj_kernel q hq₂ hq hreal
  refine ⟨?_, ?_⟩
  · change ∀ f : FreeL2 d,
      ((l.operator volume).comp ((fourierConjugateSymbol q).comp (u.operator volume))) f
        =ᵐ[volume] fun ξ => ∫ η, l.symbol ξ * 𝓕 q.symbol (ξ - η) * u.symbol η * f η
    exact rows_integralKernel _ (multiplierSandwichRow l u (symbolRow q hq₂)) _
      (multiplierSandwich_rows l u _ _ hr) (multiplierSandwichRow_coeFn l u _ _ hk)
  · change hilbertSchmidtSq
      ((l.operator volume).comp ((fourierConjugateSymbol q).comp (u.operator volume))) = _
    exact multiplierSandwich_hilbertSchmidtSq_eq l u _ (symbolRow q hq₂) _ hr hk

theorem integrableDensity_sandwich_hilbertSchmidtSq_le
    (q l u : BoundedSymbol (Point d)) (hq : Integrable q.symbol)
    (hreal : ∀ x, (starRingEnd ℂ) (q.symbol x) = q.symbol x)
    (hd : 4 ≤ d) {f g : Point d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hlf : ∀ ξ, l.symbol ξ = f (physicalMomentum ξ))
    (hug : ∀ ξ, u.symbol ξ = g (physicalMomentum ξ))
    (hi : ∀ v : Point d, Integrable (sourceEndpointOverlap f g v))
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ v : Point d, (∫ ξ, sourceEndpointOverlap f g v ξ) /
      weyl d 1 ((d : ℝ) / 2) ≤ C * Real.exp (-a * momentumLength v ^ 2)) :
    IsHilbertSchmidt (l.operator volume * fourierConjugateSymbol q * u.operator volume) ∧
      hilbertSchmidtSq (l.operator volume * fourierConjugateSymbol q * u.operator volume) ≤
        ENNReal.ofReal (C * displacementGaussianConstant a 0 *
          weyl d 1 ((d : ℝ) / 2) * ∫ x, ‖q.symbol x‖ ^ 2) := by
  have he : hilbertSchmidtSq
      (l.operator volume * fourierConjugateSymbol q * u.operator volume) =
      sourceEndpointDensityKernelSq q f g 0 := by
    rw [(integrableDensity_sandwich_kernel_and_hilbertSchmidtSq q l u hq hreal).2]
    apply lintegral_congr
    intro ξ
    apply lintegral_congr
    intro η
    simp only [norm_mul, mul_pow, hlf, hug,
      Nat.mul_zero, pow_zero, mul_one]
    congr 1
    ring
  have hb := sourceEndpointDensityKernelSq_le_spatial_mass q hq hreal hd hf hg hi ha hC hm 0
  rw [← he] at hb
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

end HighDimensionalNeumannPolya

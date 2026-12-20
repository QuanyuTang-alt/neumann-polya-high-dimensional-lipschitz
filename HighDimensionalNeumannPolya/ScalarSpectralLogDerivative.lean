module

public import HighDimensionalNeumannPolya.CompactParameterDerivative
public import HighDimensionalNeumannPolya.SpectralLogDerivative
public import HighDimensionalNeumannPolya.SpectralTraceLogResolventBridge

/-!
The classical logarithm has the same spectral derivative as its scalar
relative resolvent. Subtracting the quantum derivative gives the exact
relative-resolvent trace error divided by the spectral parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem compactScalar_hasDerivAt_spectralLog
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν)
    (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0)
    (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) {Λ : ℝ} (hΛ : 0 < Λ) :
    HasDerivAt (fun z : ℂ => ∫ ξ, Complex.log (1 - z⁻¹ * ν ξ))
      ((Λ⁻¹ : ℂ) * ∫ ξ, (1 - (Λ⁻¹ : ℂ) * ν ξ)⁻¹ - 1) (Λ : ℂ) := by
  let u₀ : Set ℂ := {z | z ≠ 0}
  have hz : (Λ : ℂ) ∈ u₀ := by
    change (Λ : ℂ) ≠ 0
    exact_mod_cast hΛ.ne'
  have hi : ContinuousOn (fun p : ℂ × Point d => p.1⁻¹)
      (u₀ ×ˢ (univ : Set (Point d))) :=
    continuousOn_fst.inv₀ (fun _ hp => hp.1)
  have hc : ContinuousOn (fun p : ℂ × Point d => 1 - p.1⁻¹ * ν p.2)
      (u₀ ×ˢ (univ : Set (Point d))) :=
    continuousOn_const.sub (hi.mul (hν.comp continuous_snd).continuousOn)
  obtain ⟨u, huopen, hΛu, huu, huslit⟩ := compactParameter_slit_neighborhood
    isOpen_ne hz hK hc (fun ξ _ => by
      have hh := one_sub_scalar_mem_slitPlane (hpos ξ) (inv_pos.mpr hΛ).le
      simpa only [Complex.ofReal_inv] using hh)
  have hsub : u ×ˢ K ⊆ u₀ ×ˢ (univ : Set (Point d)) :=
    prod_mono huu (subset_univ K)
  have hvar : ContinuousOn (fun p : ℂ × Point d => p.1⁻¹ * ν p.2) (u ×ˢ K) :=
    (hi.mul (hν.comp continuous_snd).continuousOn).mono hsub
  have hder : ContinuousOn (fun p : ℂ × Point d => -(p.1⁻¹ ^ 2 * ν p.2))
      (u ×ˢ K) :=
    ((hi.pow 2).mul (hν.comp continuous_snd).continuousOn).neg.mono hsub
  have h := compactParameter_hasDerivAt_principalLog_integral
    (huopen.mem_nhds hΛu) hK hvar hder (fun w hw ξ _ => by
      have hid : HasDerivAt (fun z : ℂ => z) 1 w := hasDerivAt_id w
      simpa only [Pi.inv_apply, div_eq_mul_inv, neg_mul, one_mul, inv_pow] using
        (hid.inv (huu hw)).mul_const (ν ξ))
    huslit (fun _ ξ hξ => by rw [hsupp ξ hξ, mul_zero])
    (fun ξ hξ => by rw [hsupp ξ hξ, mul_zero, neg_zero])
  have he : (∫ ξ, -(-((Λ : ℂ)⁻¹ ^ 2 * ν ξ)) / (1 - (Λ : ℂ)⁻¹ * ν ξ)) =
      (Λ⁻¹ : ℂ) * ∫ ξ, (1 - (Λ⁻¹ : ℂ) * ν ξ)⁻¹ - 1 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      have hn : 1 - (Λ : ℂ)⁻¹ * ν ξ ≠ 0 := by
        simpa only [Complex.ofReal_inv] using Complex.slitPlane_ne_zero
          (one_sub_scalar_mem_slitPlane (hpos ξ) (inv_pos.mpr hΛ).le)
      dsimp only
      rw [neg_neg, div_eq_mul_inv]
      have hh : ((Λ : ℂ)⁻¹ * ν ξ) * (1 - (Λ : ℂ)⁻¹ * ν ξ)⁻¹ =
          (1 - (Λ : ℂ)⁻¹ * ν ξ)⁻¹ - 1 := by
        calc
          _ = (1 - (1 - (Λ : ℂ)⁻¹ * ν ξ)) *
              (1 - (Λ : ℂ)⁻¹ * ν ξ)⁻¹ := by ring
          _ = _ := by rw [sub_mul, one_mul, mul_inv_cancel₀ hn]
      calc
        _ = (Λ : ℂ)⁻¹ * (((Λ : ℂ)⁻¹ * ν ξ) *
            (1 - (Λ : ℂ)⁻¹ * ν ξ)⁻¹) := by ring
        _ = _ := congrArg (fun w : ℂ => (Λ : ℂ)⁻¹ * w) hh
  convert h using 1
  exact he.symm

theorem compactScalar_hasDerivAt_real_spectralLog
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν)
    (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0)
    (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) {Λ : ℝ} (hΛ : 0 < Λ) :
    HasDerivAt (fun L : ℝ => ∫ ξ, Complex.log (1 - (L⁻¹ : ℂ) * ν ξ))
      ((Λ⁻¹ : ℂ) * ∫ ξ, (1 - (Λ⁻¹ : ℂ) * ν ξ)⁻¹ - 1) Λ := by
  simpa only [Complex.ofReal_inv] using
    (compactScalar_hasDerivAt_spectralLog hν hK hsupp hpos hΛ).comp_ofReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasDerivAt_spectralTraceLogDifference (A : TraceOperator H H)
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν)
    (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0)
    (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) (V : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator)) :
    HasDerivAt (spectralTraceLogDifference A ν V)
      ((Λ⁻¹ : ℂ) * scalarRelativeResolventTraceError A ν V Λ) Λ := by
  have h := (TraceOperator.hasDerivAt_trace_spectralLog A hΛ hA).sub
    ((compactScalar_hasDerivAt_real_spectralLog hν hK hsupp hpos hΛ).const_mul (V : ℂ))
  convert h using 1
  · rfl
  · unfold scalarRelativeResolventTraceError
    ring

theorem spectralTraceLogDifference_deriv_norm_le (A : TraceOperator H H)
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν)
    (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0)
    (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) (V : ℝ) {Λ C : ℝ} (hΛ : 0 < Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator))
    (hb : ‖scalarRelativeResolventTraceError A ν V Λ‖ ≤ Λ⁻¹ * C) :
    ‖deriv (spectralTraceLogDifference A ν V) Λ‖ ≤ Λ⁻¹ ^ 2 * C := by
  rw [(hasDerivAt_spectralTraceLogDifference A hν hK hsupp hpos V hΛ hA).deriv,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hΛ.le)).trans_eq (by ring)

theorem spectralTraceLogDifference_analytic_norm_le (A : TraceOperator H H)
    {ν : Point d → ℂ} {K : Set (Point d)} (hν : Continuous ν)
    (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → ν ξ = 0)
    (hpos : ∀ ξ, NoPositiveRealValue (ν ξ)) (V : ℝ) {Λ Λ₀ C : ℝ}
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ)
    (hA : ∀ r : ℝ, 0 < r → IsUnit (1 - (r⁻¹ : ℂ) • A.operator))
    (hb : ∀ L : ℝ, Λ₀ ≤ L → ‖scalarRelativeResolventTraceError A ν V L‖ ≤ L⁻¹ * C) :
    ‖spectralTraceLogDifference A ν V Λ‖ +
      Λ * ‖deriv (spectralTraceLogDifference A ν V) Λ‖ ≤ Λ⁻¹ * (2 * C) := by
  have hΛpos := hΛ₀.trans_le hΛ
  have hlog := spectralTraceLogDifference_norm_le_of_relative_error A hν hK hsupp hpos
    V hΛ₀ hΛ hA hb
  have hder := spectralTraceLogDifference_deriv_norm_le A hν hK hsupp hpos
    V hΛpos hA (hb Λ hΛ)
  have he : Λ⁻¹ * C + Λ * (Λ⁻¹ ^ 2 * C) = Λ⁻¹ * (2 * C) := by
    have hi := mul_inv_cancel₀ hΛpos.ne'
    calc
      _ = Λ⁻¹ * C + (Λ * Λ⁻¹) * Λ⁻¹ * C := by ring
      _ = _ := by rw [hi]; ring
  exact (add_le_add hlog (mul_le_mul_of_nonneg_left hder hΛpos.le)).trans_eq he

end HighDimensionalNeumannPolya

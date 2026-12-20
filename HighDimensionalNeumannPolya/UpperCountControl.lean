module

public import HighDimensionalNeumannPolya.UpperCountShift

/-! Domination by a single finite count throughout parameter space
and eventual equality at protected thresholds. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
namespace HighDimensionalNeumannPolya
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T S : H →L[ℂ] H} {l s : ℝ}

theorem index_pullback_shift {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : H →L[ℂ] H) (B : K →L[ℂ] K) (J : H →L[ℂ] K)
    (he : ∀ x, ⟪x,A x⟫_ℂ = ⟪J x,B (J x)⟫_ℂ)
    (hn : ∀ x, s * ‖J x‖^2 ≤ l * ‖x‖^2) :
    operatorPositiveIndex (A - (l:ℂ) • 1) ≤ operatorPositiveIndex (B - (s:ℂ) • 1) := by
  apply operatorPositiveIndex_le_of_pullback _ _ J.toLinearMap
  intro x
  rw [shift_inner,shift_inner,he]
  exact sub_le_sub_left (hn x) _

variable [CompleteSpace H]

theorem upperCount_sandwich (hc : IsTraceClass T) (hs : IsSelfAdjoint S)
    {t : ℝ} (ht : 0 < t) (hb : ‖S‖ ≤ t⁻¹) (hl : 0 < l) :
    upperCount (S * T * S) l ≤ upperCount T (l*t^2) := by
  apply Nat.cast_le.mpr
  refine ENat.toNat_le_toNat (index_pullback_shift _ _ S
    (selfAdjoint_congruence_inner S T hs) ?_) (hc.operatorPositiveIndex_lt_top (by positivity)).ne
  intro x
  have h := (S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [inv_mul_eq_div,le_div_iff₀ ht,mul_comm] at h
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hl.le

theorem upperCount_protected (hc : IsTraceClass T) (ht : IsSelfAdjoint T)
    (hl : 0 < l) {B : ℕ → H →L[ℂ] H} (hb : ∀ n, IsTraceClass (B n))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ n, 0 ≤ r n)
    (he : ∀ n, ‖B n - T‖ ≤ r n) :
    ∀ᶠ n in atTop, upperCount (B n) (l + r n) = upperCount T l := by
  have hs : Tendsto (fun n => l + r n + r n) atTop (𝓝 l) := by
    simpa only [add_zero] using (hr.const_add l).add hr
  filter_upwards [upperCount_right ht hc hl hs
    (fun n => (le_add_of_nonneg_right (hn n)).trans (le_add_of_nonneg_right (hn n)))] with n h
  apply le_antisymm (upperCount_shift_le hc hl (by simpa using he n))
  have hp : 0 < l + r n := add_pos_of_pos_of_nonneg hl (hn n)
  rw [← h]
  exact upperCount_shift_le (hb n) hp (by rw [norm_sub_rev,add_sub_cancel_left]; exact he n)

end HighDimensionalNeumannPolya

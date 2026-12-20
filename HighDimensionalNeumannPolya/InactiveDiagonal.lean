module

public import HighDimensionalNeumannPolya.BasisDiag
public import HighDimensionalNeumannPolya.FiniteKernelCongruence

/-! Positive changes on coordinates omitted by the numerator.
These preserve both versions of the count and give an explicit
uniform inverse error on the regular set. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {b : OrthonormalBasis ι ℂ H} {a c : ι → ℝ} {W : H →L[ℂ] H} {r : ℝ}

structure InactiveChange (b : OrthonormalBasis ι ℂ H) (W : H →L[ℂ] H)
    (a c : ι → ℝ) (r : ℝ) : Prop where
  self : IsSelfAdjoint W
  pos : 0 < r
  inactive : ∀ i, a i ≠ c i → W (b i) = 0 ∧ r ≤ a i ∧ r ≤ c i

namespace InactiveChange
variable (h : InactiveChange b W a c r)
include h

theorem congruence : ∃ R : H →L[ℂ] H, IsUnit R ∧ IsSelfAdjoint R ∧
    R * (basisDiag b a - W) * R = basisDiag b c - W := by
  classical
  let s (i : ι) : ℝ := if a i = c i then 1 else Real.sqrt (c i / a i)
  have hs (i : ι) : s i ≠ 0 := by
    by_cases hi : a i = c i
    · simp [s,hi]
    · rw [show s i = _ from ite_eq_right hi]
      exact (Real.sqrt_pos.mpr (div_pos (h.pos.trans_le (h.inactive i hi).2.2)
        (h.pos.trans_le (h.inactive i hi).2.1))).ne'
  have he (i : ι) : s i * a i * s i = c i := by
    by_cases hi : a i = c i
    · simp [s,hi]
    · have ha := h.pos.trans_le (h.inactive i hi).2.1
      have hc := h.pos.trans_le (h.inactive i hi).2.2
      rw [mul_right_comm,← sq,show s i = _ from ite_eq_right hi,Real.sq_sqrt (by positivity)]
      exact div_mul_cancel₀ _ ha.ne'
  have hv := basisDiag_annihilate b h.self (a:=fun i => s i - 1) (fun i hi =>
    (h.inactive i (fun heq => hi (by simp [s,heq]))).1)
  rw [← basisDiag_sub b s (fun _ => 1),basisDiag_one,mul_sub,sub_mul,mul_one,one_mul,
    sub_eq_zero,sub_eq_zero] at hv
  refine ⟨basisDiag b s,basisDiag_unit b hs,basisDiag_self b s,?_⟩
  rw [mul_sub,sub_mul,hv.2,hv.1,basisDiag_mul,basisDiag_mul]
  simp only [he]

theorem unit (ha : IsUnit (basisDiag b a - W)) : IsUnit (basisDiag b c - W) := by
  obtain ⟨R,hr,_,he⟩ := h.congruence
  exact he ▸ (hr.mul ha).mul hr

theorem count [FiniteDimensional ℂ H] (q : Bool) :
    finiteMatrixNegativeCountWithInclusion q (basisDiag b a - W) =
      finiteMatrixNegativeCountWithInclusion q (basisDiag b c - W) := by
  obtain ⟨R,hr,hs,he⟩ := h.congruence
  have hh := finiteMatrixNegativeCountWithInclusion_invertible_congruence q _ R
    ((basisDiag_self b a).sub h.self) hr
  rw [hs.adjoint_eq,he] at hh
  exact hh.symm

theorem inverse (ha : IsUnit (basisDiag b a - W)) :
    ‖Ring.inverse (basisDiag b a - W) - Ring.inverse (basisDiag b c - W)‖ ≤ r⁻¹ := by
  let e (i : ι) := (a i)⁻¹ - (c i)⁻¹
  have hzero := basisDiag_annihilate b h.self (a:=e) (fun i hi =>
    (h.inactive i (fun he => hi (by simp [e,he]))).1)
  have he (i : ι) : a i * e i * c i = c i - a i := by
    by_cases hi : a i = c i
    · simp [e,hi]
    · have hp := h.pos.trans_le (h.inactive i hi).2.1
      have hq := h.pos.trans_le (h.inactive i hi).2.2
      unfold e
      field_simp
  have hc := h.unit ha
  have hi : Ring.inverse (basisDiag b a - W) - Ring.inverse (basisDiag b c - W) =
      basisDiag b e := by
    apply ha.mul_left_cancel
    apply hc.mul_right_cancel
    rw [mul_sub _ (Ring.inverse _) _,Ring.mul_inverse_cancel _ ha,sub_mul 1 _ _,one_mul,mul_assoc _ (Ring.inverse _) _,
      Ring.inverse_mul_cancel _ hc,mul_one,sub_sub_sub_cancel_right,
      sub_mul _ W (basisDiag b e),hzero.1,sub_zero,mul_sub _ (basisDiag b c) W, mul_assoc _ (basisDiag b e) W,hzero.2,
      mul_zero,sub_zero,basisDiag_mul,basisDiag_mul,basisDiag_sub]
    simp only [he]
  rw [hi]
  apply basisDiag_norm b (inv_pos.mpr h.pos).le
  intro i
  by_cases hi : a i = c i
  · simp [e,hi,(inv_pos.mpr h.pos).le]
  · obtain ⟨_,hp,hq⟩ := h.inactive i hi
    unfold e
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (inv_pos.mpr (h.pos.trans_le hq)).le).trans
      (by simpa [one_div] using one_div_le_one_div_of_le h.pos hp),
      (sub_le_self _ (inv_pos.mpr (h.pos.trans_le hp)).le).trans
        (by simpa [one_div] using one_div_le_one_div_of_le h.pos hq)⟩

end InactiveChange
end HighDimensionalNeumannPolya

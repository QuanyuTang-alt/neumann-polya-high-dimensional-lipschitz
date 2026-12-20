module

public import HighDimensionalNeumannPolya.ProjectionWords
public import HighDimensionalNeumannPolya.ProjectionIntertwiner

/-!
The literal three-weight numerator and its free reference, with a
supported damped term `L`. The relative defects follow from the
individual multiplier commutators and `L`, rather than being premises.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def threeWeightNumerator (P U V K L : H →L[ℂ] H) : H →L[ℂ] H :=
  V * P * U + U * P * V - U * P * K * P * U + L

def threeWeightReference (U V K : H →L[ℂ] H) : H →L[ℂ] H :=
  V * U + U * V - U * K * U

omit [CompleteSpace H] in
theorem threeWeight_defect (P U V K L : H →L[ℂ] H) (hPP : P * P = P) :
    threeWeightNumerator P U V K L - threeWeightReference U V K * P =
      (U * K - V) * (U * P - P * U) - U * (V * P - P * V) +
        U * (K * P - P * K) * P * U + L := by
  have hP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
  simp only [threeWeightNumerator, threeWeightReference, mul_sub, sub_mul,
    add_mul, mul_assoc, hP]
  noncomm_ring

theorem threeWeightNumerator_selfAdjoint {P U V K L : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hU : IsSelfAdjoint U) (hV : IsSelfAdjoint V)
    (hK : IsSelfAdjoint K) (hL : IsSelfAdjoint L) :
    IsSelfAdjoint (threeWeightNumerator P U V K L) := by
  rw [isSelfAdjoint_iff]
  simp only [threeWeightNumerator, star_add, star_sub, star_mul,
    hP.star_eq, hU.star_eq, hV.star_eq, hK.star_eq, hL.star_eq, mul_assoc]
  abel

theorem threeWeightReference_selfAdjoint {U V K : H →L[ℂ] H}
    (hU : IsSelfAdjoint U) (hV : IsSelfAdjoint V) (hK : IsSelfAdjoint K) :
    IsSelfAdjoint (threeWeightReference U V K) := by
  rw [isSelfAdjoint_iff]
  simp only [threeWeightReference, star_sub, star_add, star_mul,
    hU.star_eq, hV.star_eq, hK.star_eq, mul_assoc]
  abel

def threeWeightDefectBudget (u v k : ProjectionLetter H) (s : ℝ) : ℝ :=
  ((u.bound : ℝ) * k.bound + v.bound) * u.commutatorBound +
    (u.bound : ℝ) * v.commutatorBound +
      (u.bound : ℝ) ^ 2 * k.commutatorBound + s

def threeWeightReferenceBudget (u v k : ProjectionLetter H) : ℝ :=
  projectionCommutatorBudget [v, u] + projectionCommutatorBudget [u, v] +
    projectionCommutatorBudget [u, k, u]

set_option maxHeartbeats 600000 in
theorem threeWeight_defect_control {P : H →L[ℂ] H} (hPP : P * P = P)
    (hnP : ‖P‖ ≤ 1) {B : ℝ} (_hB : 0 ≤ B) (u v k : ProjectionLetter H)
    (hu : ProjectionLetterControlled P B u) (hv : ProjectionLetterControlled P B v)
    (hk : ProjectionLetterControlled P B k)
    {L : H →L[ℂ] H} (hL : IsHilbertSchmidt L) {s : ℝ}
    (hnL : hilbertSchmidtNorm L ≤ s * Real.sqrt B) :
    IsHilbertSchmidt
      (threeWeightNumerator P u.operator v.operator k.operator L -
        threeWeightReference u.operator v.operator k.operator * P) ∧
      hilbertSchmidtNorm
        (threeWeightNumerator P u.operator v.operator k.operator L -
          threeWeightReference u.operator v.operator k.operator * P) ≤
            threeWeightDefectBudget u v k s * Real.sqrt B := by
  rw [threeWeight_defect _ _ _ _ _ hPP]
  have h₁ := hu.2.1.comp_left (u.operator * k.operator - v.operator)
  have h₂ := hv.2.1.comp_left u.operator
  have h₃ := ((hk.2.1.comp_left u.operator).comp_right P).comp_right u.operator
  refine ⟨((h₁.sub h₂).add h₃).add hL, ?_⟩
  have hn₁ : ‖u.operator * k.operator - v.operator‖ ≤
      (u.bound : ℝ) * k.bound + v.bound :=
    (norm_sub_le _ _).trans
      (add_le_add ((norm_mul_le _ _).trans
        (mul_le_mul hu.1 hk.1 (norm_nonneg _) u.bound.coe_nonneg)) hv.1)
  have hb₁ : hilbertSchmidtNorm
      ((u.operator * k.operator - v.operator) * (u.operator * P - P * u.operator)) ≤
        (((u.bound : ℝ) * k.bound + v.bound) * u.commutatorBound) * Real.sqrt B := by
    calc
      _ ≤ ‖u.operator * k.operator - v.operator‖ *
          hilbertSchmidtNorm (u.operator * P - P * u.operator) :=
        hilbertSchmidtNorm_comp_left_le hu.2.1 _
      _ ≤ ((u.bound : ℝ) * k.bound + v.bound) *
          ((u.commutatorBound : ℝ) * Real.sqrt B) :=
        mul_le_mul hn₁ hu.2.2 (hilbertSchmidtNorm_nonneg _) (by positivity)
      _ = _ := by ring
  have hb₂ : hilbertSchmidtNorm (u.operator * (v.operator * P - P * v.operator)) ≤
      ((u.bound : ℝ) * v.commutatorBound) * Real.sqrt B := by
    calc
      _ ≤ ‖u.operator‖ * hilbertSchmidtNorm (v.operator * P - P * v.operator) :=
        hilbertSchmidtNorm_comp_left_le hv.2.1 _
      _ ≤ (u.bound : ℝ) * ((v.commutatorBound : ℝ) * Real.sqrt B) :=
        mul_le_mul hu.1 hv.2.2 (hilbertSchmidtNorm_nonneg _) u.bound.coe_nonneg
      _ = _ := by ring
  have hb₃ : hilbertSchmidtNorm (u.operator * (k.operator * P - P * k.operator) *
      P * u.operator) ≤ ((u.bound : ℝ) ^ 2 * k.commutatorBound) * Real.sqrt B := by
    calc
      _ ≤ ‖u.operator‖ * hilbertSchmidtNorm
          (u.operator * (k.operator * P - P * k.operator) * P) :=
        hilbertSchmidtNorm_comp_right_le ((hk.2.1.comp_left u.operator).comp_right P) _
      _ ≤ ‖u.operator‖ * hilbertSchmidtNorm
          (u.operator * (k.operator * P - P * k.operator)) :=
        mul_le_mul_of_nonneg_left
          (hilbertSchmidtNorm_mul_contraction_right (hk.2.1.comp_left u.operator) hnP)
          (norm_nonneg _)
      _ ≤ ‖u.operator‖ * (‖u.operator‖ * hilbertSchmidtNorm (k.operator * P - P * k.operator)) :=
        mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_left_le hk.2.1 _) (norm_nonneg _)
      _ ≤ (u.bound : ℝ) * ((u.bound : ℝ) *
          ((k.commutatorBound : ℝ) * Real.sqrt B)) :=
        mul_le_mul hu.1
          (mul_le_mul hu.1 hk.2.2 (hilbertSchmidtNorm_nonneg _) u.bound.coe_nonneg)
          (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)) u.bound.coe_nonneg
      _ = _ := by ring
  calc
    _ ≤ (hilbertSchmidtNorm
        ((u.operator * k.operator - v.operator) * (u.operator * P - P * u.operator)) +
        hilbertSchmidtNorm (u.operator * (v.operator * P - P * v.operator))) +
        hilbertSchmidtNorm (u.operator * (k.operator * P - P * k.operator) * P * u.operator) +
        hilbertSchmidtNorm L :=
      (hilbertSchmidtNorm_add_le ((h₁.sub h₂).add h₃) hL).trans
        (add_le_add ((hilbertSchmidtNorm_add_le (h₁.sub h₂) h₃).trans
          (add_le_add (hilbertSchmidtNorm_sub_le h₁ h₂) le_rfl)) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add (add_le_add hb₁ hb₂) hb₃) hnL).trans_eq
      (by unfold threeWeightDefectBudget; ring)

variable [SeparableSpace H]

theorem threeWeight_reference_commutator_control {P : H →L[ℂ] H}
    (hPP : P * P = P) (hnP : ‖P‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (u v k : ProjectionLetter H)
    (hu : ProjectionLetterControlled P B u) (hv : ProjectionLetterControlled P B v)
    (hk : ProjectionLetterControlled P B k) :
    IsHilbertSchmidt (threeWeightReference u.operator v.operator k.operator * P -
      P * threeWeightReference u.operator v.operator k.operator) ∧
      hilbertSchmidtNorm (threeWeightReference u.operator v.operator k.operator * P -
        P * threeWeightReference u.operator v.operator k.operator) ≤
          threeWeightReferenceBudget u v k * Real.sqrt B := by
  have hc : ∀ z ∈ [u, v, k], ProjectionLetterControlled P B z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hk
  have h₁ := projectionWord_estimates P hPP hnP hB [v, u]
    (fun z hz => hc z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto))
  have h₂ := projectionWord_estimates P hPP hnP hB [u, v]
    (fun z hz => hc z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto))
  have h₃ := projectionWord_estimates P hPP hnP hB [u, k, u]
    (fun z hz => hc z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto))
  have he : threeWeightReference u.operator v.operator k.operator * P -
      P * threeWeightReference u.operator v.operator k.operator =
        (projectionFreeProduct [v, u] * P - P * projectionFreeProduct [v, u]) +
          (projectionFreeProduct [u, v] * P - P * projectionFreeProduct [u, v]) -
            (projectionFreeProduct [u, k, u] * P - P * projectionFreeProduct [u, k, u]) := by
    simp only [threeWeightReference, projectionFreeProduct, mul_one, mul_assoc]
    noncomm_ring
  rw [he]
  refine ⟨(h₁.1.add h₂.1).sub h₃.1, ?_⟩
  calc
    _ ≤ (hilbertSchmidtNorm (projectionFreeProduct [v, u] * P - P * projectionFreeProduct [v, u]) +
        hilbertSchmidtNorm (projectionFreeProduct [u, v] * P - P * projectionFreeProduct [u, v])) +
        hilbertSchmidtNorm (projectionFreeProduct [u, k, u] * P - P * projectionFreeProduct [u, k, u]) :=
      (hilbertSchmidtNorm_sub_le (h₁.1.add h₂.1) h₃.1).trans
        (add_le_add (hilbertSchmidtNorm_add_le h₁.1 h₂.1) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add h₁.2.1 h₂.2.1) h₃.2.1).trans_eq
      (by unfold threeWeightReferenceBudget; ring)

theorem threeWeight_twoDefect_control {P : H →L[ℂ] H}
    (hPP : P * P = P) (hnP : ‖P‖ ≤ 1) (hnPc : ‖1 - P‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (u v k : ProjectionLetter H)
    (hu : ProjectionLetterControlled P B u) (hv : ProjectionLetterControlled P B v)
    (hk : ProjectionLetterControlled P B k)
    {L : H →L[ℂ] H} (hL : IsHilbertSchmidt L) {s : ℝ}
    (hnL : hilbertSchmidtNorm L ≤ s * Real.sqrt B) :
    let A := threeWeightNumerator P u.operator v.operator k.operator L
    let b := threeWeightReference u.operator v.operator k.operator
    IsHilbertSchmidt (A * P - P * b) ∧ IsHilbertSchmidt (A * (1 - P)) ∧
      hilbertSchmidtNorm (A * P - P * b) + hilbertSchmidtNorm (A * (1 - P)) ≤
        (2 * threeWeightDefectBudget u v k s + threeWeightReferenceBudget u v k) *
          Real.sqrt B := by
  let A := threeWeightNumerator P u.operator v.operator k.operator L
  let b := threeWeightReference u.operator v.operator k.operator
  let E := A - b * P
  have hE := threeWeight_defect_control hPP hnP hB u v k hu hv hk hL hnL
  have hc := threeWeight_reference_commutator_control hPP hnP hB u v k hu hv hk
  have he₁ : A * P - P * b = E * P + (b * P - P * b) := by
    dsimp only [E]
    simp only [sub_mul, mul_assoc, hPP]
    abel
  have he₂ : A * (1 - P) = E * (1 - P) := by
    dsimp only [E]
    simp only [mul_sub, sub_mul, mul_one, mul_assoc, hPP]
    abel
  have h₁ : IsHilbertSchmidt (A * P - P * b) :=
    he₁ ▸ (hE.1.comp_right P).add hc.1
  have h₂ : IsHilbertSchmidt (A * (1 - P)) := he₂ ▸ hE.1.comp_right (1 - P)
  refine ⟨h₁, h₂, ?_⟩
  have hn₁ : hilbertSchmidtNorm (A * P - P * b) ≤
      (threeWeightDefectBudget u v k s + threeWeightReferenceBudget u v k) * Real.sqrt B := by
    rw [he₁]
    exact ((hilbertSchmidtNorm_add_le (hE.1.comp_right P) hc.1).trans
      (add_le_add ((hilbertSchmidtNorm_mul_contraction_right hE.1 hnP).trans hE.2)
        hc.2)).trans_eq (by ring)
  have hn₂ : hilbertSchmidtNorm (A * (1 - P)) ≤
      threeWeightDefectBudget u v k s * Real.sqrt B := by
    rw [he₂]
    exact (hilbertSchmidtNorm_mul_contraction_right hE.1 hnPc).trans hE.2
  exact (add_le_add hn₁ hn₂).trans_eq (by ring)

theorem threeWeight_smooth_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hPP : P * P = P) (hnP : ‖P‖ ≤ 1) (hnPc : ‖1 - P‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (u v k : ProjectionLetter H)
    (hu : ProjectionLetterControlled P B u) (hv : ProjectionLetterControlled P B v)
    (hk : ProjectionLetterControlled P B k)
    (hsu : IsSelfAdjoint u.operator) (hsv : IsSelfAdjoint v.operator)
    (hsk : IsSelfAdjoint k.operator)
    {L : H →L[ℂ] H} (hsL : IsSelfAdjoint L) (hL : IsHilbertSchmidt L) {s : ℝ}
    (hnL : hilbertSchmidtNorm L ≤ s * Real.sqrt B) :
    let A := threeWeightNumerator P u.operator v.operator k.operator L
    let b := threeWeightReference u.operator v.operator k.operator
    IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A - cfc (fun z : ℂ => f z.re) b * P) ∧
      hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
        cfc (fun z : ℂ => f z.re) b * P) ≤
          (3 * (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
            (2 * threeWeightDefectBudget u v k s + threeWeightReferenceBudget u v k) *
              Real.sqrt B := by
  have hd := threeWeight_twoDefect_control hPP hnP hnPc hB u v k hu hv hk hL hnL
  have h := smoothCfc_twoDefect_control hf hcomp hf₀
    (threeWeightNumerator_selfAdjoint hP hsu hsv hsk hsL)
    (threeWeightReference_selfAdjoint hsu hsv hsk) hP hd.1 hd.2.1
  refine ⟨h.1, h.2.trans ?_⟩
  have ht : 0 ≤ 3 * (2 * Real.pi)⁻¹ *
      (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hd.2.2 ht).trans_eq (by ring)

end HighDimensionalNeumannPolya

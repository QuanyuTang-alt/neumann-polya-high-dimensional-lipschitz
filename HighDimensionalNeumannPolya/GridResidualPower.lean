module

public import HighDimensionalNeumannPolya.GridComparisonPowers

/-! Removing the auxiliary scale from the finite Schur estimate. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
namespace GridCostRange
variable {d : ℕ} {ε : ℝ≥0} {q g t S m : ℝ} (h : GridCostRange d ε q)
include h

theorem slots : PowerCap d 3 1 (2*d+1:ℝ) :=
  ((h.num 2).left h.dim).add (h.num 1)

theorem sizeCap : PowerCap d 6 1 (signedSize d) :=
  ((h.dim.left (h.num 2)).add (h.num 1)).pow 2

theorem residual (ht : q ≤ t) (hg : 0 < g) (hi : g⁻¹ ≤ d)
    (hs : 0 ≤ S) (hm : 0 ≤ m) :
    gridComparisonCost d (Fintype.card (SignedSlot d)) ε t ((d:ℝ)^40000) (2*d) g
      ((d:ℝ)^100) ((d:ℝ)^12000) ((d:ℝ)^3000) ((d:ℝ)^1000*S)
      (d*(signedSize d * ((d:ℝ)^1300*m))^2) ≤ (d:ℝ)⁻¹*S + (d:ℝ)^199999*m^2 := by
  let E := ((d:ℝ)^200000)⁻¹*S + m^2
  have hd : 0 < (d:ℝ) := h.dim.pos
  have he : S ≤ (d:ℝ)^200000*E := by
    unfold E
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hv := ((PowerCap.val h.two 1000).left (PowerCap.unit h.two hs)).rescale he
  have hh := (PowerCap.val h.two 1300).left (PowerCap.unit h.two hm)
  have hh' := h.dim.left (h.sizeCap.left hh).sq_cap
  have hk := hh'.rescale (k:=0) (show m^2 ≤ (d:ℝ)^0*E by
    rw [pow_zero,one_mul]; exact le_add_of_nonneg_left (by positivity))
  refine (h.compare_bound ht hg hi hv (hk.raise (by decide))).bound.trans_eq ?_
  have hh₀ : (d:ℝ)^199999 * ((d:ℝ)^200000)⁻¹ = (d:ℝ)⁻¹ := by
    rw [pow_succ (d:ℝ) 199999,mul_inv_rev,← mul_assoc,mul_comm _ (d:ℝ)⁻¹,
      mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  unfold E
  rw [mul_add,← mul_assoc,hh₀]

end GridCostRange
end HighDimensionalNeumannPolya

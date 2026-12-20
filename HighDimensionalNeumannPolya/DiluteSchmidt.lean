module

public import HighDimensionalNeumannPolya.DilutePositionHS

/-! Squared Hilbert--Schmidt bound in terms of the heat content
of the set carrying the second cutoff and its gradient. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {D : ℝ}
namespace Dilute
variable {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
  (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)

theorem square_le (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 1 ≤ D) :
    hilbertSchmidtSq (squareTerm D hf) ≤ bound D hf hL := by
  have h₀ := zero_le_one.trans hD
  rw [squareTerm,(spatialDensitySquareSandwich_kernel_and_hilbertSchmidtSq _
    (spatialCutoffPositionSymbol_integrable hf hfin) (position_real hf) 0 0 _ _
      (mask_support h₀) (mask_support h₀)).2]
  apply bound_of_kernel D hf hL hD
  · intro ξ η h
    simp [spatialDensitySquareKernel,mask_out h]
  · intro ξ η h
    simp [spatialDensitySquareKernel,mask_out h]
  intro ξ η hx hy
  rw [spatialDensitySquareKernel,mask_in hx,mask_in hy,one_mul,mul_one,norm_mul,mul_pow,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,momentum_flip]
  have hp := position_le hf hL (ξ-η)
  have hn : 0 ≤ spectrum hf hL (ξ-η) := (sq_nonneg _).trans hp
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (hp.trans (le_mul_of_one_le_left hn (one_le_two.trans (two_le_factor D))))
    (sq_nonneg _) (poly_pos _).le

theorem gradient_le (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 1 ≤ D) :
    hilbertSchmidtSq (gradientTerm D hf hL) ≤ bound D hf hL := by
  have h₀ := zero_le_one.trans hD
  have h := (spatialCutoffGradientSandwich_kernel_and_hilbertSchmidtSq hf hL hfin 0 0 _ _
    (mask_support h₀) (mask_support h₀)).2
  dsimp only at h
  rw [gradientTerm,time,h]
  apply bound_of_kernel D hf hL hD
  · intro ξ η hh
    simp [mask_out hh]
  · intro ξ η hh
    simp [mask_out hh]
  intro ξ η hx hy
  rw [mask_in hx,mask_in hy,one_mul,mul_one]
  exact (gradient_kernel_le hf hL ξ η).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (two_le_factor _) (densitySpectrum_nonneg _ _)) (poly_pos _).le)

theorem doubled_le (hfin : volume (Ω : Set (Point d)) < ∞) (hD : 1 ≤ D) :
    hilbertSchmidtSq (doubled D hf hL) ≤ 28 * bound D hf hL := by
  have ha := left_le D hf hL hfin hD
  have hb := right_le D hf hL hfin hD
  have hc := square_le hf hL hfin hD
  have hg := gradient_le hf hL hfin hD
  have hh {A B : FreeL2 d →L[ℂ] FreeL2 d} {a b : ℝ≥0∞}
      (hu : hilbertSchmidtSq A ≤ a) (hv : hilbertSchmidtSq B ≤ b) :
      hilbertSchmidtSq (A+B) ≤ 2 * (a+b) :=
    (hilbertSchmidtSq_add_le _ _).trans (mul_le_mul' le_rfl (add_le_add hu hv))
  rw [expansion D hf hL (zero_le_one.trans hD)]
  exact (hh (hh (hh ha hb) hc) (hh hg hg)).trans_eq (by ring)

def heatCost (D L : ℝ) := 28 * (overlapCost * factor D * size L ^ 2)

theorem heatCost_pos (D : ℝ) (hL : 0 ≤ L) : 0 < heatCost D L := by
  have := overlapCost_pos
  have := factor_pos D
  have := size_pos hL
  unfold heatCost
  positivity

theorem doubled_hs {S : Opens (Point d)} (hd : 0 < d) (hfin : volume (Ω : Set (Point d)) < ∞)
    (hD : 1 ≤ D) (hs : volume (S : Set (Point d)) < ∞) (h : Supported Ω S f) :
    IsHilbertSchmidt (doubled D hf hL) ∧
    hilbertSchmidtNorm (doubled D hf hL)^2 ≤ heatCost D L * heatSize S hs := by
  have h₁ : bound D hf hL ≤ ENNReal.ofReal (overlapCost * factor D * size L^2 * heatSize S hs) :=
    envelope_integral (coeff_family hf hL hfin h) hd (factor_pos _).le (size_pos hL).le hs
  have h₂ := (doubled_le hf hL hfin hD).trans (mul_le_mul' le_rfl h₁)
  have hk : 0 ≤ heatCost D L * heatSize S hs :=
    mul_nonneg (heatCost_pos _ hL).le (heatSize_nonneg hd hs)
  have h₃ : hilbertSchmidtSq (doubled D hf hL) ≤ ENNReal.ofReal (heatCost D L * heatSize S hs) := by
    refine h₂.trans_eq ?_
    rw [heatCost,mul_assoc 28,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 28),show ENNReal.ofReal 28 = 28 by norm_num]
  refine ⟨h₃.trans_lt ENNReal.ofReal_lt_top,?_⟩
  rw [hilbertSchmidtNorm_sq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₃).trans_eq (ENNReal.toReal_ofReal hk)

end Dilute
end HighDimensionalNeumannPolya

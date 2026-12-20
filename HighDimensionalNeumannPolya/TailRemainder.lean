module

public import HighDimensionalNeumannPolya.TailResidual

/-! Integrate the mixed-pair error by rows at fixed displacement.
The two orientations have the same bound by translation invariance. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailComm
variable {T δ M : ℝ}
variable {x y : ℝ} {n j : ℕ}
open SharpPlane

def major (δ : ℝ) (v ξ : Point d) := 8*momentumLength v^2 *
  (lane (strip δ) (momentumDirection v) ξ + δ*lane outer (momentumDirection v) ξ)

theorem major_nonneg (hδ : 0 < δ) (v ξ : Point d) : 0 ≤ major δ v ξ := by
  unfold major lane
  have ha := (strip_mask δ).nonneg (shellX d 0 ξ)
  have hb := outer_nonneg (shellX d 0 ξ)
  positivity

def err (δ : ℝ) (n : ℕ) (ξ η : Point d) :=
  residual δ n (shellX d 0 ξ) (shellX d 0 η)

theorem forward (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ δ*width δ n)
    (ξ v : Point d) (hx : 0 < shellX d 0 ξ) (hy : shellX d 0 (ξ+v) ≤ 0) :
    err δ n ξ (ξ+v) ^ 2 ≤ major δ v ξ := by
  have he : shellX d 0 ξ - shellX d 0 (ξ+v) = momentumLength v ^ 2 +
      2 * momentumLength v * ⟪physicalMomentum ξ,momentumDirection v⟫_ℝ := by
    linarith only [TailHeat.shift ξ v]
  refine (mixed_sq hδ hδ' hn (momentumLength_nonneg v) hx hy he).trans_eq ?_
  unfold major lane
  ring

theorem err_le (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ δ*width δ n)
    (ξ v : Point d) :
    err δ n ξ (ξ+v) ^ 2 ≤ major δ v ξ + major δ (-v) (ξ+v) := by
  have ha := major_nonneg hδ v ξ
  have hb := major_nonneg hδ (-v) (ξ+v)
  rcases lt_or_ge 0 (shellX d 0 ξ) with hx|hx <;>
    rcases lt_or_ge 0 (shellX d 0 (ξ+v)) with hy|hy
  · rw [err,residual_inside δ n hx hy,zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg ha hb
  · exact (forward hδ hδ' hn ξ v hx hy).trans (le_add_of_nonneg_right hb)
  · have h := forward hδ hδ' hn (ξ+v) (-v) hy (by simpa using hx)
    rw [add_neg_cancel_right] at h
    rw [err,residual_swap,neg_sq]
    exact h.trans (le_add_of_nonneg_left ha)
  rw [err,residual_outside δ n hx hy,zero_pow (by decide : 2 ≠ 0)]
  exact add_nonneg ha hb

theorem major_mass (hd : 4 ≤ d) (hδ : 0 < δ) (v : Point d) :
    Integrable (major δ v) ∧
    (∫ ξ, major δ v ξ) ≤ 16*(1+scale)*δ*unitWeyl d*momentumLength v^2 := by
  have hd' : 0 < d := by omega
  have ha := (strip_mask δ).lane_mass hd' v
  have hb := outer_mask.lane_mass hd' v
  have hi : Integrable (fun ξ => lane (strip δ) (momentumDirection v) ξ +
      δ * lane outer (momentumDirection v) ξ) := ha.1.add (hb.1.const_mul _)
  refine ⟨hi.const_mul _,?_⟩
  unfold major
  rw [integral_const_mul,integral_add ha.1 (hb.1.const_mul _),integral_const_mul]
  have hj : (∫ ξ, outer (shellX d 0 ξ)) ≤ scale * unitWeyl d := by
    simpa only [size,Real.exp_zero,mul_one] using outer_mass hd (T:=0) le_rfl
  refine (mul_le_mul_of_nonneg_left (add_le_add (ha.2.trans (mul_le_mul_of_nonneg_left
    (strip_mass hd hδ) (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left
    (hb.2.trans (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2))) hδ.le))
    (by positivity : 0 ≤ 8*momentumLength v^2)).trans_eq ?_
  ring

theorem row_mass (hd : 4 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ δ*width δ n)
    (v : Point d) :
    (∫ ξ, err δ n ξ (ξ+v)^2) ≤ 32*(1+scale)*δ*unitWeyl d*‖physicalMomentum v‖^2 := by
  have ha := major_mass hd hδ v
  have hb := major_mass hd hδ (-v)
  have hi := hb.1.comp_add_right v
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ξ => sq_nonneg _)
    (ha.1.add hi) (Eventually.of_forall fun ξ => err_le hδ hδ' hn ξ v)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ha.1 hi,integral_add_right_eq_self,norm_physicalMomentum_eq_length]
  refine (add_le_add ha.2 hb.2).trans_eq ?_
  rw [show momentumLength (-v) = momentumLength v by simp [momentumLength]]
  ring

end TailComm
end HighDimensionalNeumannPolya

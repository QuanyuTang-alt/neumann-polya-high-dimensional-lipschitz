module

public import HighDimensionalNeumannPolya.SurfaceFactors
public import HighDimensionalNeumannPolya.TailLevelSmall

/-! The high-density region is negligible. On its complement the
filtered spatial factor gains an arbitrarily small constant. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
namespace NormalizedDomain
variable (X : NormalizedDomain) {q : ℝ} (hq : 0 < q)
open SurfaceBand SharpPlane
variable {β a η : ℝ}

theorem level_cap_le (hd : 4 ≤ X.d) (hβ : 0 < β) (x : Point X.d) :
    ‖(cap X.Ω.domain X.Ω.volume_lt_top).symbol x‖^2 * X.gamma hq x ≤
    ‖(cap X.Ω.domain X.Ω.volume_lt_top).symbol x‖^2 * β +
      (X.level (X.density hq hd) β : Set (Point X.d)).indicator (fun _ => scale) x := by
  let S := X.level (X.density hq hd) β
  by_cases hx : x ∈ (S : Set (Point X.d))
  · rw [indicator_of_mem hx]
    refine (mul_le_of_le_one_left (X.gamma_nonneg hq x)
      (pow_le_one₀ (norm_nonneg _) ((cap X.Ω.domain X.Ω.volume_lt_top).norm_le x))).trans ?_
    exact (X.gamma_le hq hd x).trans (le_add_of_nonneg_left (by positivity))
  rw [indicator_of_notMem hx,add_zero]
  by_cases h : x ∈ (X.Ω.domain : Set (Point X.d))
  · exact mul_le_mul_of_nonneg_left (le_of_not_gt fun hg => hx ⟨h,hg⟩) (sq_nonneg _)
  simp [cap,h]

theorem front_V :
    X.front hq * V X.Ω.domain X.Ω.volume_lt_top =
    X.F hq * sharpK X.d * V X.Ω.domain X.Ω.volume_lt_top := by
  rw [front,mul_assoc,mul_assoc,restrict_V,mul_assoc]

theorem level_cap (hd : 4 ≤ X.d) (hβ : 0 < β)
    (hv : X.levelVol (X.density hq hd) β ≤ a*X.surface) :
    hilbertSchmidtNorm (X.front hq * V X.Ω.domain X.Ω.volume_lt_top)^2 ≤
      (512*β + scale*a)*X.B := by
  let S := X.level (X.density hq hd) β
  let c := cap X.Ω.domain X.Ω.volume_lt_top
  have hi := X.weighted_gamma hq c hd (cap_mem _ _)
  have hj := (cap_int X.Ω.domain X.Ω.volume_lt_top).1.mul_const β
  have hk : Integrable ((S : Set (Point X.d)).indicator (fun _ => scale)) :=
    (integrable_indicator_iff S.isOpen.measurableSet).mpr
      (integrableOn_const (X.level_fin _ _).ne)
  have he := integral_mono hi (hj.add hk) (X.level_cap_le hq hd hβ)
  simp only [Pi.add_apply] at he
  rw [integral_add hj hk,integral_mul_const,integral_indicator_const _
    S.isOpen.measurableSet,smul_eq_mul] at he
  rw [X.front_V hq,V,(X.gamma_hs hq _ (cap_mem _ _) (cap_real _ _) hd).2,X.B_surface]
  have hp := he.trans (add_le_add (mul_le_mul_of_nonneg_right
    (cap_int X.Ω.domain X.Ω.volume_lt_top).2 hβ.le) (mul_le_mul_of_nonneg_right hv scale_pos.le))
  refine (mul_le_mul_of_nonneg_left hp (unitWeyl_pos X.dim_pos).le).trans_eq ?_
  rw [surface]
  ring

theorem small_cap (hη : 0 < η) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ n : ℕ, ∀ Y : NormalizedDomain, n ≤ Y.d → Y.excess ≤ 1 →
      ∀ q : ℝ, ∀ hq : 0 < q, q ≤ q₀ →
      hilbertSchmidtNorm (Y.front hq * V Y.Ω.domain Y.Ω.volume_lt_top)^2 ≤ η * Y.B := by
  have hp := scale_pos
  have hβ : 0 < η/1024 := by positivity
  have ha : 0 < η/(2*scale) := by positivity
  obtain ⟨q₀,hq₀,n,hn⟩ := density_small hβ ha
  refine ⟨q₀,hq₀,max 4 n,?_⟩
  intro Y hd he q hq hq'
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  refine (Y.level_cap hq hd₁ hβ (hn Y hd₂ he hd₁ q hq hq').le).trans_eq ?_
  congr 1
  field_simp
  ring

end NormalizedDomain
end HighDimensionalNeumannPolya

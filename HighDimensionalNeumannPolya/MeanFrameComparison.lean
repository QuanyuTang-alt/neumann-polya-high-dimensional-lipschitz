module

public import HighDimensionalNeumannPolya.AngularTotals
public import HighDimensionalNeumannPolya.FrameFubini

/-! Uniform sharp-to-smooth comparison at a fixed translation scale.
Choose the threshold interval only after the modulus of the regular
rows is fixed. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
variable {a δ T : ℝ}
open scoped ContDiff
open AngularCountRow
variable {η ρ : ℝ}

namespace NormalizedDomain
variable (X : NormalizedDomain)

theorem unity_mass : X.unity.mass = X.B := X.B_eq.symm

theorem unity_surface : 0 < X.unity.S := by
  have h := X.unity.surface_mass X.Ω.volume_pos
  rw [unity_mass] at h
  exact pos_of_mul_pos_left (X.B_pos.trans_eq h.symm) (unitWeyl_pos X.dim_pos).le

end NormalizedDomain

set_option maxHeartbeats 700000 in
theorem AngularRange.mean_frame (b : AngularRange ε a δ T) (ha : a ≤ δ)
    (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ v : ℝ, 1 < v ∧ v < 2 ∧ v ≤ 1+ρ ∧
      ∃ D : ℕ, ∀ X : NormalizedDomain, D ≤ X.d →
        X.HasMeanComparison ε b.root b.bottom T 1 v η := by
  obtain ⟨K,hK,hk⟩ := b.total_slope
  have hG := b.net (L:=0) le_rfl (show 0 < η/4 by positivity)
  let r := min (min (1/2) ρ) ((η/2) / K)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ := (min_le_left _ _ : r ≤ min (1/2) ρ)
  have hr₂ : r*K ≤ η/2 := (le_div_iff₀ hK).mp (min_le_right _ _)
  have hv : 1+r < 2 := by linarith only [hr₁.trans (min_le_left _ _)]
  refine ⟨1+r,lt_add_of_pos_right _ hr,hv,by linarith only [hr₁.trans (min_le_right _ _)],?_⟩
  obtain ⟨D,hD⟩ := eventually_atTop.1 (hk.and hG)
  refine ⟨max D 16,fun X hd => ?_⟩
  obtain ⟨hK',hg⟩ := hD X.d ((le_max_left _ _).trans hd)
  obtain ⟨G,hi,hi',hn⟩ := hg X.unity rfl X.Ω.volume_pos X.unity_surface
  rw [X.unity_mass] at hi'
  refine ⟨fun U => 2*G U + η/2*X.B,(hi.const_mul _).add (integrable_const _),?_,?_⟩
  · rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    linarith only [hi']
  intro U t ht htT s hs
  have hp : 8 ≤ X.p := by
    have hd' : 16 ≤ (X.d:ℝ) := by exact_mod_cast (le_max_right _ _).trans hd
    unfold NormalizedDomain.p
    linarith
  have hpε : 256 * (ε:ℝ)^2 ≤ X.p := by
    nlinarith only [hp,pow_le_pow_left₀ ε.coe_nonneg b.small 2]
  have h₁ := X.relative_one_le ε b.root (b.bottom.trans_le ht) U b.positive hp hpε (ha.trans ht)
  have hl : (1:ℝ)/2 ≤ 1 := by norm_num
  have hs' := hl.trans hs.1
  have hh := hK' (X.unity.rotate U) (X.unity.rotate_pos X.Ω.volume_pos U)
    rfl rfl t ht htT s 1 hs' hl
  dsimp only at hh
  rw [GridSource.rotate_mass,X.unity_mass] at hh
  have hb : |s-1| * K * X.B ≤ η/2 * X.B :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (show |s-1| ≤ r by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith only [hs.2])
      hK.le).trans hr₂) X.B_pos.le
  have hc := (abs_le.mp hh).2
  linarith only [h₁,hc,hb,hn U t ht htT s hs' (hs.2.trans_lt hv),
    hn U t ht htT 1 hl (by norm_num)]

end HighDimensionalNeumannPolya

module

public import HighDimensionalNeumannPolya.TailLevelBounds

/-! The filtered density cannot occupy a positive fraction of the
heat-deficit volume at any fixed positive level. -/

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
namespace NormalizedDomain
open TailHeat
variable {β δ a : ℝ}

theorem uniform_superlevel (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ X : NormalizedDomain, ∀ hd : 4 ≤ X.d,
      ∀ q : ℝ, ∀ hq : 0 < q, q ≤ q₀ →
      X.levelVol (X.density hq hd) β ≤ 5*X.surface ∧
        X.levelHeat (X.density hq hd) β < δ*X.surface := by
  obtain ⟨t,b,q₀,ht,ht₁,htδ,hb,hb₁,hb₂,hq₀,hl⟩ := parameters hβ hδ
  refine ⟨q₀,hq₀,?_⟩
  intro X hd q hq hq'
  let γ := X.density hq hd
  let S := X.level γ β
  have hs : S ≤ X.Ω.domain := γ.above_le _
  have hm := X.superlevel_mass hq hd hb (show (b:ℝ) ≤ 1 by
    have h : (b:ℝ) ≤ ((1/8 : ℝ≥0):ℝ) := hb₁
    push_cast at h
    linarith) β
  have hv := parcel_vol X.Ω.volume_lt_top hs (hb₁.trans (by rw [← NNReal.coe_le_coe]; norm_num : (1:ℝ≥0)/8 ≤ 1/4))
  have hh := parcel_heat X.Ω.volume_lt_top (X.level_fin γ β) hs hb₁ ht
  have ha := absorb hβ ht ht₁ X.surface_pos ENNReal.toReal_nonneg (hl q hq') hb₂ hm hv hh
  exact ⟨ha.1,ha.2.trans_le (mul_le_mul_of_nonneg_right htδ X.surface_pos.le)⟩

theorem density_small (hβ : 0 < β) (ha : 0 < a) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ n : ℕ, ∀ X : NormalizedDomain, n ≤ X.d → X.excess ≤ 1 →
      ∀ hd : 4 ≤ X.d, ∀ q : ℝ, ∀ hq : 0 < q, q ≤ q₀ →
        X.levelVol (X.density hq hd) β < a * X.surface := by
  let τ := β/3
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨δ,hδ,n,hn⟩ := uniform_level_heat gammaBound hτ ha 5
  obtain ⟨q₀,hq₀,hs⟩ := uniform_superlevel (half_pos hτ) hδ
  refine ⟨q₀,hq₀,n,?_⟩
  intro X hx hx' hd q hq hq'
  have he := hs X hd q hq hq'
  rw [show β = 3*τ by unfold τ;ring]
  exact lt_of_not_ge fun h => he.2.not_ge (hn X hx hx' _ he.1 h)

end NormalizedDomain
end HighDimensionalNeumannPolya

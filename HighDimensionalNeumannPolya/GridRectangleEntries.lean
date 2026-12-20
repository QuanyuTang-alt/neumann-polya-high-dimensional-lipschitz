module

public import HighDimensionalNeumannPolya.GridRowSums

/-! Expanding selected rectangles in either order. The same identity
will be applied to operator entries and to their squared masses. -/

@[expose] public noncomputable section
open scoped Classical
namespace HighDimensionalNeumannPolya

variable {ι κ : Type*} {Y : ι → NoiseSpace} {Z : κ → NoiseSpace}
    {S : Finset ι} {T : Finset κ} {L : ℝ}

theorem frequencyCell_sum_weight {A : Type*} [AddCommMonoid A]
    (Y : ι → NoiseSpace) (S : Finset ι) (l : ℕ) (f : NoiseIndex → ι → A) :
    ∑ j ∈ frequencyCells Y S l, ∑ i ∈ frequencyCell Y S l j, f j i =
      ∑ i ∈ S, f (gridOwner l (Y i)) i := by
  rw [← frequencyCell_sum Y S l (fun i => f (gridOwner l (Y i)) i)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

namespace GridLevel

variable (e : GridLevel)

theorem rectangleSum_content {A : Type*} [AddCommMonoid A]
    (a : NoiseIndex) (f : ι → κ → A) :
    e.rectangleSum a Y Z S T (fun s t => ∑ i ∈ s, ∑ j ∈ t, f i j) =
      ∑ i ∈ S, ∑ j ∈ T, if e.picks a (gridOwner e.left (Y i)) (gridOwner e.right (Z j))
        then f i j else 0 := by
  let g := fun u v i j => if e.picks a u v then f i j else 0
  have h (u v : NoiseIndex) (s : Finset ι) (t : Finset κ) :
      (if e.picks a u v then ∑ i ∈ s, ∑ j ∈ t, f i j else 0) =
        ∑ i ∈ s, ∑ j ∈ t, g u v i j := by
    by_cases hp : e.picks a u v <;> simp [g,hp]
  unfold rectangleSum
  simp_rw [h]
  rw [← frequencyCell_sum_weight Y S e.left (fun u i =>
    ∑ j ∈ T, g u (gridOwner e.right (Z j)) i j)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact frequencyCell_sum_weight Z T e.right (fun v j => g u v i j)

theorem selected_entry_mass {y z : NoiseSpace}
    (hL : 4 ≤ L) (hy : ‖y‖ + 7 ≤ L) (hz : ‖z‖ + 7 ≤ L)
    (i : Fin 24) {g : ℝ} (hg : 0 < g) (hgap : g ≤ |(y-z) i|) :
    (∑ a ∈ activeParameterGrid e.level,
      if e.picks a (gridOwner e.left y) (gridOwner e.right z) then gridMass e.level a else 0) ≤
      gridTubeCost 24 gridStep (L * (2*L) / g) (8 * L^2 / g) *
        (2*gridStep)^24 * e.scale^23 := by
  rw [← Finset.sum_filter]
  have h := grid_incidence_volume gridStep_pos gridStep_small hL
    (n := e.1) (m := e.2.1) (k := e.2.2) i hg hgap
    ((activeParameterGrid e.level).filter fun a =>
      e.picks a (gridOwner e.left y) (gridOwner e.right z)) (by
      intro a ha
      obtain ⟨ha,hp⟩ := Finset.mem_filter.mp ha
      have hb := activeGrid_bound ha
      have hs := (e.picks_actual y z (gridCenter e.level a)).mp
        (by rwa [gridOwner_center])
      have h₁ : ‖y + gridCenter e.level a‖ ≤ L := (norm_add_le _ _).trans (by linarith only [hb,hy])
      have h₂ : ‖z + gridCenter e.level a‖ ≤ L := (norm_add_le _ _).trans (by linarith only [hb,hz])
      exact ⟨hs,h₁,h₂⟩)
  rw [Fintype.card_fin] at h
  exact h

end GridLevel
end HighDimensionalNeumannPolya

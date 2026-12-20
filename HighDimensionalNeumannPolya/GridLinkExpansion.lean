module

public import HighDimensionalNeumannPolya.GridLinkCharge
public import HighDimensionalNeumannPolya.GridFiniteExpansion
public import HighDimensionalNeumannPolya.GridCoverageAE

/-! Recovering the whole compressed product from the stopping
rectangles, including the zero-interaction entries. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped Classical InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ι ι' K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

namespace FreePacket
variable (D : FreePacket d ι K) (E : FreePacket d ι' J) (s : ParameterSlice d 24)
  (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι')

theorem link_expansion_levels (x : NoiseSpace)
    (h : ∀ i j, ⟪D.F i,U (E.F j)⟫_ℂ ≠ 0 → ∃! e : GridLevel,
      GridSelection gridStep e.1 e.2.1 e.2.2 (D.projected s i) (E.projected s j) x) :
    ∃ u : Finset GridLevel, D.link E s U S T x =
      ∑ e ∈ u, e.rectangleSum (gridOwner e.level x) (D.projected s) (E.projected s) S T
        (fun I J' => D.link E s U I J' x) := by
  simp_rw [link_expansion]
  apply finite_grid_expansion
  intro i j hij
  exact h i j (fun he => hij (by rw [he,mul_zero,zero_smul]))

variable [Countable ι] [Countable ι'] [CompleteSpace K]
    [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

theorem capNorm_le_levelCharges (k : Fin 24) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ i j, ⟪D.F i,U (E.F j)⟫_ℂ ≠ 0 →
      g ≤ |(D.projected s i - E.projected s j) k|) :
    ∀ᵐ x ∂s.law, ∃ u : Finset GridLevel, capNorm (D.link E s U S T x) ≤
      ∑ e ∈ u, D.levelCharge E s U S T e x := by
  have ha := grid_interaction_ae (by simp : 2 ≤ Fintype.card (Fin 24)) gridStep_pos gridStep_small
    k (D.projected s) (E.projected s) (fun i j => ⟪D.F i,U (E.F j)⟫_ℂ)
    (fun i j h => abs_pos.mp (hg.trans_le (hgap i j h))) (fun _ => s.δ)
  filter_upwards [ha, frozenProduct_ae (fun _ : Fin 24 => s.hδ)] with x hx hbox
  obtain ⟨u,hu⟩ := D.link_expansion_levels E s U S T x hx
  refine ⟨u, ?_⟩
  rw [hu]
  refine (capNorm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [levelCharge_eq _ _ _ _ _ _ _ (fun i => (hbox i).trans (by linarith only [s.hδ']))]
  exact e.cap_rectangleSum _ _

end FreePacket
end HighDimensionalNeumannPolya

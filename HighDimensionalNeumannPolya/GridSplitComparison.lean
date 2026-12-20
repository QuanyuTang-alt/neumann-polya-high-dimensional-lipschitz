module

public import HighDimensionalNeumannPolya.PrimaryGridComparison
public import HighDimensionalNeumannPolya.GridSymmetricSplit
public import HighDimensionalNeumannPolya.RowTableTrace

/-! A comparison expressed solely through per-entry estimates, with no
measurability condition on the auxiliary decompositions. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
namespace PrimaryGrid

variable {d : ℕ} {ι ρ H : Type} [Fintype ι] [Fintype ρ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {G : PrimaryGrid d ι H}
  {W : ρ → H →L[ℂ] H} {A : Copies ρ H →L[ℂ] Copies ρ H}
  {q : ρ → RowDirection d} {U : H →L[ℂ] H} {r g u T Q s m R : ℝ} {w : ρ → ρ → ℝ}

theorem coupling_of_entries (ha : IsSelfAdjoint A)
    (hb : ∀ i j, GridSeparated G.b G.y g (rowEntry A i j) R m)
    (hs : R ≤ s) (hc : (Fintype.card ρ:ℝ) * (Fintype.card ρ * (d*R)) ≤ s) :
    GridCoupling G.b G.y A g s (d*m^2) := by
  refine ⟨ha,?_,?_⟩
  · refine (rowEntry_trace A).trans (le_trans ?_ hc)
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hb i j).trace))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h
  · intro i j
    obtain ⟨Y,he,hg,ht,hm⟩ := (hb i j).pieces
    exact ⟨Y,he,hg,fun k => (ht k).trans hs,hm⟩

def blockCharge (G : PrimaryGrid d ι H) (q : ρ → RowDirection d) (w : ρ → ρ → ℝ) :=
  ∑ i, G.countCost (q i) * ∑ j, (w j i + w i j)

set_option maxHeartbeats 1000000 in
theorem compare_splits (hw : ∀ i, G.Admissible (q i) (W i))
    (ha : IsSelfAdjoint A) (hz : ∀ i, rowEntry A i i = 0) (hs : G.SmallSupport q A)
    (hb : ∀ i j, i ≠ j → GridSplit G.b G.y g (rowEntry A i j) (w i j) R m)
    (hw' : ∀ i j, 0 ≤ w i j) (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hb₁ : R ≤ s) (hb₂ : (Fintype.card ρ:ℝ) * (Fintype.card ρ * (d*R)) ≤ s)
    (hu : ‖U‖ ≤ 1) (a : ρ → ι → ℝ) (hv : ∀ i, G.cost (q i) ≤ u)
    (hc : ∀ i, G.refCost U (W i) (a i) + 3 * (∑ j, (w j i + w i j)) ≤ s)
    (hr : 0 < r) (hg : 0 < g) (hu' : 0 ≤ u) (ht : 0 < T) (hq : 1 ≤ Q) (f : Bool) :
    |G.coupled f W A - ∑ i, G.mean false (W i)| ≤
      G.error ρ r g u T Q s (d*m^2) + G.blockCharge q w := by
  have h (i j : ρ) : GridSplit G.b G.y g (rowEntry A i j) (w i j+w j i) R m := by
    by_cases he : i=j
    · subst j
      rw [hz]
      exact (GridSplit.small (by rw [traceNorm_zero]; exact add_nonneg (hw' i i) (hw' i i))).mono
        le_rfl hR hm
    · exact (hb i j he).mono (le_add_of_nonneg_right (hw' _ _)) le_rfl le_rfl
  obtain ⟨S,h₁,h₂,h₃,h₄⟩ := symmetric_split ha hz hs h (fun _ _ => add_comm _ _)
    (fun i => add_nonneg (hw' i i) (hw' i i)) hR hm
  have has : IsSelfAdjoint (A-S) := by
    change (A-S).adjoint = A-S
    rw [map_sub,ha.adjoint_eq,h₁.adjoint_eq]
  have hd := coupling_of_entries (G:=G) has h₄ hb₁ hb₂
  have hl (i : ρ) := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h₃ j i)
  have h₅ := compare_full hw hd h₁ h₂ hu a hv
    (fun i => le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hl i)
      (by norm_num : (0:ℝ) ≤ 3))) (hc i)) hr hg hu' ht hq f
  rw [sub_add_cancel] at h₅
  exact h₅.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (hl i) (G.countCost_nonneg _))))

end PrimaryGrid
end HighDimensionalNeumannPolya

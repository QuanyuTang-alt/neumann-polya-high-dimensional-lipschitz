module

public import HighDimensionalNeumannPolya.RowReferences

/-! Transfer a uniform bound on free links through both sides of the
resolvent expansion. All constants are independent of the grid size. -/

@[expose] public noncomputable section
open Set MeasureTheory Filter
namespace HighDimensionalNeumannPolya

variable {P H K : Type} [MeasurableSpace P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K] {μ : Measure P} [IsFiniteMeasure μ]
  {A B : P → H →L[ℂ] H} {R S : Bool → P → H →L[ℂ] H}
  {u z w T s v : ℝ}

def referenceCost (u T s v : ℝ) :=
  4 * (2*u*T⁻¹*(s+s) + 2*u*T⁻¹*(s+s) + (1+T)^2 * v)

def FreeLinkBound (μ : Measure P) (R S : Bool → P → H →L[ℂ] H)
    (Y : H →L[ℂ] H) (s v : ℝ) : Prop :=
  ∀ (K J : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] (i j : Bool)
    (C : K →L[ℂ] H) (D : J →L[ℂ] H),
    hilbertSchmidtNorm C^2 ≤ 5*s → hilbertSchmidtNorm D^2 ≤ 5*s →
    AverageCap μ (fun p => inverseLink (R i p) (S j p) C Y D) v

set_option maxHeartbeats 1250000 in
theorem RowReferences.average [FiniteDimensional ℂ H] (h : RowReferences μ A R u z) (k : RowReferences μ B S u w)
    {C D : K →L[ℂ] H} {Y : H →L[ℂ] H} (hu : 0 ≤ u) (ht : 0 < T)
    (hc : hilbertSchmidtNorm C^2 ≤ s) (hd : hilbertSchmidtNorm D^2 ≤ s)
    (hz : z ≤ s) (hw : w ≤ s) (hy : FreeLinkBound μ R S Y s v) :
    AverageCap μ (fun p => inverseLink (A p) (B p) C Y D) (referenceCost u T s v) := by
  obtain ⟨ι,hi,L,hl,hm,hf,hb,hx,hy₁⟩ := h.channels
  obtain ⟨ι',hi',N,hn,hm',hf',hb',hx',hy₂⟩ := k.channels
  have hh := hl.average hn C Y D ht zero_le_one (z:=fun _ _ => v) (by
    intro i j
    have he : (L i).middle (N j) Y = Y := by
      rw [DiagonalChannel.middle,hf,hf',ContinuousLinearMap.adjoint_one]
      change 1 * (Y * 1) = Y
      rw [mul_one,one_mul]
    simp only [hm,hm',he]
    apply hy _ _ i j
    · apply ((L i).column_cost C 2 (hb i)).trans
      linarith only [hc,hy₁ i,hz]
    · apply ((N j).column_cost D 2 (hb' j)).trans
      linarith only [hd,hy₂ j,hw])
  have he : (1 : H →L[ℂ] H).comp (Y.comp (1 : H →L[ℂ] H).adjoint) = Y := by
    rw [ContinuousLinearMap.adjoint_one]
    change 1 * (Y * 1) = Y
    rw [mul_one,one_mul]
  rw [he] at hh
  apply hh.mono
  have hl' (i : Bool) : (L i).outerCost C u T ≤ 2*u*T⁻¹*(s+s) :=
    mul_le_mul_of_nonneg_left (add_le_add hc ((hx i).trans hz)) (by positivity)
  have hn' (i : Bool) : (N i).outerCost D u T ≤ 2*u*T⁻¹*(s+s) :=
    mul_le_mul_of_nonneg_left (add_le_add hd ((hx' i).trans hw)) (by positivity)
  simp only [mul_one,Fintype.sum_bool,referenceCost]
  linarith only [hl' true,hl' false,hn' true,hn' false]

end HighDimensionalNeumannPolya

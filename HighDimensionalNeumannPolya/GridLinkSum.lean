module

public import HighDimensionalNeumannPolya.GridLinkComparison
public import HighDimensionalNeumannPolya.HilbertRowComparison

/-! Add the gap estimates over coordinates in the original basis.
No comparison step loses a factor depending on the number of momenta. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

variable {d : ℕ} {ι H K : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
  {ε : ℝ≥0} {t eig L g v w u s T r : ℝ}
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {m a a' : ι → ℝ}
  {A B : PrimarySpace d → H →L[ℂ] H}

def interactionMass {ρ : Type} [Fintype ρ] (Y : ρ → H →L[ℂ] H) :=
  ∑ i, hilbertSchmidtNorm (Y i)^2

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
theorem sum_inverseLink {ρ : Type} [Fintype ρ] (X Z : H →L[ℂ] H)
    (C R : K →L[ℂ] H) (Y : ρ → H →L[ℂ] H) :
    (∑ i, inverseLink X Z C (Y i) R) = inverseLink X Z C (∑ i, Y i) R := by
  ext x
  simp only [sum_apply,inverseLink,ContinuousLinearMap.comp_apply,map_sum]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridLinkCost_sum {ρ : Type} [Fintype ρ] (Y : ρ → H →L[ℂ] H) :
    (∑ i, gridLinkCost d ε t r L g u T s (hilbertSchmidtNorm (Y i)^2)) =
      gridLinkCost d ε t r L g u T (Fintype.card ρ * s) (interactionMass Y) := by
  unfold gridLinkCost referenceCost primaryPairCost interactionMass
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]

theorem gridRow_link_sum (hd : 24 ≤ d) (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1) (ht : 0 < t)
    (hg : 1/2 ≤ eig) (hr : 0 < r) (hl : 4 ≤ L) (hy : ∀ i, ‖y i‖+8 ≤ L)
    (Y : Fin d → H →L[ℂ] H) (hg' : 0 < g) (hgap : ∀ k, GridGap b y k g (Y k))
    (hs : ∀ k, traceNorm (Y k) ≤ s)
    (ha : RowReferences (parametersLaw d ε) A (gridFree b y m a ε t eig) u v)
    (hb : RowReferences (parametersLaw d ε) B (gridFree b y m a' ε t eig) u w)
    (hu : 0 ≤ u) (hT : 0 < T) (hv : v ≤ s) (hw : w ≤ s)
    {C R : K →L[ℂ] H} (hc : hilbertSchmidtNorm C^2 ≤ s) (hr' : hilbertSchmidtNorm R^2 ≤ s) :
    AverageCap (parametersLaw d ε) (fun p => inverseLink (A p) (B p) C (∑ k, Y k) R)
      (gridLinkCost d ε t r L g u T (d*s) (interactionMass Y)) := by
  have hh := AverageCap.sum Finset.univ
    (fun k p => inverseLink (A p) (B p) C (Y k) R)
    (u:=fun k => gridLinkCost d ε t r L g u T s (hilbertSchmidtNorm (Y k)^2))
    (fun k _ => gridRow_link hd he he' ht hg hr hl hy hg' (hgap k) (hs k) ha hb
      hu hT hv hw hc hr')
  simpa only [sum_inverseLink,gridLinkCost_sum,Fintype.card_fin] using hh

variable {ρ : Type} [Fintype ρ]

theorem interactionRow_bound {D : Copies ρ H →L[ℂ] Copies ρ H} (h : traceNorm D ≤ s) (i : ρ) :
    hilbertSchmidtNorm (interactionRow D i)^2 ≤ s := by
  rw [← interactionRow_hs] at h
  exact (Finset.single_le_sum (f:=fun j => hilbertSchmidtNorm (interactionRow D j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h

end HighDimensionalNeumannPolya

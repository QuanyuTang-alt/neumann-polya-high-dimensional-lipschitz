module

public import HighDimensionalNeumannPolya.FreeDiagonalAverage
public import HighDimensionalNeumannPolya.LinkMeasurability

/-! The separated part of an arbitrary rectangular interaction. No
bound on the number of momenta or their mutual spacing is used. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ι ι' H G K J : Type} [Fintype ι] [Fintype ι']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] [FiniteDimensional ℂ G]
  {ε : ℝ≥0} {t eig : ℝ}

set_option maxHeartbeats 1000000 in
theorem FreeDiagonal.gap_link_average (D : FreeDiagonal d ι H) (E : FreeDiagonal d ι' G)
    (C : K →L[ℂ] H) (R : J →L[ℂ] G) (Y : G →L[ℂ] H)
    (hd : 24 ≤ d) (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) ≤ 1) (ht : 0 < t) (heig : 1/2 ≤ eig)
    {b L : ℝ} (hb : 0 < b) (hL : 4 ≤ L)
    (hy : ∀ i, ‖D.y i‖ + 8 ≤ L) (hz : ∀ j, ‖E.y j‖ + 8 ≤ L)
    (k : Fin d) {g : ℝ} (hg : 0 < g) (hgap : D.Gap E k g Y) :
    (∫ r, capNorm (inverseLink (D.matrix ε t eig r) (E.matrix ε t eig r) C Y R)
        ∂primaryLaw d ε) ≤
      primaryPairCost d ε t b L g
        (hilbertSchmidtNorm C ^ 2 + traceNorm Y + (hilbertSchmidtNorm R ^ 2 + traceNorm Y))
        (hilbertSchmidtNorm Y ^ 2) := by
  let := primaryLaw_probability d hε
  apply (integral_appended_cap_bound (primaryLaw d ε) (D.continuous_matrix ε t eig).measurable
    (E.continuous_matrix ε t eig).measurable C R Y).trans
  have h := D.diagonal_pair_average E (finiteAppendColumns C (polarSquareFirstColumn Y))
    (finiteAppendColumns R (polarSquareSecondColumn Y)) hd hε hε' ht heig
    (matchColumns_norm (K:=K) (J:=J) (V:=G)) hb hL hy hz k hg (by
      rw [appended_polar]
      exact hgap)
  rw [appended_polar, append_hs, append_hs, polarSquareFirstColumn_hilbertSchmidtNorm_sq,
    polarSquareSecondColumn_hilbertSchmidtNorm_sq] at h
  exact h

end HighDimensionalNeumannPolya

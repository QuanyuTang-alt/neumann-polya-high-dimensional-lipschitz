module

public import HighDimensionalNeumannPolya.PrimarySpace
public import HighDimensionalNeumannPolya.GapLinkAverage
public import HighDimensionalNeumannPolya.AverageCap

/-! The two free blocks can have arbitrary penalty-dependent offsets.
All parameters, including the scalar penalty, are shared. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped NNReal
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ι ι' H G K J : Type} [Fintype ι] [Fintype ι']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] [FiniteDimensional ℂ G]
  {ε : ℝ≥0} {t eig : ℝ}

theorem parametersLaw_integral_le (hε : 0 < (ε:ℝ)) {f : PrimarySpace d → ℝ}
    (hi : Integrable f (parametersLaw d ε)) {v : ℝ}
    (h : ∀ᵐ l ∂penaltyLaw, (∫ r, f (l,r) ∂primaryLaw d ε) ≤ v) :
    (∫ p, f p ∂parametersLaw d ε) ≤ v := by
  let := primaryLaw_probability d hε
  unfold parametersLaw at hi ⊢
  rw [integral_prod _ hi]
  exact (integral_mono_ae hi.integral_prod_left (integrable_const _) h).trans_eq (by simp)

theorem joint_free_average (D : ℝ → FreeDiagonal d ι H) (E : ℝ → FreeDiagonal d ι' G)
    {A : PrimarySpace d → H →L[ℂ] H} {B : PrimarySpace d → G →L[ℂ] G}
    (ha : Measurable A) (hb : Measurable B)
    (ha' : ∀ p, A p = (D p.1).matrix ε t eig p.2)
    (hb' : ∀ p, B p = (E p.1).matrix ε t eig p.2)
    (C : K →L[ℂ] H) (R : J →L[ℂ] G) (Y : G →L[ℂ] H)
    (hd : 24 ≤ d) (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) ≤ 1) (ht : 0 < t) (heig : 1/2 ≤ eig)
    {b L : ℝ} (hbp : 0 < b) (hL : 4 ≤ L)
    (hy : ∀ l i, ‖(D l).y i‖ + 8 ≤ L) (hz : ∀ l j, ‖(E l).y j‖ + 8 ≤ L)
    (k : Fin d) {g : ℝ} (hg : 0 < g) (hgap : ∀ l, (D l).Gap (E l) k g Y) :
    AverageCap (parametersLaw d ε) (fun p => inverseLink (A p) (B p) C Y R)
      (primaryPairCost d ε t b L g
        (hilbertSchmidtNorm C ^ 2 + traceNorm Y + (hilbertSchmidtNorm R ^ 2 + traceNorm Y))
        (hilbertSchmidtNorm Y ^ 2)) := by
  let := parametersLaw_probability d hε
  have hm := measurable_inverseLink ha hb C Y R
  apply AverageCap.of_integral hm
  apply parametersLaw_integral_le hε (integrable_cap hm)
  filter_upwards with l
  simp only [ha',hb']
  exact (D l).gap_link_average (E l) C R Y hd hε hε' ht heig hbp hL (hy l) (hz l) k hg (hgap l)

end HighDimensionalNeumannPolya

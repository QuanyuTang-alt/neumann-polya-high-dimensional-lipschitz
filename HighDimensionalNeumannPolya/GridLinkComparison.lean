module

public import HighDimensionalNeumannPolya.RowReferenceAverage
public import HighDimensionalNeumannPolya.GridRowReferences
public import HighDimensionalNeumannPolya.PrimaryCostOrder

/-! Resolvent-link estimates for arbitrary coupled rows with a
coordinate displacement gap. -/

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
  {A B : PrimarySpace d → H →L[ℂ] H} {Y : H →L[ℂ] H}

theorem gridFree_link (hd : 24 ≤ d) (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1) (ht : 0 < t)
    (hg : 1/2 ≤ eig) (hr : 0 < r) (hl : 4 ≤ L) (hy : ∀ i, ‖y i‖+8 ≤ L)
    {k : Fin d} (hg' : 0 < g) (hgap : GridGap b y k g Y) (hs : traceNorm Y ≤ s)
    (m a a' : ι → ℝ) :
    FreeLinkBound (parametersLaw d ε) (gridFree b y m a ε t eig) (gridFree b y m a' ε t eig) Y s
      (primaryPairCost d ε t r L g (12*s) (hilbertSchmidtNorm Y^2)) := by
  intro K J _ _ _ _ _ _ _ _ i j C R hc hr'
  have h := joint_free_average (gridOffset b y m a eig i) (gridOffset b y m a' eig j)
    (gridFree_measurable b y m a ε t eig i) (gridFree_measurable b y m a' ε t eig j)
    (gridFree_diag b y m a ε t eig i) (gridFree_diag b y m a' ε t eig j)
    C R Y hd he he' ht hg hr hl (fun _ => hy) (fun _ => hy) k hg' (fun _ => hgap)
  exact h.mono (primaryPairCost_mono he ht hr hl hg' (by linarith only [hc,hr',hs]) le_rfl)

def gridLinkCost (d : ℕ) (ε : ℝ≥0) (t r L g u T s N : ℝ) :=
  referenceCost u T s (primaryPairCost d ε t r L g (12*s) N)

theorem gridRow_link (hd : 24 ≤ d) (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1) (ht : 0 < t)
    (hg : 1/2 ≤ eig) (hr : 0 < r) (hl : 4 ≤ L) (hy : ∀ i, ‖y i‖+8 ≤ L)
    {k : Fin d} (hg' : 0 < g) (hgap : GridGap b y k g Y) (hs : traceNorm Y ≤ s)
    (ha : RowReferences (parametersLaw d ε) A (gridFree b y m a ε t eig) u v)
    (hb : RowReferences (parametersLaw d ε) B (gridFree b y m a' ε t eig) u w)
    (hu : 0 ≤ u) (hT : 0 < T) (hv : v ≤ s) (hw : w ≤ s)
    {C R : K →L[ℂ] H} (hc : hilbertSchmidtNorm C^2 ≤ s) (hr' : hilbertSchmidtNorm R^2 ≤ s) :
    AverageCap (parametersLaw d ε) (fun p => inverseLink (A p) (B p) C Y R)
      (gridLinkCost d ε t r L g u T s (hilbertSchmidtNorm Y^2)) := by
  let := parametersLaw_probability d he
  exact ha.average hb hu hT hc hr' hv hw (gridFree_link hd he he' ht hg hr hl hy hg' hgap hs m a a')

end HighDimensionalNeumannPolya

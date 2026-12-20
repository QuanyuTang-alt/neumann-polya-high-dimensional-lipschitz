module

public import HighDimensionalNeumannPolya.GridLinkSum

/-! The Schur comparison for the residual interaction on the actual
joint law. Its error is linear in the trace and squared HS charges. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

variable {d : ℕ} {ι ρ H : Type} [Fintype ι] [Fintype ρ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {ε : ℝ≥0} {t eig L g u s T r N Q : ℝ}
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {m : ι → ℝ} {a : ρ → ι → ℝ}
  {A : ρ → PrimarySpace d → H →L[ℂ] H} {D : Copies ρ H →L[ℂ] Copies ρ H}

structure GridCoupling (b : OrthonormalBasis ι ℂ H) (y : ι → Point d)
    (D : Copies ρ H →L[ℂ] Copies ρ H) (g s N : ℝ) : Prop where
  self : IsSelfAdjoint D
  trace : traceNorm D ≤ s
  pieces : ∀ i j, ∃ Y : Fin d → H →L[ℂ] H, rowEntry D i j = ∑ k, Y k ∧
    (∀ k, GridGap b y k g (Y k)) ∧ (∀ k, traceNorm (Y k) ≤ s) ∧ interactionMass Y ≤ N

def gridComparisonCost (d n : ℕ) (ε : ℝ≥0) (t r L g u T Q s N : ℝ) :=
  2*u*Q⁻¹*s + (((n:ℝ)+1)*Q)^2 * ((n:ℝ)*(n*gridLinkCost d ε t r L g u T (d*s) N))

theorem gridLinkCost_mono {M : ℝ} (he : 0 < (ε:ℝ)) (ht : 0 < t)
    (hr : 0 < r) (hl : 4 ≤ L) (hg : 0 < g) (h : M ≤ N) :
    gridLinkCost d ε t r L g u T s M ≤ gridLinkCost d ε t r L g u T s N := by
  unfold gridLinkCost referenceCost
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (primaryPairCost_mono he ht hr hl hg le_rfl h) (sq_nonneg _)

set_option maxHeartbeats 1250000 in
theorem GridCoupling.comparison (h : GridCoupling b y D g s N)
    (hd : 24 ≤ d) (he : 0 < (ε:ℝ)) (he' : (ε:ℝ) ≤ 1) (ht : 0 < t)
    (hg : 1/2 ≤ eig) (hr : 0 < r) (hl : 4 ≤ L) (hy : ∀ i, ‖y i‖+8 ≤ L)
    (hg' : 0 < g) {v : ρ → ℝ}
    (ha : ∀ i, RowReferences (parametersLaw d ε) (A i) (gridFree b y m (a i) ε t eig) u (v i))
    (hu : 0 ≤ u) (hT : 0 < T) (hv : ∀ i, v i ≤ s) (hQ : 1 ≤ Q) (q : Bool) :
    (∫ p, |(finiteMatrixNegativeCountWithInclusion q (rowFamily A p - D) : ℝ) -
      ∑ i, (finiteMatrixNegativeCount (A i p) : ℝ)| ∂parametersLaw d ε) ≤
      gridComparisonCost d (Fintype.card ρ) ε t r L g u T Q s N := by
  let := parametersLaw_probability d he
  have hh (i : ρ) : WeakCompression (parametersLaw d ε) (A i) u ∧
      ∀ᵐ p ∂parametersLaw d ε, IsUnit (A i p) := by
    obtain ⟨_,_,_,hc,_⟩ := (ha i).channels
    exact ⟨hc.weak,hc.unit⟩
  refine (hilbert_row_comparison q (H:=fun _ : ρ => H) (fun i => (hh i).1)
    (fun i => (hh i).2) h.self hQ
    (v:=fun _ _ => gridLinkCost d ε t r L g u T (d*s) N) ?_).trans ?_
  · intro i j
    obtain ⟨Y,heq,hgap,hs,hn⟩ := h.pieces i j
    rw [heq]
    exact (gridRow_link_sum hd he he' ht hg hr hl hy Y hg' hgap hs (ha i) (ha j)
      hu hT (hv i) (hv j) (interactionRow_bound h.trace i) (interactionRow_bound h.trace j)).mono
      (gridLinkCost_mono he ht hr hl hg' hn)
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,gridComparisonCost]
    have hq : 0 < Q := zero_lt_one.trans_le hQ
    exact add_le_add_left (mul_le_mul_of_nonneg_left h.trace (by positivity)) _

end HighDimensionalNeumannPolya

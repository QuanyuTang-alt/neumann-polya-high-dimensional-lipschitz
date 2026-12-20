module

public import HighDimensionalNeumannPolya.GridGapProduct

/-! Stability of the separated approximation under multiplication by
one sampled position operator. Only the small trace charge has a
dimension factor. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem GridSplit.gap_mono (ha : GridSplit b y g A s r m) {h : ℝ} (hh : h ≤ g) :
    GridSplit b y h A s r m := by
  obtain ⟨S,D,he,ht,hg,hu,hv⟩ := ha
  exact ⟨S,D,he,ht,fun k i j hn => hh.trans (hg k i j hn),hu,hv⟩

theorem GridSplit.mul_right (ha : GridSplit b y (4*g) A s r m) (hg : 0 < g)
    (hb : GridFarBound b y g B m') {V : ℝ} (hv : ‖B‖ ≤ V) :
    GridSplit b y g (A*B) (V*s + d*(3*(m*m'))) (4*(V*r)) (V*m) := by
  obtain ⟨S,D,he,ht,hk,hu,hw⟩ := ha
  let P := fun j => nearMask b (gridAxis y j) g (D j * B)
  let Q := fun j => farMask b (gridAxis y j) g (D j * B)
  have hv' := (norm_nonneg _).trans hv
  have hr (C : H →L[ℂ] H) {z : ℝ} (h : traceNorm C ≤ z) :
      traceNorm (C*B) ≤ V*z :=
    (finiteTrace_right C B).trans (mul_le_mul hv h (traceNorm_nonneg _) hv')
  refine ⟨S*B + ∑ j, P j,Q,?_,?_,fun j => farMask_gap b _ j hg,?_,?_⟩
  · rw [he,add_mul,Finset.sum_mul,add_assoc,← Finset.sum_add_distrib]
    simp only [P,Q,nearMask_farMask]
  · refine (finiteTrace_add _ _).trans (add_le_add (hr _ ht) ?_)
    refine (traceNorm_finiteSum _ _).trans
      ((Finset.sum_le_sum (fun j _ => (hk j).near_product_trace hg hb (hw j))).trans_eq ?_)
    simp
  · intro j
    exact (farMask_trace b _ _).trans (mul_le_mul_of_nonneg_left (hr _ (hu j)) (by norm_num))
  · intro j
    exact (farMask_hs_norm b _ _ _).trans ((hilbertSchmidtNorm_comp_right_le
      (isHilbertSchmidt_of_finiteDimensional_domain _) B).trans
        (mul_le_mul hv (hw j) (hilbertSchmidtNorm_nonneg _) hv'))

theorem GridSplit.mul_trace (ha : GridSplit b y g A s r m)
    {D R : H →L[ℂ] H} (hb : hilbertSchmidtNorm D ≤ s') (hd : hilbertSchmidtNorm R ≤ r') :
    GridSplit b y g (A+D*R) (s+s'*r') r m := by
  have h := (traceNorm_hilbertSchmidt_mul_le
    (isHilbertSchmidt_of_finiteDimensional_domain D)
    (isHilbertSchmidt_of_finiteDimensional_domain R)).trans
      (mul_le_mul hb hd (hilbertSchmidtNorm_nonneg _) ((hilbertSchmidtNorm_nonneg _).trans hb))
  simpa only [add_zero] using ha.add (GridSplit.small h)

end HighDimensionalNeumannPolya

module

public import HighDimensionalNeumannPolya.FinitePolarBlockFamily
public import HighDimensionalNeumannPolya.CompressedResolventTraceBounds

/-!
The exact rowwise and individual-slot costs of the finite polar
factorization. The row embeddings preserve Gram operators, so the
Schatten-four identities refer to the actual columns.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]

theorem finiteHilbertPairEmbed_adjoint_fst (i j : ι) (v : PiLp 2 H) :
    ((finiteHilbertPairEmbed i j).adjoint v).fst = v i := by
  apply ext_inner_left ℂ
  intro w
  have he := ContinuousLinearMap.adjoint_inner_right (finiteHilbertPairEmbed i j)
    (WithLp.toLp 2 (w, (0 : H j))) v
  rw [finiteHilbertPairEmbed_inner] at he
  simpa using he

theorem finiteHilbertPairEmbed_adjoint_snd (i j : ι) (v : PiLp 2 H) :
    ((finiteHilbertPairEmbed i j).adjoint v).snd = v j := by
  apply ext_inner_left ℂ
  intro w
  have he := ContinuousLinearMap.adjoint_inner_right (finiteHilbertPairEmbed i j)
    (WithLp.toLp 2 ((0 : H i), w)) v
  rw [finiteHilbertPairEmbed_inner] at he
  simpa using he

theorem finitePolarEdgeInteraction_eq_entries (i j : ι) (D : H j →L[ℂ] H i) :
    finitePolarEdgeInteraction i j D =
      (finiteHilbertSlot i).comp (D.comp (PiLp.proj 2 H j)) +
        (finiteHilbertSlot j).comp (D.adjoint.comp (PiLp.proj 2 H i)) := by
  apply ContinuousLinearMap.ext
  intro v
  change finiteHilbertSlot i
      ((finitePairBlock 0 D D.adjoint 0 ((finiteHilbertPairEmbed i j).adjoint v)).fst) +
    finiteHilbertSlot j
      ((finitePairBlock 0 D D.adjoint 0 ((finiteHilbertPairEmbed i j).adjoint v)).snd) = _
  rw [finitePairBlock_fst, finitePairBlock_snd]
  simp only [zero_apply, zero_add, add_zero]
  rw [finiteHilbertPairEmbed_adjoint_fst, finiteHilbertPairEmbed_adjoint_snd]
  rfl

theorem finitePolarEdgeColumns_first (i j : ι) (D : H j →L[ℂ] H i) :
    (finitePolarEdgeColumns i j D).comp hilbertFirstInclusion =
      (finiteHilbertSlot i).comp (polarSquareFirstColumn D) := by
  ext v
  simp [finitePolarEdgeColumns, finitePolarInteractionColumns, finiteHilbertPairEmbed]

theorem finitePolarEdgeColumns_second (i j : ι) (D : H j →L[ℂ] H i) :
    (finitePolarEdgeColumns i j D).comp hilbertSecondInclusion =
      (finiteHilbertSlot j).comp (polarSquareSecondColumn D) := by
  ext v
  simp [finitePolarEdgeColumns, finitePolarInteractionColumns, finiteHilbertPairEmbed]

theorem finitePolarEdgeColumns_first_gram (i j : ι) (D : H j →L[ℂ] H i) :
    ((finitePolarEdgeColumns i j D).comp hilbertFirstInclusion).adjoint.comp
        ((finitePolarEdgeColumns i j D).comp hilbertFirstInclusion) =
      operatorModulus D := by
  rw [finitePolarEdgeColumns_first, ContinuousLinearMap.adjoint_comp]
  have hs := finiteHilbertSlot_adjoint_comp_self (E := H) i
  calc
    _ = (polarSquareFirstColumn D).adjoint.comp
        (((finiteHilbertSlot i).adjoint.comp (finiteHilbertSlot i)).comp
          (polarSquareFirstColumn D)) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = _ := by
      rw [hs]
      change (polarSquareFirstColumn D).adjoint.comp (polarSquareFirstColumn D) = _
      exact polarSquareFirstColumn_adjoint_comp_self D

theorem finitePolarEdgeColumns_second_gram (i j : ι) (D : H j →L[ℂ] H i) :
    ((finitePolarEdgeColumns i j D).comp hilbertSecondInclusion).adjoint.comp
        ((finitePolarEdgeColumns i j D).comp hilbertSecondInclusion) =
      operatorModulus D := by
  rw [finitePolarEdgeColumns_second, ContinuousLinearMap.adjoint_comp]
  have hs := finiteHilbertSlot_adjoint_comp_self (E := H) j
  calc
    _ = (polarSquareSecondColumn D).adjoint.comp
        (((finiteHilbertSlot j).adjoint.comp (finiteHilbertSlot j)).comp
          (polarSquareSecondColumn D)) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = _ := by
      rw [hs]
      change (polarSquareSecondColumn D).adjoint.comp (polarSquareSecondColumn D) = _
      exact polarSquareSecondColumn_adjoint_comp_self D

theorem finitePolarEdgeColumns_first_schattenFourSquared (i j : ι)
    (D : H j →L[ℂ] H i) :
    schattenFourSquared ((finitePolarEdgeColumns i j D).comp hilbertFirstInclusion) =
      hilbertSchmidtNorm D := by
  rw [schattenFourSquared, finitePolarEdgeColumns_first_gram]
  unfold hilbertSchmidtNorm
  rw [operatorModulus_hilbertSchmidtSq]

theorem finitePolarEdgeColumns_second_schattenFourSquared (i j : ι)
    (D : H j →L[ℂ] H i) :
    schattenFourSquared ((finitePolarEdgeColumns i j D).comp hilbertSecondInclusion) =
      hilbertSchmidtNorm D := by
  rw [schattenFourSquared, finitePolarEdgeColumns_second_gram]
  unfold hilbertSchmidtNorm
  rw [operatorModulus_hilbertSchmidtSq]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K]

omit [DecidableEq ι] in
theorem finiteHilbertRows_hilbertSchmidtSq (A : K →L[ℂ] PiLp 2 H) :
    hilbertSchmidtSq A = ∑ i, hilbertSchmidtSq ((PiLp.proj 2 H i).comp A) := by
  classical
  let b := stdOrthonormalBasis ℂ K
  rw [finiteHilbertSchmidtSq_eq_basis_sum A b]
  simp_rw [PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact (finiteHilbertSchmidtSq_eq_basis_sum ((PiLp.proj 2 H i).comp A) b).symm

omit [DecidableEq ι] in
theorem finiteHilbertRows_hilbertSchmidtNorm_sq (A : K →L[ℂ] PiLp 2 H) :
    hilbertSchmidtNorm A ^ 2 =
      ∑ i, hilbertSchmidtNorm ((PiLp.proj 2 H i).comp A) ^ 2 := by
  simp_rw [hilbertSchmidtNorm_sq]
  rw [finiteHilbertRows_hilbertSchmidtSq, ENNReal.toReal_sum
    (fun i _ => (isHilbertSchmidt_of_finiteDimensional_domain _).ne)]

variable {ε : Type*} [Fintype ε]

theorem finitePolarFamilyColumns_edge [DecidableEq ε] (left right : ε → ι)
    (D : ∀ e, H (right e) →L[ℂ] H (left e)) (e : ε) :
    (finitePolarFamilyColumns left right D).comp (finiteHilbertSlot e) =
      finitePolarEdgeColumns (left e) (right e) (D e) := by
  apply ContinuousLinearMap.ext
  intro v
  change finiteHilbertColumnSum
    (fun e => finitePolarEdgeColumns (left e) (right e) (D e)) (PiLp.single 2 e v) = _
  exact finiteHilbertColumnSum_single
    (E := fun e => HilbertPair (H (right e)) (H (right e)))
    (fun e => finitePolarEdgeColumns (left e) (right e) (D e)) e v

theorem finitePolarFamily_first_row [DecidableEq ε] (left right : ε → ι)
    (D : ∀ e, H (right e) →L[ℂ] H (left e)) (e : ε) :
    (PiLp.proj 2 H (left e)).comp
        ((finitePolarFamilyColumns left right D).comp
          ((finiteHilbertSlot e).comp hilbertFirstInclusion)) =
      polarSquareFirstColumn (D e) := by
  rw [← ContinuousLinearMap.comp_assoc (finitePolarFamilyColumns left right D),
    finitePolarFamilyColumns_edge, finitePolarEdgeColumns_first]
  ext v
  simp

theorem finitePolarFamily_second_row [DecidableEq ε] (left right : ε → ι)
    (D : ∀ e, H (right e) →L[ℂ] H (left e)) (e : ε) :
    (PiLp.proj 2 H (right e)).comp
        ((finitePolarFamilyColumns left right D).comp
          ((finiteHilbertSlot e).comp hilbertSecondInclusion)) =
      polarSquareSecondColumn (D e) := by
  rw [← ContinuousLinearMap.comp_assoc (finitePolarFamilyColumns left right D),
    finitePolarFamilyColumns_edge, finitePolarEdgeColumns_second]
  ext v
  simp

theorem finitePolarFamily_first_row_schattenFourSquared [DecidableEq ε]
    (left right : ε → ι) (D : ∀ e, H (right e) →L[ℂ] H (left e)) (e : ε) :
    schattenFourSquared ((PiLp.proj 2 H (left e)).comp
        ((finitePolarFamilyColumns left right D).comp
          ((finiteHilbertSlot e).comp hilbertFirstInclusion))) =
      hilbertSchmidtNorm (D e) := by
  rw [finitePolarFamily_first_row, polarSquareFirstColumn_schattenFourSquared]

theorem finitePolarFamily_second_row_schattenFourSquared [DecidableEq ε]
    (left right : ε → ι) (D : ∀ e, H (right e) →L[ℂ] H (left e)) (e : ε) :
    schattenFourSquared ((PiLp.proj 2 H (right e)).comp
        ((finitePolarFamilyColumns left right D).comp
          ((finiteHilbertSlot e).comp hilbertSecondInclusion))) =
      hilbertSchmidtNorm (D e) := by
  rw [finitePolarFamily_second_row, polarSquareSecondColumn_schattenFourSquared]

variable [∀ i, FiniteDimensional ℂ (H i)]

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K] in
theorem finitePolarFamily_row_cost (left right : ε → ι)
    (hsep : ∀ e, left e ≠ right e)
    (D : ∀ e, H (right e) →L[ℂ] H (left e)) :
    (∑ i, hilbertSchmidtNorm
        ((PiLp.proj 2 H i).comp (finitePolarFamilyColumns left right D)) ^ 2) =
      ∑ e, (traceNorm (D e) + traceNorm (D e).adjoint) := by
  rw [← finiteHilbertRows_hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq,
    finitePolarFamily_hilbertSchmidtSq left right hsep D]
  rw [ENNReal.toReal_sum (fun e _ => ENNReal.add_ne_top.mpr
    ⟨(isTraceClass_of_finiteDimensional_domain (D e)).nuclearNorm_lt_top.ne,
      (isTraceClass_of_finiteDimensional_domain (D e).adjoint).nuclearNorm_lt_top.ne⟩)]
  apply Finset.sum_congr rfl
  intro e _
  exact ENNReal.toReal_add
    (isTraceClass_of_finiteDimensional_domain (D e)).nuclearNorm_lt_top.ne
    (isTraceClass_of_finiteDimensional_domain (D e).adjoint).nuclearNorm_lt_top.ne

end HighDimensionalNeumannPolya

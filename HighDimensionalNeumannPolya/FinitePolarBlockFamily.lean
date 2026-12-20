module

public import HighDimensionalNeumannPolya.FiniteHilbertColumns

/-!
The genuine polar factorization of an arbitrary finite family of
off-diagonal blocks. Each edge has two column slots, the global sign
operator swaps those slots, and the columns are assembled in the
original row Hilbert space.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]

def finiteHilbertPairEmbed (i j : ι) : HilbertPair (H i) (H j) →L[ℂ] PiLp 2 H :=
  (finiteHilbertSlot i).comp (WithLp.fstL 2 ℂ (H i) (H j)) +
    (finiteHilbertSlot j).comp (WithLp.sndL 2 ℂ (H i) (H j))

theorem finiteHilbertPairEmbed_inner (i j : ι) (v : HilbertPair (H i) (H j))
    (w : PiLp 2 H) :
    ⟪finiteHilbertPairEmbed i j v, w⟫_ℂ =
      ⟪v.fst, w i⟫_ℂ + ⟪v.snd, w j⟫_ℂ := by
  change ⟪finiteHilbertSlot i v.fst + finiteHilbertSlot j v.snd, w⟫_ℂ = _
  rw [inner_add_left, finiteHilbertSlot_inner_left, finiteHilbertSlot_inner_left]

omit [∀ i, CompleteSpace (H i)] in
theorem finiteHilbertPairEmbed_coord_left {i j : ι} (hij : i ≠ j)
    (v : HilbertPair (H i) (H j)) :
    finiteHilbertPairEmbed i j v i = v.fst := by
  simp [finiteHilbertPairEmbed, hij]

omit [∀ i, CompleteSpace (H i)] in
theorem finiteHilbertPairEmbed_coord_right {i j : ι} (hij : i ≠ j)
    (v : HilbertPair (H i) (H j)) :
    finiteHilbertPairEmbed i j v j = v.snd := by
  simp [finiteHilbertPairEmbed, hij]

theorem finiteHilbertPairEmbed_inner_self {i j : ι} (hij : i ≠ j)
    (v w : HilbertPair (H i) (H j)) :
    ⟪finiteHilbertPairEmbed i j v, finiteHilbertPairEmbed i j w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [finiteHilbertPairEmbed_inner, finiteHilbertPairEmbed_coord_left hij,
    finiteHilbertPairEmbed_coord_right hij]
  rfl

theorem finiteHilbertPairEmbed_norm {i j : ι} (hij : i ≠ j)
    (v : HilbertPair (H i) (H j)) :
    ‖finiteHilbertPairEmbed i j v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    finiteHilbertPairEmbed_inner_self hij]

def finitePolarEdgeColumns (i j : ι) (D : H j →L[ℂ] H i) :
    HilbertPair (H j) (H j) →L[ℂ] PiLp 2 H :=
  (finiteHilbertPairEmbed i j).comp (finitePolarInteractionColumns D)

def finitePolarEdgeInteraction (i j : ι) (D : H j →L[ℂ] H i) :
    PiLp 2 H →L[ℂ] PiLp 2 H :=
  (finiteHilbertPairEmbed i j).comp
    ((finitePairBlock 0 D D.adjoint 0).comp (finiteHilbertPairEmbed i j).adjoint)

theorem finitePolarEdge_factorization (i j : ι) (D : H j →L[ℂ] H i) :
    (finitePolarEdgeColumns i j D).comp
        (finitePairSwap.comp (finitePolarEdgeColumns i j D).adjoint) =
      finitePolarEdgeInteraction i j D := by
  have he := congrArg (fun A => (finiteHilbertPairEmbed i j).comp
    (A.comp (finiteHilbertPairEmbed i j).adjoint)) (finitePolarInteraction_factorization D)
  simpa only [finitePolarEdgeColumns, finitePolarEdgeInteraction,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc] using he

variable {ε : Type*} [Fintype ε]

def finitePolarFamilyColumns (left right : ε → ι)
    (D : ∀ e, H (right e) →L[ℂ] H (left e)) :
    PiLp 2 (fun e => HilbertPair (H (right e)) (H (right e))) →L[ℂ] PiLp 2 H :=
  finiteHilbertColumnSum (fun e => finitePolarEdgeColumns (left e) (right e) (D e))

def finitePolarFamilySwap (right : ε → ι) :
    PiLp 2 (fun e : ε => HilbertPair (H (right e)) (H (right e))) →L[ℂ]
      PiLp 2 (fun e : ε => HilbertPair (H (right e)) (H (right e))) :=
  finiteHilbertDiagonal fun _ => finitePairSwap

omit [Fintype ι] [DecidableEq ι] in
theorem finitePolarFamilySwap_selfAdjoint (right : ε → ι) :
    IsSelfAdjoint (finitePolarFamilySwap (H := H) right) := by
  change (finitePolarFamilySwap (H := H) right).adjoint = _
  unfold finitePolarFamilySwap
  rw [finiteHilbertDiagonal_adjoint]
  congr 1
  funext e
  exact finitePairSwap_selfAdjoint.adjoint_eq

omit [Fintype ι] [DecidableEq ι] [∀ i, CompleteSpace (H i)] [Fintype ε] in
theorem finitePolarFamilySwap_square (right : ε → ι) :
    finitePolarFamilySwap (H := H) right * finitePolarFamilySwap right = 1 := by
  ext v e
  change finitePairSwap (finitePairSwap (v e)) = v e
  exact congrArg (fun A : HilbertPair (H (right e)) (H (right e)) →L[ℂ]
    HilbertPair (H (right e)) (H (right e)) => A (v e)) finitePairSwap_square

theorem finitePolarFamily_factorization (left right : ε → ι)
    (D : ∀ e, H (right e) →L[ℂ] H (left e)) :
    (finitePolarFamilyColumns left right D).comp
        ((finitePolarFamilySwap right).comp (finitePolarFamilyColumns left right D).adjoint) =
      ∑ e, finitePolarEdgeInteraction (left e) (right e) (D e) := by
  rw [finitePolarFamilyColumns, finitePolarFamilySwap,
    finiteHilbertColumnSum_diagonal_factor]
  apply Finset.sum_congr rfl
  intro e _
  exact finitePolarEdge_factorization _ _ _

variable [∀ i, FiniteDimensional ℂ (H i)]

theorem finitePolarEdge_hilbertSchmidtSq {i j : ι} (hij : i ≠ j)
    (D : H j →L[ℂ] H i) :
    hilbertSchmidtSq (finitePolarEdgeColumns i j D) =
      nuclearNorm D + nuclearNorm D.adjoint := by
  have he : hilbertSchmidtSq (finitePolarEdgeColumns i j D) =
      hilbertSchmidtSq (finitePolarInteractionColumns D) := by
    simp only [hilbertSchmidtSq, finitePolarEdgeColumns, ContinuousLinearMap.comp_apply,
      finiteHilbertPairEmbed_norm hij]
  rw [he, finitePolarInteraction_hilbertSchmidtSq]

theorem finitePolarFamily_hilbertSchmidtSq (left right : ε → ι)
    (hsep : ∀ e, left e ≠ right e)
    (D : ∀ e, H (right e) →L[ℂ] H (left e)) :
    hilbertSchmidtSq (finitePolarFamilyColumns left right D) =
      ∑ e, (nuclearNorm (D e) + nuclearNorm (D e).adjoint) := by
  rw [finitePolarFamilyColumns, finiteHilbertColumnSum_hilbertSchmidtSq]
  apply Finset.sum_congr rfl
  intro e _
  exact finitePolarEdge_hilbertSchmidtSq (hsep e) (D e)

end HighDimensionalNeumannPolya

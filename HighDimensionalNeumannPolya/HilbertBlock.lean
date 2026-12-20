module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import HighDimensionalNeumannPolya.WholeSpaceHeat

/-!
Bounded two-by-two operators on the Hilbert direct sum, with actual
coordinate maps, adjoints and intrinsic Hilbert--Schmidt estimates.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev HilbertDouble (H : Type*) := WithLp 2 (H × H)

def blockOperator (A B C D : H →L[ℂ] H) :
    HilbertDouble H →L[ℂ] HilbertDouble H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((A.comp (WithLp.fstL 2 ℂ H H) + B.comp (WithLp.sndL 2 ℂ H H)).prod
      (C.comp (WithLp.fstL 2 ℂ H H) + D.comp (WithLp.sndL 2 ℂ H H)))

@[simp] theorem blockOperator_fst (A B C D : H →L[ℂ] H) (v : HilbertDouble H) :
    (blockOperator A B C D v).fst = A v.fst + B v.snd := rfl

@[simp] theorem blockOperator_snd (A B C D : H →L[ℂ] H) (v : HilbertDouble H) :
    (blockOperator A B C D v).snd = C v.fst + D v.snd := rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem hilbertDouble_ext {v w : HilbertDouble H}
    (hf : v.fst = w.fst) (hs : v.snd = w.snd) : v = w :=
  (WithLp.equiv 2 (H × H)).injective (Prod.ext hf hs)

theorem blockOperator_add (A B C D A' B' C' D' : H →L[ℂ] H) :
    blockOperator A B C D + blockOperator A' B' C' D' =
      blockOperator (A + A') (B + B') (C + C') (D + D') := by
  apply ContinuousLinearMap.ext
  intro v
  apply hilbertDouble_ext <;> simp <;> abel

theorem blockOperator_sub (A B C D A' B' C' D' : H →L[ℂ] H) :
    blockOperator A B C D - blockOperator A' B' C' D' =
      blockOperator (A - A') (B - B') (C - C') (D - D') := by
  apply ContinuousLinearMap.ext
  intro v
  apply hilbertDouble_ext <;> simp <;> abel

theorem blockDiagonal_sub (A D A' D' : H →L[ℂ] H) :
    blockOperator A 0 0 D - blockOperator A' 0 0 D' =
      blockOperator (A - A') 0 0 (D - D') := by
  rw [blockOperator_sub]
  simp only [sub_self]

theorem blockOperator_mul (A B C D A' B' C' D' : H →L[ℂ] H) :
    blockOperator A B C D * blockOperator A' B' C' D' =
      blockOperator (A * A' + B * C') (A * B' + B * D')
        (C * A' + D * C') (C * B' + D * D') := by
  apply ContinuousLinearMap.ext
  intro v
  apply hilbertDouble_ext <;>
    simp [map_add] <;> abel

@[simp] theorem blockOperator_zero :
    blockOperator (0 : H →L[ℂ] H) 0 0 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply hilbertDouble_ext <;> simp

@[simp] theorem blockOperator_one :
    blockOperator (1 : H →L[ℂ] H) 0 0 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply hilbertDouble_ext <;> simp

section Adjoint

variable [CompleteSpace H]

theorem blockOperator_adjoint (A B C D : H →L[ℂ] H) :
    (blockOperator A B C D).adjoint =
      blockOperator A.adjoint C.adjoint B.adjoint D.adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪A w.fst + B w.snd, v.fst⟫_ℂ + ⟪C w.fst + D w.snd, v.snd⟫_ℂ =
    ⟪w.fst, A.adjoint v.fst + C.adjoint v.snd⟫_ℂ +
      ⟪w.snd, B.adjoint v.fst + D.adjoint v.snd⟫_ℂ
  simp only [
    inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  abel

theorem blockOperator_selfAdjoint {A B D : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (blockOperator A B B.adjoint D) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', blockOperator_adjoint,
    hA.adjoint_eq, hD.adjoint_eq, ContinuousLinearMap.adjoint_adjoint]

theorem blockDiagonal_selfAdjoint {A D : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (blockOperator A 0 0 D) := by
  simpa only [map_zero] using blockOperator_selfAdjoint (B := 0) hA hD

end Adjoint

def hilbertFirstInclusion : H →L[ℂ] HilbertDouble H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ H).prod 0)

def hilbertSecondInclusion : H →L[ℂ] HilbertDouble H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((0 : H →L[ℂ] H).prod (ContinuousLinearMap.id ℂ H))

@[simp] theorem hilbertFirstInclusion_fst (v : H) :
    (hilbertFirstInclusion v).fst = v := rfl

@[simp] theorem hilbertFirstInclusion_snd (v : H) :
    (hilbertFirstInclusion v).snd = 0 := rfl

@[simp] theorem hilbertSecondInclusion_fst (v : H) :
    (hilbertSecondInclusion v).fst = 0 := rfl

@[simp] theorem hilbertSecondInclusion_snd (v : H) :
    (hilbertSecondInclusion v).snd = v := rfl

theorem norm_hilbertFirstInclusion (v : H) : ‖hilbertFirstInclusion v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, hilbertFirstInclusion_fst,
    hilbertFirstInclusion_snd, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

theorem norm_hilbertSecondInclusion (v : H) : ‖hilbertSecondInclusion v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, hilbertSecondInclusion_fst,
    hilbertSecondInclusion_snd, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]

theorem hilbertSchmidtSq_comp_right_contraction [CompleteSpace H] {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (R : L →L[ℂ] H) (hR : ∀ v, ‖R v‖ ≤ ‖v‖) :
    hilbertSchmidtSq (A.comp R) ≤ hilbertSchmidtSq A := by
  have hn : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun v => by simpa only [one_mul] using hR v)
  apply (hilbertSchmidtSq_comp_right_le A R).trans
  have hs : ENNReal.ofReal (‖R‖ ^ 2) ≤ 1 := by
    simpa only [one_pow, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  simpa only [one_mul] using mul_le_mul_left hs (hilbertSchmidtSq A)

theorem blockOperator_eq_entries (A B C D : H →L[ℂ] H) :
    blockOperator A B C D =
      hilbertFirstInclusion.comp (A.comp (WithLp.fstL 2 ℂ H H)) +
        hilbertFirstInclusion.comp (B.comp (WithLp.sndL 2 ℂ H H)) +
        hilbertSecondInclusion.comp (C.comp (WithLp.fstL 2 ℂ H H)) +
        hilbertSecondInclusion.comp (D.comp (WithLp.sndL 2 ℂ H H)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply hilbertDouble_ext <;> simp

theorem hilbertSchmidtSq_comp_fst_le [CompleteSpace H] (T : H →L[ℂ] H) :
    hilbertSchmidtSq (T.comp (WithLp.fstL 2 ℂ H H)) ≤ hilbertSchmidtSq T :=
  hilbertSchmidtSq_comp_right_contraction (H := H) (K := H)
    (L := HilbertDouble H) T _ (WithLp.norm_fst_le H)

theorem hilbertSchmidtSq_comp_snd_le [CompleteSpace H] (T : H →L[ℂ] H) :
    hilbertSchmidtSq (T.comp (WithLp.sndL 2 ℂ H H)) ≤ hilbertSchmidtSq T :=
  hilbertSchmidtSq_comp_right_contraction (H := H) (K := H)
    (L := HilbertDouble H) T _ (WithLp.norm_snd_le H)

theorem hilbertSchmidtSq_firstInclusion_comp_le (T : HilbertDouble H →L[ℂ] H) :
    hilbertSchmidtSq ((hilbertFirstInclusion (H := H)).comp T) ≤ hilbertSchmidtSq T := by
  simp only [hilbertSchmidtSq, ContinuousLinearMap.comp_apply, norm_hilbertFirstInclusion]
  exact le_rfl

theorem hilbertSchmidtSq_secondInclusion_comp_le (T : HilbertDouble H →L[ℂ] H) :
    hilbertSchmidtSq ((hilbertSecondInclusion (H := H)).comp T) ≤ hilbertSchmidtSq T := by
  simp only [hilbertSchmidtSq, ContinuousLinearMap.comp_apply, norm_hilbertSecondInclusion]
  exact le_rfl

theorem blockOperator_hilbertSchmidtSq_le [CompleteSpace H] (A B C D : H →L[ℂ] H) :
    hilbertSchmidtSq (blockOperator A B C D) ≤
      4 * (hilbertSchmidtSq A + hilbertSchmidtSq B +
        hilbertSchmidtSq C + hilbertSchmidtSq D) := by
  rw [blockOperator_eq_entries]
  apply (hilbertSchmidtSq_add_four_le _ _ _ _).trans
  exact mul_le_mul_right (add_le_add (add_le_add (add_le_add
    ((hilbertSchmidtSq_firstInclusion_comp_le _).trans (hilbertSchmidtSq_comp_fst_le A))
      ((hilbertSchmidtSq_firstInclusion_comp_le _).trans (hilbertSchmidtSq_comp_snd_le B)))
      ((hilbertSchmidtSq_secondInclusion_comp_le _).trans (hilbertSchmidtSq_comp_fst_le C)))
      ((hilbertSchmidtSq_secondInclusion_comp_le _).trans (hilbertSchmidtSq_comp_snd_le D))) 4

end HighDimensionalNeumannPolya

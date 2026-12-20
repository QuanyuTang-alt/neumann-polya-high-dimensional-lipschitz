module

public import HighDimensionalNeumannPolya.FiniteCountCongruence
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
Actual rectangular two-by-two blocks on the Hilbert product of
two possibly different finite-dimensional spaces. Their diagonal
negative counts add, and triangular shears are invertible.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev HilbertPair (H K : Type*) := WithLp 2 (H × K)

def finitePairBlock (A : H →L[ℂ] H) (B : K →L[ℂ] H)
    (C : H →L[ℂ] K) (D : K →L[ℂ] K) :
    HilbertPair H K →L[ℂ] HilbertPair H K :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap.comp
    ((A.comp (WithLp.fstL 2 ℂ H K) + B.comp (WithLp.sndL 2 ℂ H K)).prod
      (C.comp (WithLp.fstL 2 ℂ H K) + D.comp (WithLp.sndL 2 ℂ H K)))

@[simp] theorem finitePairBlock_fst (A : H →L[ℂ] H) (B : K →L[ℂ] H)
    (C : H →L[ℂ] K) (D : K →L[ℂ] K) (v : HilbertPair H K) :
    (finitePairBlock A B C D v).fst = A v.fst + B v.snd := rfl

@[simp] theorem finitePairBlock_snd (A : H →L[ℂ] H) (B : K →L[ℂ] H)
    (C : H →L[ℂ] K) (D : K →L[ℂ] K) (v : HilbertPair H K) :
    (finitePairBlock A B C D v).snd = C v.fst + D v.snd := rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
theorem hilbertPair_ext {v w : HilbertPair H K}
    (hf : v.fst = w.fst) (hs : v.snd = w.snd) : v = w :=
  (WithLp.equiv 2 (H × K)).injective (Prod.ext hf hs)

theorem finitePairBlock_mul
    (A A' : H →L[ℂ] H) (B B' : K →L[ℂ] H)
    (C C' : H →L[ℂ] K) (D D' : K →L[ℂ] K) :
    finitePairBlock A B C D * finitePairBlock A' B' C' D' =
      finitePairBlock (A.comp A' + B.comp C') (A.comp B' + B.comp D')
        (C.comp A' + D.comp C') (C.comp B' + D.comp D') := by
  ext v
  apply hilbertPair_ext <;> simp [map_add] <;> abel

@[simp] theorem finitePairBlock_zero :
    finitePairBlock (0 : H →L[ℂ] H) (0 : K →L[ℂ] H) 0 (0 : K →L[ℂ] K) = 0 := by
  ext v
  apply hilbertPair_ext <;> simp

@[simp] theorem finitePairBlock_one :
    finitePairBlock (1 : H →L[ℂ] H) (0 : K →L[ℂ] H) 0 (1 : K →L[ℂ] K) = 1 := by
  ext v
  apply hilbertPair_ext <;> simp

variable [CompleteSpace H] [CompleteSpace K]

theorem finitePairBlock_adjoint (A : H →L[ℂ] H) (B : K →L[ℂ] H)
    (C : H →L[ℂ] K) (D : K →L[ℂ] K) :
    (finitePairBlock A B C D).adjoint =
      finitePairBlock A.adjoint C.adjoint B.adjoint D.adjoint := by
  ext v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪A w.fst + B w.snd, v.fst⟫_ℂ + ⟪C w.fst + D w.snd, v.snd⟫_ℂ =
    ⟪w.fst, A.adjoint v.fst + C.adjoint v.snd⟫_ℂ +
      ⟪w.snd, B.adjoint v.fst + D.adjoint v.snd⟫_ℂ
  simp only [inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  abel

theorem finitePairBlock_isSelfAdjoint
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (D : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hD : IsSelfAdjoint D) :
    IsSelfAdjoint (finitePairBlock A C C.adjoint D) := by
  change (finitePairBlock A C C.adjoint D).adjoint = finitePairBlock A C C.adjoint D
  rw [finitePairBlock_adjoint, hA.adjoint_eq, hD.adjoint_eq,
    ContinuousLinearMap.adjoint_adjoint]

def finitePairUpperShear (B : K →L[ℂ] H) :
    HilbertPair H K →L[ℂ] HilbertPair H K := finitePairBlock 1 B 0 1

omit [CompleteSpace H] [CompleteSpace K] in
theorem finitePairUpperShear_isUnit (B : K →L[ℂ] H) :
    IsUnit (finitePairUpperShear B) := by
  refine ⟨⟨finitePairUpperShear B, finitePairUpperShear (-B), ?_, ?_⟩, rfl⟩ <;>
    ext v <;> apply hilbertPair_ext <;> simp [finitePairUpperShear]

def finitePairLowerShear (C : H →L[ℂ] K) :
    HilbertPair H K →L[ℂ] HilbertPair H K := finitePairBlock 1 0 C 1

omit [CompleteSpace H] [CompleteSpace K] in
theorem finitePairLowerShear_isUnit (C : H →L[ℂ] K) :
    IsUnit (finitePairLowerShear C) := by
  refine ⟨⟨finitePairLowerShear C, finitePairLowerShear (-C), ?_, ?_⟩, rfl⟩ <;>
    ext v <;> apply hilbertPair_ext <;> simp [finitePairLowerShear]

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem finiteMatrixNegativeCount_finitePairBlockDiagonal
    (A : H →L[ℂ] H) (D : K →L[ℂ] K) (hA : IsSelfAdjoint A) (hD : IsSelfAdjoint D) :
    finiteMatrixNegativeCount (finitePairBlock A (0 : K →L[ℂ] H) 0 D) =
      finiteMatrixNegativeCount A + finiteMatrixNegativeCount D := by
  classical
  let b := hA.isSymmetric.eigenvectorBasis rfl
  let c := hD.isSymmetric.eigenvectorBasis rfl
  let ν := finiteSelfAdjointEigenvalues A hA
  let ω := finiteSelfAdjointEigenvalues D hD
  have hb : ∀ i, A (b i) = (ν i : ℂ) • b i := fun i =>
    hA.isSymmetric.apply_eigenvectorBasis rfl i
  have hc : ∀ i, D (c i) = (ω i : ℂ) • c i := fun i =>
    hD.isSymmetric.apply_eigenvectorBasis rfl i
  have hbc : ∀ i, finitePairBlock A (0 : K →L[ℂ] H) 0 D (b.prod c i) =
      ((Sum.elim ν ω i : ℝ) : ℂ) • b.prod c i := by
    intro i
    cases i with
    | inl i => apply hilbertPair_ext <;> simp [OrthonormalBasis.prod_apply, hb i]
    | inr i => apply hilbertPair_ext <;> simp [OrthonormalBasis.prod_apply, hc i]
  have hAD : IsSelfAdjoint (finitePairBlock A (0 : K →L[ℂ] H) 0 D) :=
    by simpa only [map_zero] using finitePairBlock_isSelfAdjoint A 0 D hA hD
  rw [finiteMatrixNegativeCount_eq_eigenbasis_card _ hAD (b.prod c) (Sum.elim ν ω) hbc,
    finiteMatrixNegativeCount_eq_eigenbasis_card A hA b ν hb,
    finiteMatrixNegativeCount_eq_eigenbasis_card D hD c ω hc]
  let S := Finset.univ.filter fun i => Sum.elim ν ω i < 0
  have hl : S.toLeft = Finset.univ.filter fun i => ν i < 0 := by ext i; simp [S]
  have hr : S.toRight = Finset.univ.filter fun i => ω i < 0 := by ext i; simp [S]
  exact (S.card_toLeft_add_card_toRight.trans (by rfl)).symm.trans (by rw [hl, hr])

end HighDimensionalNeumannPolya

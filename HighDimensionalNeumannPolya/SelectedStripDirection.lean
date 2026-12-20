module

public import HighDimensionalNeumannPolya.GridSelection
public import HighDimensionalNeumannPolya.MomentumCellAverage

/-! A selected grid rectangle admits one common direction for each
choice of the two signs. It works for every vector of both cells. -/

@[expose] public noncomputable section
open NormedSpace
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {ι : Type*} [Fintype ι] {c : ℝ} {n m k : ℕ}
    {y z a : EuclideanSpace ℝ ι}

def GridSelection.direction (c σ τ : ℝ) (n m k : ℕ) (y z a : EuclideanSpace ℝ ι) :=
  signedBisector σ τ (normalize (refinedGridMomentumCenter c n (max n m) k y a))
    (normalize (refinedGridMomentumCenter c m (max n m) k z a))

theorem GridSelection.direction_norm (s : GridSelection c n m k y z a)
    {σ τ : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1) :
    ‖direction c σ τ n m k y z a‖ = 1 :=
  signedBisector_norm σ τ hσ hτ _ _ (dyadicScale_pos k) s.pair.1

theorem GridSelection.direction_good (s : GridSelection c n m k y z a)
    (hc : 0 < c) (hc' : c ≤ 1/10)
    (hsmall : Real.sqrt (Fintype.card ι) * c ≤ 1/20000)
    {σ τ : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1)
    {a' : EuclideanSpace ℝ ι} (ha' : a' ∈ closedCoordinateCell
      (ownDyadicGridCenter c (max n m + k) a) (c * dyadicScale (max n m + k)))
    {y' z' : EuclideanSpace ℝ ι}
    (hy : dyadicGridIndex c (n+k) y' = dyadicGridIndex c (n+k) y)
    (hz : dyadicGridIndex c (m+k) z' = dyadicGridIndex c (m+k) z) :
    c * dyadicScale (max n m+k) < σ * ⟪direction c σ τ n m k y z a, y'+a'⟫_ℝ ∧
    c * dyadicScale (max n m+k) < τ * ⟪direction c σ τ n m k y z a, z'+a'⟫_ℝ := by
  have h := s.transport hy hz rfl
  have he := pairGridStopsAt_signed_lower hc hsmall h.fst h.snd h.pair ha' σ τ hσ hτ
  have hl : c * dyadicScale (max n m+k) < 98 * dyadicScale (max n m+k) / 400 := by
    nlinarith [dyadicScale_pos (max n m+k)]
  have hdir : direction c σ τ n m k y' z' a = direction c σ τ n m k y z a := by
    simp only [direction, refinedGridMomentumCenter, ownDyadicGridCenter, hy, hz]
  rw [← hdir]
  exact ⟨hl.trans_le he.1,hl.trans_le he.2⟩

variable {d l : ℕ} {I I' H G : Type} [Fintype I] [Fintype I']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem GridSelection.cellSigns (S : ParameterSlice d l)
    (D : FrozenBlock d I H) (E : FrozenBlock d I' G)
    {y z a : ParameterSpace l} (s : GridSelection c n m k y z a)
    (hc : 0 < c) (hc' : c ≤ 1/10)
    (hsmall : Real.sqrt (Fintype.card (Fin l)) * c ≤ 1/20000)
    (hy : ∀ i, dyadicGridIndex c (n+k) (S.project (D.y i)) = dyadicGridIndex c (n+k) y)
    (hz : ∀ j, dyadicGridIndex c (m+k) (S.project (E.y j)) = dyadicGridIndex c (m+k) z) :
    S.CellSigns D E (ownDyadicGridCenter c (max n m+k) a) (c * dyadicScale (max n m+k)) := by
  intro σ τ hσ hτ
  refine ⟨_, s.direction_norm hσ hτ, ?_⟩
  intro x hx
  exact ⟨fun i => (s.direction_good hc hc' hsmall hσ hτ hx (hy i) rfl).1,
    fun j => (s.direction_good hc hc' hsmall hσ hτ hx rfl (hz j)).2⟩

end HighDimensionalNeumannPolya

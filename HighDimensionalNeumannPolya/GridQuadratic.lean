module

public import HighDimensionalNeumannPolya.GridSandwich
public import HighDimensionalNeumannPolya.GridSplitProduct

/-! The two terms from the position factors in the quadratic word
are transposes of one another with the endpoints exchanged. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}
variable (b : OrthonormalBasis ι ℂ H) (f h u x : ι → ℝ) (P : H →L[ℂ] H)

def gridQuadraticSide :=
  gridSandwich b f h (gridBracket b P x * basisDiag b u * P)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridQuadraticSide_move :
    gridQuadraticSide b f h u x P =
      gridBracket b (gridSandwich b f (u*h) P) x * P -
        gridBracket b (gridSandwich b f u P) x * gridBracket b P h := by
  have he : basisDiag b (u*h) = basisDiag b u * basisDiag b h := (basisDiag_mul b u h).symm
  rw [← gridSandwich_bracket,← gridSandwich_bracket,gridQuadraticSide]
  simp only [gridSandwich,he,gridBracket]
  noncomm_ring

omit [FiniteDimensional ℂ H] in
theorem gridQuadraticSide_adjoint (hp : IsSelfAdjoint P) :
    (gridQuadraticSide b h f u x P).adjoint =
      -(gridSandwich b f h (P * basisDiag b u * gridBracket b P x)) := by
  rw [gridQuadraticSide,gridSandwich,gridSandwich,gridBracket]
  change star (_ * _ * _) = _
  simp only [star_mul,star_sub,(basisDiag_self b _).star_eq,hp.star_eq]
  noncomm_ring

omit [FiniteDimensional ℂ H] in
theorem gridQuadratic_bracket (hp : IsSelfAdjoint P) :
    gridBracket b (gridSandwich b f h (P * basisDiag b u * P)) x =
      gridQuadraticSide b f h u x P - (gridQuadraticSide b h f u x P).adjoint := by
  have he : gridBracket b (basisDiag b u) x = 0 := by
    rw [gridBracket,basisDiag_comm,sub_self]
  rw [gridQuadraticSide_adjoint b f h u x P hp,sub_neg_eq_add,gridQuadraticSide,
    ← gridSandwich_bracket,gridBracket_mul,gridBracket_mul,he,mul_zero,add_zero,
    gridSandwich_add]

variable {b f h u x P} {v w : ℝ}

theorem gridQuadraticSide_split
    (ha : GridSplit b y (4*g) (gridBracket b (gridSandwich b f (u*h) P) x) s r m)
    (hg : 0 < g) (hb : GridFarBound b y g P m') (hp : ‖P‖ ≤ 2)
    (hd : hilbertSchmidtNorm (gridBracket b (gridSandwich b f u P) x) ≤ v)
    (he : hilbertSchmidtNorm (gridBracket b P h) ≤ w) :
    GridSplit b y g (gridQuadraticSide b f h u x P)
      (2*s + d*(3*(m*m')) + v*w) (4*(2*r)) (2*m) := by
  rw [gridQuadraticSide_move]
  have ht := (traceNorm_hilbertSchmidt_mul_le
    (isHilbertSchmidt_of_finiteDimensional_domain _)
    (isHilbertSchmidt_of_finiteDimensional_domain _)).trans
      (mul_le_mul hd he (hilbertSchmidtNorm_nonneg _) ((hilbertSchmidtNorm_nonneg _).trans hd))
  simpa only [add_zero] using (ha.mul_right hg hb hp).sub (GridSplit.small ht)

end HighDimensionalNeumannPolya

module

public import HighDimensionalNeumannPolya.GridNumerator
public import HighDimensionalNeumannPolya.GridQuadratic

/-! A common bound for all the pieces of one off-diagonal trial block. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}
variable {a c u v z x : ι → ℝ} {P Q : H →L[ℂ] H} {R : Fin d → H →L[ℂ] H}
  {m₀ e e' s₀ s₁ s₂ : ℝ}

def gridNumeratorCharge (d : ℕ) (s s₀ s₁ s₂ e e' m m' : ℝ) :=
  6*s + 6*d*(m*m') + e + e' + s₂ + 2*(s₁+s₀)

set_option maxHeartbeats 900000 in
theorem gridNumerator_split (hp : IsSelfAdjoint P) (hg : 0 < g)
    (hb : GridFarBound b y g P m₀) (hn : ‖P‖ ≤ 2)
    (h₁ : GridSplit b y (4*g) (gridBracket b (gridSandwich b (a*v) (c*u) P) x) s r m)
    (h₂ : GridSplit b y (4*g) (gridBracket b (gridSandwich b (a*u) (c*v) P) x) s r m)
    (h₃ : GridSplit b y (4*g) (gridBracket b (gridSandwich b (a*u) (z*(c*u)) P) x) s r m)
    (h₄ : GridSplit b y (4*g) (gridBracket b (gridSandwich b (c*u) (z*(a*u)) P) x) s r m)
    (he : hilbertSchmidtNorm (gridBracket b (gridSandwich b (a*u) z P) x) *
        hilbertSchmidtNorm (gridBracket b P (c*u)) ≤ e)
    (he' : hilbertSchmidtNorm (gridBracket b (gridSandwich b (c*u) z P) x) *
        hilbertSchmidtNorm (gridBracket b P (a*u)) ≤ e')
    (hD : GridSplit b y g (gridBracket b (gridDisplacement b y
      (gridSandwich b (a*u) (c*u) P)) x) s₂ r' m')
    (hG : GridSplit b y g (gridBracket b (gridGradient b y
      (fun i => gridSandwich b (a*u) (c*u) (R i))) x) s₁ r' m')
    (hQ : GridSplit b y g (gridBracket b (gridSandwich b (a*u) (c*u) Q) x) s₀ r' m') :
    GridSplit b y g (gridBracket b (gridSandwich b a c (gridNumerator b y u v z P Q R)) x)
      (gridNumeratorCharge d s s₀ s₁ s₂ e e' m m₀) (18*r + 5*r') (6*m + 5*m') := by
  rw [gridNumerator_expand,gridBracket_add,gridBracket_sub,gridBracket_add,
    gridQuadratic_bracket b _ _ _ _ P hp,gridBracket_add,gridBracket_smul,gridBracket_sub,
    gridBracket_smul]
  have h₅ := (gridQuadraticSide_split h₃ hg hb hn le_rfl le_rfl).mono
    (add_le_add_right he _) le_rfl le_rfl
  have h₆ := (gridQuadraticSide_split h₄ hg hb hn le_rfl le_rfl).mono
    (add_le_add_right he' _) le_rfl le_rfl
  have h₇ := ((h₁.add h₂).gap_mono (show g ≤ 4*g by linarith)).sub (h₅.sub h₆.adjoint)
  have h₈ := hD.add (((hG.smul Complex.I).sub hQ).smul (2 : ℂ))
  norm_num only [Complex.norm_I,Complex.norm_ofNat] at h₈
  unfold gridNumeratorCharge
  exact (h₇.add h₈).mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

end HighDimensionalNeumannPolya

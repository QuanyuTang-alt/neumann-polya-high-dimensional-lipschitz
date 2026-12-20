module

public import HighDimensionalNeumannPolya.GridFarBound
public import HighDimensionalNeumannPolya.PrimaryRotationFourier

/-! Two consecutive coordinate selections. The first one is made on
a derivative direction and the second one on an angular coordinate.
On the complement of either selection an actual gap survives. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {b : OrthonormalBasis ι ℂ H} {y : ι → Point d} {k : Fin d}
  {A B : H →L[ℂ] H} {g s r m s' r' m' : ℝ}

structure AngularProfile (ψ : ℝ → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  bound : ∀ t, |ψ t| ≤ 1
  lip : ∀ u v, |ψ u-ψ v| ≤ L*|u-v|

def signedRotationProfile (c : Bool) (p : PrimaryRotationKind) (x : ℝ) :=
  primaryRotationProfile p (if c then x else -x)

theorem signedRotationProfile_angular (c : Bool) (p : PrimaryRotationKind) :
    AngularProfile (signedRotationProfile c p) primaryRotationDerivativeBound := by
  refine ⟨NNReal.coe_nonneg _,fun _ => primaryRotationProfile_norm_le p _,?_⟩
  intro u v
  have h := (primaryRotationProfile_lipschitz p).dist_le_mul
    (if c then u else -u) (if c then v else -v)
  cases c <;> simpa [signedRotationProfile,Real.dist_eq,neg_sub_neg,abs_sub_comm v u] using h

variable {ψ : ℝ → ℝ} {L : ℝ}

theorem GridFarBound.angular_mask (ha : GridFarBound b y g A m) (hg : 0 < g)
    (ht : traceNorm A ≤ r) (hn : traceNorm (nearMask b (gridAxis y k) g A) ≤ s)
    (j : Fin d) (hp : AngularProfile ψ L) :
    GridSplit b y g (gridBracket b A (ψ ∘ gridAxis y j)) (12*L*g*s) (8*s+8*r) (4*m) := by
  let x := gridAxis y k
  have h₁ := (ha.near x g).angular hg hn j hp.nonneg hp.bound hp.lip
  have h₂ := (GridSplit.onlyGap (farMask_gap b A (y:=y) k hg)
    ((farMask_trace b x (h:=g) A).trans (mul_le_mul_of_nonneg_left ht
      (by norm_num : (0:ℝ) ≤ 4))) (ha k)).bracket (a:=ψ ∘ gridAxis y j)
      (fun i => hp.bound _)
  have he : A = nearMask b x g A + farMask b x g A := (nearMask_farMask _ _ _ _).symm
  rw [he,gridBracket_add]
  exact (h₁.add h₂).mono (by linarith) (by linarith) (by linarith)

theorem GridFarBound.angular_linear (ha : GridFarBound b y g A m)
    (hg : 0 < g) (ht : traceNorm A ≤ s)
    (i j : Fin d) (hr : 0 ≤ r) (hx : ∀ a, |gridAxis y i a| ≤ r)
    (hp : AngularProfile ψ L) :
    GridSplit b y g (gridBracket b (gridBracket b A (gridAxis y i)) (ψ ∘ gridAxis y j))
      (12*L*g*(12*g*s)) (8*(12*g*s) + 8*(2*r*s)) (4*(2*r*m)) :=
  (ha.bracket hr hx).angular_mask hg
    ((gridBracket_trace_le b _ A hr hx).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    ((nearMask_linear_trace b (gridAxis y i) A hg).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))) j hp

theorem GridFarBound.angular_quadratic (ha : GridFarBound b y g A m)
    (hg : 0 < g) (ht : traceNorm A ≤ s)
    (i j : Fin d) (hr : 0 ≤ r) (hx : ∀ a, |gridAxis y i a| ≤ r)
    (hp : AngularProfile ψ L) :
    GridSplit b y g
      (gridBracket b (gridBracket b (gridBracket b A (gridAxis y i)) (gridAxis y i))
        (ψ ∘ gridAxis y j))
      (12*L*g*(12*g*(12*g*s))) (8*(12*g*(12*g*s)) + 8*(2*r*(2*r*s))) (4*(2*r*(2*r*m))) :=
  ((ha.bracket hr hx).bracket hr hx).angular_mask hg
    ((gridBracket_trace_le b _ _ hr hx).trans (mul_le_mul_of_nonneg_left
      ((gridBracket_trace_le b _ _ hr hx).trans (mul_le_mul_of_nonneg_left ht
        (by positivity))) (by positivity)))
    ((nearMask_quadratic_trace b (gridAxis y i) A hg).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity))
        (by positivity))) j hp

end HighDimensionalNeumannPolya

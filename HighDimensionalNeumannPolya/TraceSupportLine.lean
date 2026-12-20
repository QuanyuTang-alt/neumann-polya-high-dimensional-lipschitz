module

public import HighDimensionalNeumannPolya.TraceEigenbasisCFC
public import HighDimensionalNeumannPolya.TraceDiagonalExpansion

/-! A supporting affine function yields a lower bound for every unit-vector
diagonal of the functional calculus of a self-adjoint trace-class operator. -/

@[expose] public noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {A : H →L[ℂ] H}

/-- Real-valued functional calculus in the convention used by the relative traces. -/
def realTestOperator (f : ℝ → ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun z : ℂ => (f z.re : ℂ)) A

theorem realTestOperator_selfAdjoint (f : ℝ → ℝ) (A : H →L[ℂ] H) :
    IsSelfAdjoint (realTestOperator f A) := by
  rw [isSelfAdjoint_iff, realTestOperator, ← cfc_star]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem realTestOperator_isTraceClass (hc : IsTraceClass A) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ᶠ x in 𝓝 0, f x = 0) :
    IsTraceClass (realTestOperator f A) := by
  refine hc.cfc_of_zero_nhds hA
    (show Continuous (fun z : ℂ => (f z.re : ℂ)) by fun_prop) ?_
  have hre : Tendsto Complex.re (𝓝 0) (𝓝 0) := Complex.continuous_re.continuousAt
  exact (hre.eventually hf₀).mono fun _ h => by rw [h, Complex.ofReal_zero]

theorem realDiagonal_support_line (hc : IsTraceClass A) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Continuous f) {r w : ℝ}
    (ht : ∀ x, f r + w * (x - r) ≤ f x) {u : H} (hu : ‖u‖ = 1) :
    f r + w * (realDiagonal A u - r) ≤ realDiagonal (realTestOperator f A) u := by
  let e := hc.eigenbasis hA
  have hx := hasSum_realDiagonal_eigen e.b A hA.isSymmetric e.val e.eigen u
  have hu' := hilbertBasis_hasSum_norm_inner_sq e.b u
  rw [hu, one_pow] at hu'
  have hfx := hasSum_realDiagonal_eigen e.b (realTestOperator f A)
    (realTestOperator_selfAdjoint f A).isSymmetric (fun i => f (e.val i))
    (fun i => cfc_apply_eigenvector (f := fun z : ℂ => (f z.re : ℂ)) hA
      (e.eigen i) (e.b.orthonormal.ne_zero i) (by fun_prop)) u
  have hl := (hu'.mul_left (f r)).add ((hx.sub (hu'.mul_left r)).mul_left w)
  simp only [mul_one] at hl
  refine hasSum_le (fun i => ?_) hl hfx
  simpa only [add_mul, sub_mul, mul_assoc] using
    (mul_le_mul_of_nonneg_right (ht (e.val i)) (sq_nonneg ‖⟪e.b i, u⟫_ℂ‖))

end HighDimensionalNeumannPolya

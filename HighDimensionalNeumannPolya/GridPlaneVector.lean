module

public import HighDimensionalNeumannPolya.GridKernel
public import HighDimensionalNeumannPolya.FourierKernel
public import HighDimensionalNeumannPolya.TraceRankOne

/-! Finite plane waves with real endpoint weights. A pointwise
rank-one identity accounts for the full normalization in the two
momentum cells. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped InnerProductSpace ComplexConjugate
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)

theorem forwardPhase_conj {d : ℕ} (x ξ : Point d) :
    conj (forwardPhase x ξ) = ((Real.fourierChar ⟪x,ξ⟫_ℝ : Circle) : ℂ) := by
  rw [forwardPhase,← Circle.coe_inv_eq_conj,Real.fourierChar.map_neg_eq_inv,inv_inv]

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : OrthonormalBasis ι ℂ H) (ξ : ι → Point d) (F G : ι → ℝ)

def gridMassNorm (w : ι → ℝ) : ℝ := Real.sqrt (∑ i, w i ^ 2)

theorem gridMassNorm_nonneg (w : ι → ℝ) : 0 ≤ gridMassNorm w := Real.sqrt_nonneg _

def gridPlaneVector (x : Point d) : H :=
  ∑ i, ((F i:ℂ) * forwardPhase x (ξ i)) • b i

omit [CompleteSpace H] in
theorem gridPlaneVector_continuous : Continuous (gridPlaneVector b ξ F) := by
  unfold gridPlaneVector
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_const.mul (continuous_forwardPhase (ξ i))).smul continuous_const)

omit [CompleteSpace H] in
theorem gridPlaneVector_inner (x : Point d) (i : ι) :
    ⟪b i,gridPlaneVector b ξ F x⟫_ℂ = (F i:ℂ) * forwardPhase x (ξ i) := by
  classical
  simp [gridPlaneVector,inner_sum,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]

omit [CompleteSpace H] in
theorem gridPlaneVector_norm (x : Point d) : ‖gridPlaneVector b ξ F x‖ = gridMassNorm F := by
  rw [← Real.sqrt_sq (norm_nonneg (gridPlaneVector b ξ F x)),← b.sum_sq_norm_inner_right]
  simp only [gridPlaneVector_inner,norm_mul,norm_forwardPhase,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,gridMassNorm]

def gridPlaneKernel (a : Point d → ℂ) (x : Point d) :=
  InnerProductSpace.rankOne ℂ (a x • gridPlaneVector b ξ F x) (gridPlaneVector b ξ G x)

omit [CompleteSpace H] in
theorem gridPlaneKernel_entry (a : Point d → ℂ) (x : Point d) (i j : ι) :
    gridEntry b (gridPlaneKernel b ξ F G a x) i j =
      (F i:ℂ) * (forwardPhase x (ξ i-ξ j) * a x) * (G j:ℂ) := by
  rw [gridPlaneKernel,gridEntry,InnerProductSpace.rankOne_apply,inner_smul_right,inner_smul_right,
    ← inner_conj_symm (gridPlaneVector b ξ G x) (b j),gridPlaneVector_inner,gridPlaneVector_inner,
    map_mul,Complex.conj_ofReal,forwardPhase_conj,← inversePhase_mul_forwardPhase]
  ring

theorem gridPlaneKernel_integrable {a : Point d → ℂ} (ha : Integrable a) :
    Integrable (gridPlaneKernel b ξ F G a) := by
  have hm : AEStronglyMeasurable (fun x => a x • gridPlaneVector b ξ F x) volume :=
    ha.aestronglyMeasurable.smul (gridPlaneVector_continuous b ξ F).aestronglyMeasurable
  have hn := (gridPlaneVector_continuous b ξ G).aestronglyMeasurable (μ:=volume)
  have h : Integrable (fun x => ‖a x • gridPlaneVector b ξ F x‖ * ‖gridPlaneVector b ξ G x‖) := by
    simp only [norm_smul,gridPlaneVector_norm]
    exact (ha.norm.mul_const _).mul_const _
  unfold gridPlaneKernel
  simpa only [TraceOperator.rankOne_operator] using!
    TraceOperator.integrable_operator (TraceOperator.integrable_rankOne hm hn h)

end HighDimensionalNeumannPolya

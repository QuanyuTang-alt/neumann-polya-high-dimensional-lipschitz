module

public import HighDimensionalNeumannPolya.QuadratureNormalization
public import HighDimensionalNeumannPolya.BandIntegral

/-! Single and double sums with normalized quadrature weights. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter Metric
open scoped Topology
variable {A : Set (Point d)}
namespace Quadrature
variable (Q : Quadrature A)
variable (C : GridSource d)

def single (f : Point d → ℝ) :=
  ∑ i, ((Q.grid C).w i)^2 * f (Q.ξ i)

def double (f : Point d → Point d → ℝ) :=
  ∑ j, ∑ i, ((Q.grid C).w i)^2 * ((Q.grid C).w j)^2 * f (Q.ξ i) (Q.ξ j)

theorem single_eq (f : Point d → ℝ) : Q.single C f = Q.factor C * Q.sum f := by
  simp only [single,sum,Finset.mul_sum,grid_weight,mul_assoc]

theorem double_eq (f : Point d → Point d → ℝ) :
    Q.double C f = Q.factor C ^ 2 * Q.square.sum (fun z => f z.1 z.2) := by
  rw [double,Q.square_sum,Finset.sum_comm]
  simp only [Finset.mul_sum,grid_weight]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mass_sq (u : Q.ι → ℝ) (f : Point d → ℝ) (he : ∀ i, u i = f (Q.ξ i)) :
    ((Q.grid C).mass u)^2 = Q.single C (fun x => f x^2) := by
  rw [GridBand.mass,gridMassNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.mul_apply,he,mul_pow,mul_comm]

end Quadrature

variable {R : ℕ → Quadrature A}

theorem Fine.single (h : Fine R) (C : GridSource d) {f : Point d → ℝ} (hf : Continuous f) :
    Tendsto (fun n => (R n).single C f) atTop (𝓝 (∫ x in A, f x)) := by
  simp_rw [Quadrature.single_eq]
  simpa only [one_mul] using (h.factor C).mul
    (Quadrature.tendsto_sum f (R:=R) h hf.continuousOn)

theorem Fine.double (h : Fine R) (C : GridSource d)
    {f : Point d → Point d → ℝ} (hf : Continuous (Function.uncurry f)) :
    Tendsto (fun n => (R n).double C f) atTop
      (𝓝 (∫ z in A ×ˢ A, f z.1 z.2 ∂volume.prod volume)) := by
  simp_rw [Quadrature.double_eq]
  simpa only [one_pow,one_mul] using! ((h.factor C).pow 2).mul
    (Quadrature.tendsto_sum _ (R:=fun n => (R n).square) h hf.continuousOn)

end HighDimensionalNeumannPolya

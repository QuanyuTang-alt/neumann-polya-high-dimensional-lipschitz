module

public import HighDimensionalNeumannPolya.GridKernel
public import HighDimensionalNeumannPolya.HeatDirectionalMultiplier

/-! Right difference quotients for modulations of sampled kernels. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : OrthonormalBasis ι ℂ H)

omit [CompleteSpace H] in
theorem gridEntry_tendsto {α : Type} {l : Filter α}
    {A : α → H →L[ℂ] H} {B : H →L[ℂ] H}
    (h : ∀ i j, Tendsto (fun t => gridEntry b (A t) i j) l (𝓝 (gridEntry b B i j))) :
    Tendsto A l (𝓝 B) := by
  have he (C : H →L[ℂ] H) : gridKernel b (gridEntry b C) = C :=
    gridEntry_ext b (gridKernel_entry b _)
  have ht : Tendsto (fun t => gridKernel b (gridEntry b (A t))) l
      (𝓝 (gridKernel b (gridEntry b B))) :=
    tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ fun j _ =>
      (h i j).smul tendsto_const_nhds)
  simpa only [he] using ht

theorem traceNorm_continuous [FiniteDimensional ℂ H] :
    Continuous (fun A : H →L[ℂ] H => traceNorm A) :=
  (finiteMatrixTraceOperatorContinuous (H:=H)).continuous.norm

theorem translationPhase_slope (e ξ : Point d) :
    Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ) * (translationPhase (t • e) ξ - 1))
      (𝓝[>] 0) (𝓝 (Complex.I * (⟪e,physicalMomentum ξ⟫_ℝ:ℂ))) := by
  let a := Complex.I * (⟪e,physicalMomentum ξ⟫_ℝ:ℂ)
  have he (t : ℝ) : translationPhase (t • e) ξ = Complex.exp ((t:ℂ)*a) := by
    simp only [translationPhase,Real.fourierChar_apply,physicalMomentum,
      real_inner_smul_left,real_inner_smul_right,a]
    congr 1
    push_cast
    ring
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)*a)) a 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const a).cexp
  simp_rw [he]
  simpa only [zero_add,Complex.ofReal_zero,zero_mul,Complex.exp_zero,Complex.real_smul] using
    hd.tendsto_slope_zero_right

theorem gridMomentum_sub (e ξ η : Point d) :
    ⟪e,physicalMomentum (ξ-η)⟫_ℝ = ⟪e,physicalMomentum ξ⟫_ℝ - ⟪e,physicalMomentum η⟫_ℝ := by
  rw [physicalMomentum,smul_sub,inner_sub_right]
  rfl

end HighDimensionalNeumannPolya

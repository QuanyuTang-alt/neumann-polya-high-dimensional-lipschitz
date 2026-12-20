module

public import HighDimensionalNeumannPolya.TraceSymbol
public import HighDimensionalNeumannPolya.GridBracketFourier

/-! Only one fixed transition profile is needed in the symbol estimates. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace HighDimensionalNeumannPolya

def complexTransition (x : ℝ) : ℂ := Real.smoothTransition x

theorem complexTransition_smooth : ContDiff ℝ ∞ complexTransition :=
  Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

def transitionSlope : SchwartzMap ℝ ℂ :=
  (deriv_hasCompactSupport_of_constant_sides (f:=complexTransition) 0 1 0 1
    (fun x hx => by rw [complexTransition,Real.smoothTransition.zero_of_nonpos hx,Complex.ofReal_zero])
    (fun x hx => by rw [complexTransition,Real.smoothTransition.one_of_one_le hx,Complex.ofReal_one])).toSchwartzMap
      (contDiff_infty_iff_deriv.mp complexTransition_smooth).2

def transitionFourierCost := ∫ u, ‖angularFourierWeight transitionSlope u‖
theorem transitionFourierCost_nonneg : 0 ≤ transitionFourierCost :=
  integral_nonneg fun _ => norm_nonneg _

variable {H ι : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {b : OrthonormalBasis ι ℂ H}
  {D S : ℝ} {n : ℕ} {P : H →L[ℂ] H} {x : ι → ℝ}

theorem TraceSymbol.transition (h : TraceSymbol D n S P (basisDiag b x))
    (hD : transitionFourierCost ≤ D) :
    TraceSymbol D (n+1) S P (basisDiag b (fun i => Real.smoothTransition (x i))) := by
  have ht := gridBracket_fourier b P x (ψ:=Real.smoothTransition) (g:=transitionSlope)
    (fun t => ((contDiff_infty_iff_deriv.mp complexTransition_smooth).1 t).hasDerivAt)
  have hk := PowerCap.of_le h.op.base transitionFourierCost_nonneg hD
  constructor
  · refine ((PowerCap.unit h.op.base zero_le_one).raise (Nat.zero_le _)).mono (norm_nonneg _) ?_
    exact basisDiag_norm b zero_le_one (fun i => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _)
  · exact ((hk.left h.comm).mono (traceNorm_nonneg _) ht).raise (by omega)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem basisDiag_le_norm (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) (i : ι) :
    |x i| ≤ ‖basisDiag b x‖ := by
  have ht := (basisDiag b x).le_opNorm (b i)
  rwa [basisDiag_apply,norm_smul,b.norm_eq_one,Complex.norm_real,Real.norm_eq_abs,mul_one,mul_one] at ht

end HighDimensionalNeumannPolya

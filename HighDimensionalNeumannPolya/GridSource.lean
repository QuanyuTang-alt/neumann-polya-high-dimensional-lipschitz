module

public import HighDimensionalNeumannPolya.GridBand
public import HighDimensionalNeumannPolya.SpatialCutoffOperators

/-! The three spatial coefficients and their small-volume bounds. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ComplexConjugate
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

structure GridSource (d : ℕ) where
  Ω : Opens (Point d)
  fin : volume (Ω : Set (Point d)) < ∞
  L : ℝ
  nonneg : 0 ≤ L
  f : Point d → ℝ
  cut : SpatialCutoffAdmissible Ω L (normalizedHeatLoss Ω fin (1/4)) f

def sourceConstant (L : ℝ) := (2 + L^2 + L) * L + 8

namespace GridSource
variable {d : ℕ} (D : GridSource d)

def S := surfaceVolume D.Ω D.fin
def price := sourceConstant D.L * D.S
def p := (spatialCutoffPositionSymbol D.cut).symbol
def q := (spatialCutoffQ0Symbol D.cut D.nonneg).symbol
def r (i : Fin d) := (spatialCutoffQ1Symbol D.cut D.nonneg i).symbol
def plateau := plateauIndicator D.Ω (1/4)

theorem S_nonneg : 0 ≤ D.S := surfaceVolume_nonneg _ _
theorem price_nonneg : 0 ≤ D.price := by
  have := D.nonneg
  exact mul_nonneg (by unfold sourceConstant; positivity) D.S_nonneg

theorem int_p : Integrable D.p := spatialCutoffPositionSymbol_integrable D.cut D.fin
theorem int_q : Integrable D.q :=
  (spatialCutoffCoefficientSymbols_integrable D.cut D.nonneg D.fin).2.1
theorem int_r (i : Fin d) : Integrable (D.r i) :=
  (spatialCutoffCoefficientSymbols_integrable D.cut D.nonneg D.fin).2.2 i
theorem int_plateau : Integrable D.plateau := integrable_plateauIndicator D.Ω D.fin _

theorem p_real (x : Point d) : conj (D.p x) = D.p x := by
  by_cases h : x ∈ (D.Ω : Set (Point d)) <;> simp [p,spatialCutoffPositionSymbol,h]
theorem q_real (x : Point d) : conj (D.q x) = D.q x := Complex.conj_ofReal _
theorem r_real (i : Fin d) (x : Point d) : conj (D.r i x) = D.r i x := Complex.conj_ofReal _

theorem p_error (x : Point d) : ‖D.p x - positionIndicator D.Ω x‖ =
    |spatialCutoffError D.Ω D.f x| := by
  by_cases h : x ∈ (D.Ω : Set (Point d))
  · simp only [p,spatialCutoffPositionSymbol,positionIndicator,spatialCutoffError,
      indicator_of_mem h,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  · simp [p,spatialCutoffPositionSymbol,positionIndicator,spatialCutoffError,h]

theorem costs :
    (∫ x, ‖D.p x - positionIndicator D.Ω x‖) +
      (∫ x, ‖D.q x‖) + (∫ x, ‖spatialCutoffQ1 D.Ω D.f x‖) + 8*D.S ≤ D.price := by
  have h := (D.cut.coefficients_integrable_and_small D.fin D.nonneg).2.2.2.2
  have hn := integral_nonneg (μ:=volume) (fun x => sq_nonneg (spatialCutoffError D.Ω D.f x))
  have he : domainVolume (D.Ω : Set (Point d)) * normalizedHeatLoss D.Ω D.fin (1/4) ≤ D.S := by
    rcases eq_or_ne (domainVolume (D.Ω : Set (Point d))) 0 with h₀|h₀
    · rw [h₀,zero_mul]; exact D.S_nonneg
    exact le_of_eq (mul_div_cancel₀ _ h₀)
  have hl := D.nonneg
  have hq (x : Point d) : ‖D.q x‖ = spatialCutoffQ0 D.Ω D.f x := by
    rw [q,spatialCutoffQ0Symbol,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (D.cut.coefficient_bounds D.nonneg x).2.1]
  simp_rw [p_error,hq]
  unfold price sourceConstant
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ (2+D.L^2+D.L)*D.L by positivity)
  linarith only [h,hn,ht]

end GridSource
end HighDimensionalNeumannPolya

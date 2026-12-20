module

public import HighDimensionalNeumannPolya.HeatVectorTranslation

/-! Comparison of heat pairings with the heat content of one set,
for a bounded family of scalar or vector densities. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter ProbabilityTheory
open scoped Topology
variable {ι : Type} [Fintype ι] {S : Opens (Point d)} {s : ℝ≥0}
  {q : ι → BoundedSymbol (Point d)} {M : ℝ}

structure HeatDensityFamily (S : Opens (Point d)) (M : ℝ)
    (q : ι → BoundedSymbol (Point d)) : Prop where
  int : ∀ i, Integrable (q i).symbol
  size : ∀ x, (∑ i, ‖(q i).symbol x‖^2) ≤ (M * realIndicator S x)^2

def densitySpectrum (q : ι → BoundedSymbol (Point d)) (v : Point d) :=
  ∑ i, ‖𝓕 (q i).symbol v‖ ^ 2

theorem densitySpectrum_nonneg (q : ι → BoundedSymbol (Point d)) (v : Point d) :
    0 ≤ densitySpectrum q v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

namespace HeatDensityFamily
variable (h : HeatDensityFamily S M q)

def signal (i : ι) : FreeL2 d :=
  (integrableBoundedSymbol_memLp _ (h.int i)).toLp (q i).symbol

theorem signal_ae (i : ι) : h.signal i =ᵐ[volume] (q i).symbol :=
  (integrableBoundedSymbol_memLp _ (h.int i)).coeFn_toLp

theorem signal_int (i : ι) : Integrable (h.signal i : Point d → ℂ) :=
  (h.int i).congr (h.signal_ae i).symm

theorem translatedPair_le (hM : 0 ≤ M) (hs : volume (S : Set (Point d)) < ∞) (y : Point d) :
    ∑ i, translatedPair (h.signal i) y ≤ M^2 * translatedPair (domainIndicator S hs) y := by
  have hh := Averages.sum_all (fun i => translatedPair_eq _ (h.signal_ae i) y)
  have ht := (translatedPair_eq _ (domainIndicator_coeFn S hs) y).const_mul (M^2)
  apply hh.le_of_le ht
  intro x
  have hn (z : Point d) : 0 ≤ M * realIndicator S z :=
    mul_nonneg hM (indicator_nonneg (fun _ _ => zero_le_one) z)
  refine (vector_pair_le (a:=fun i => (q i).symbol (x+y)) (b:=fun i => (q i).symbol x)
    (hn (x+y)) (hn x) (h.size _) (h.size _)).trans_eq ?_
  simp only [RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem pairing_le (hM : 0 ≤ M) (hs : volume (S : Set (Point d)) < ∞) (s : ℝ≥0) :
    ∑ i, heatPairing s (h.signal i) ≤ M^2 * heatPairing s (domainIndicator S hs) := by
  have hh := Averages.sum_all (fun i => translatedPair_mean _ (h.signal_int i) s)
  have ht := (translatedPair_mean _ (integrable_domainIndicator S hs) s).const_mul (M^2)
  exact hh.le_of_le ht (fun z => h.translatedPair_le hM hs _)

theorem spectrum_average (s : ℝ≥0) :
    Averages volume (fun v => heatSymbol s v * densitySpectrum q v)
      (∑ i, heatPairing s (h.signal i)) := by
  have hi (i : ι) : Averages volume (fun v => heatSymbol s v * ‖𝓕 (q i).symbol v‖^2)
      (heatPairing s (h.signal i)) := by
    have he : (𝓕 (h.signal i) : FreeL2 d) =ᵐ[volume] 𝓕 (q i).symbol :=
      (fourierL2_ae_eq_integral _ (h.signal_int i)).trans
        (Eventually.of_forall fun v => Real.fourier_congr_ae (h.signal_ae i) v)
    apply (Averages.mk (heatWeighted_integrable s (𝓕 (h.signal i))) rfl).congr
    filter_upwards [he] with v hv
    rw [hv]
  simp only [densitySpectrum,Finset.mul_sum]
  exact Averages.sum_all hi

include h in
theorem spectrum_cont : Continuous (densitySpectrum q) :=
  continuous_finsetSum _ fun i _ => (continuous_fourierIntegral (h.int i)).norm.pow 2

end HeatDensityFamily
end HighDimensionalNeumannPolya

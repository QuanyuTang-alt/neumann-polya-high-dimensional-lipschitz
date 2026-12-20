module

public import HighDimensionalNeumannPolya.SharpVarianceTrace
public import HighDimensionalNeumannPolya.SharpVarianceKernel
public import HighDimensionalNeumannPolya.SharpVarianceScale

/-!
Section 14, the variance identity and the sharp lower bound. The
dimension threshold in the counting problem is not used in these results.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

/-- The variance at the unregularized shell. -/
def sharpVariance (Ω : Opens (Point d)) : ℝ :=
  (operatorTrace (sharpC Ω * (sharpX d - sharpC Ω))).re

theorem sharpVariance_eq_hs (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    sharpVariance Ω =
      (hilbertSchmidtSq (positionComplement Ω * (sharpX d * positionProjection Ω))).toReal := by
  rw [sharpVariance, operatorTrace_sharp_variance_eq_hs Ω hfinite, Complex.ofReal_re]

theorem sharpVariance_eq_integral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) :
    sharpVariance Ω = domainVolume (Ω : Set (Point d)) *
      ((∫ ξ, positiveShell d 0 ξ ^ 2) - ∫ v, positiveShellOverlap v ∂indicatorSpectrum Ω hfinite) := by
  have hc := sharpC_isTraceClass Ω hfinite
  have hx : IsTraceClass (sharpC Ω * sharpX d) := hc.comp_right _
  have hs : IsTraceClass (sharpC Ω * sharpC Ω) := hc.comp_right _
  rw [sharpVariance, mul_sub, operatorTrace_sub hx hs,
    operatorTrace_sharpC_mul_sharpX Ω hfinite, operatorTrace_sharpC_square Ω hfinite hpos,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, mul_sub]

theorem sharpVariance_gain (hd : 0 < d) (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) :
    varianceFactor ((d : ℝ) / 2) * relativeHeatMass Ω hfinite ≤ sharpVariance Ω := by
  rw [sharpVariance_eq_integral Ω hfinite hpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (integral_positiveShellOverlap_loss hd Ω hfinite hpos) (domainVolume_pos hpos hfinite).le)
  rw [relativeHeatMass, integral_positiveShell_sq hd]
  exact le_of_eq (by ring)

namespace NormalizedDomain

variable (X : NormalizedDomain)

def variance : ℝ := sharpVariance X.Ω.domain

theorem variance_eq : X.variance =
    (operatorTrace (sharpZ X.Ω.domain)).re - varianceFactor X.p * X.W := by
  rw [variance, sharpVariance, ← operatorTrace_sharp_variance _ X.Ω.volume_lt_top,
    Complex.sub_re, Complex.ofReal_re, integral_positiveShell_sq X.dim_pos, X.W_eq]
  unfold p LipschitzDomain.vol
  ring

theorem variance_gain : varianceFactor X.p * X.B ≤ X.variance := by
  rw [X.B_eq]
  exact sharpVariance_gain X.dim_pos X.Ω.domain X.Ω.volume_lt_top X.Ω.volume_pos

theorem variance_pos : 0 < X.variance :=
  lt_of_lt_of_le (mul_pos (varianceFactor_pos X.p_pos) X.B_pos) X.variance_gain

theorem sharpZ_trace_gain :
    varianceFactor X.p * (X.W + X.B) ≤ (operatorTrace (sharpZ X.Ω.domain)).re := by
  rw [mul_add, add_comm, ← le_sub_iff_add_le, ← X.variance_eq]
  exact X.variance_gain

theorem eventually_variance_div_gt {ι : Type*} {l : Filter ι} {Y : ι → NormalizedDomain}
    (hd : Tendsto (fun i => (Y i).d) l atTop) {b : ℝ} (hb : b < 2) :
    ∀ᶠ i in l, b < (Y i).variance / (Y i).B := by
  filter_upwards [(tendsto_varianceFactor.comp (tendsto_p hd)).eventually
      (lt_mem_nhds hb)] with i hi
  exact lt_of_lt_of_le hi ((le_div_iff₀ (Y i).B_pos).mpr (Y i).variance_gain)

end NormalizedDomain

end HighDimensionalNeumannPolya

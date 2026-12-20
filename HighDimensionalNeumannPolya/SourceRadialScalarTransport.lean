module

public import HighDimensionalNeumannPolya.SourceRadialTransportTraceBounds
public import HighDimensionalNeumannPolya.ScalarExponentialTransport

/-!
Quantitative radial transport for genuine relative source traces.
For each fixed word, damping, and bounded shift interval, the
derivative error and integrated transport error are O(B / d),
uniformly in every finite positive volume open set.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem scalarRadialDerivativeError {d : ℕ} {v V CR CE B : ℝ} {R R' E : ℂ}
    (hd : 0 < (d : ℝ)) (hdV : 4 * V ≤ (d : ℝ)) (hV : 0 ≤ V)
    (hv : |v| ≤ V) (hR : ‖R‖ ≤ CR * B) (hE : ‖E‖ ≤ CE * B)
    (hid : (2 * (↑((d : ℝ) / 2 + v) : ℂ)) * (R' - R) = E - (2 * (v : ℂ)) * R) :
    ‖R' - R‖ ≤ (2 * (CE + 2 * V * CR) / (d : ℝ)) * B := by
  have hvlo : -V ≤ v := (abs_le.mp hv).1
  have hcoef : (d : ℝ) / 2 ≤ 2 * ((d : ℝ) / 2 + v) := by
    linarith only [hdV, hvlo]
  have hpos : 0 ≤ 2 * ((d : ℝ) / 2 + v) := by linarith only [hd, hcoef]
  have hc : ‖(2 * (↑((d : ℝ) / 2 + v) : ℂ))‖ =
      2 * ((d : ℝ) / 2 + v) := by
    rw [show (2 * (↑((d : ℝ) / 2 + v) : ℂ)) =
      ((2 * ((d : ℝ) / 2 + v) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpos]
  have hn := congrArg norm hid
  rw [norm_mul, hc] at hn
  have hp : |v| * ‖R‖ ≤ V * (CR * B) :=
    mul_le_mul hv hR (norm_nonneg _) hV
  have he : ‖E - (2 * (v : ℂ)) * R‖ ≤ (CE + 2 * V * CR) * B := by
    calc
      ‖E - (2 * (v : ℂ)) * R‖ ≤ ‖E‖ + ‖(2 * (v : ℂ)) * R‖ := norm_sub_le _ _
      _ = ‖E‖ + 2 * (|v| * ‖R‖) := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        norm_num
      _ ≤ CE * B + 2 * (V * (CR * B)) :=
        add_le_add hE (mul_le_mul_of_nonneg_left hp (by norm_num))
      _ = (CE + 2 * V * CR) * B := by ring
  have hs : ((d : ℝ) / 2) * ‖R' - R‖ ≤ (CE + 2 * V * CR) * B :=
    (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans (hn ▸ he)
  have hfinal : ‖R' - R‖ ≤ (2 * ((CE + 2 * V * CR) * B)) / (d : ℝ) :=
    (le_div_iff₀ hd).mpr (by nlinarith only [hs])
  convert hfinal using 1
  ring

def sourceRadialTransportShell (V : ℝ) (as : List SourceRadialLetter) : ℝ :=
  V + (radialEndpointRadius (sourceRadialTransportProfileList as) : ℝ) +
    ((radialEndpointCutoff (sourceRadialTransportProfileList as)).radius : ℝ)

theorem sourceRadialTransportShell_nonneg {V : ℝ} (hV : 0 ≤ V)
    (as : List SourceRadialLetter) : 0 ≤ sourceRadialTransportShell V as := by
  unfold sourceRadialTransportShell
  positivity

theorem sourceRadialTransportShell_profiles {V v : ℝ} (hv : |v| ≤ V)
    (as : List SourceRadialLetter) :
    (∀ u ∈ sourceRadialTransportProfileList as,
      v + u.radius ≤ sourceRadialTransportShell V as) ∧
      v + (radialEndpointCutoff (sourceRadialTransportProfileList as)).radius ≤
        sourceRadialTransportShell V as := by
  have htop : v ≤ V := (abs_le.mp hv).2
  unfold sourceRadialTransportShell
  constructor
  · intro u hu
    have hr : (u.radius : ℝ) ≤ radialEndpointRadius (sourceRadialTransportProfileList as) :=
      by exact_mod_cast le_radialEndpointRadius _ u hu
    have hc := (radialEndpointCutoff (sourceRadialTransportProfileList as)).radius.coe_nonneg
    linarith only [htop, hr, hc]
  · have hr := (radialEndpointRadius (sourceRadialTransportProfileList as)).coe_nonneg
    linarith only [htop, hr]

def sourceRadialDerivativeErrorConstant (V : ℝ) (τ : ℝ≥0)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) : ℝ :=
  2 * (|sourceRadialTransportTraceBudget (sourceRadialTransportShell V (a :: as)) τ a as| +
    2 * V * |sourceRadialRelativeTraceBudget (sourceRadialTransportShell V (a :: as)) τ
      (sourceRadialTransportProfileList (a :: as)) (a :: as)|)

theorem sourceRadialDerivativeErrorConstant_nonneg {V : ℝ} (hV : 0 ≤ V)
    (τ : ℝ≥0) (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    0 ≤ sourceRadialDerivativeErrorConstant V τ a as := by
  unfold sourceRadialDerivativeErrorConstant
  positivity

theorem uniform_sourceRadialDerivativeError {V : ℝ} (hV : 0 ≤ V)
    (τ : ℝ≥0) (hτ : 0 < τ) (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ v : ℝ, |v| ≤ V →
          ‖sourceRadialRelativeShiftTrace Ω v τ hτ a b as -
            sourceRadialRelativeTrace Ω v τ hτ a b as‖ ≤
              (sourceRadialDerivativeErrorConstant V τ a (b :: as) / (d : ℝ)) *
                relativeHeatMass Ω hfinite := by
  let T := sourceRadialTransportShell V (a :: b :: as)
  let us := sourceRadialTransportProfileList (a :: b :: as)
  have hT : 0 ≤ T := sourceRadialTransportShell_nonneg hV _
  obtain ⟨DR, hDR⟩ := uniform_sourceRadialRelativeTrace hT
  obtain ⟨DE, hDE⟩ := uniform_sourceRadialTransportCorrection hT
  obtain ⟨DV, hDV⟩ := exists_nat_ge (4 * V)
  refine ⟨max DR (max DE (max DV 4)), ?_, ?_⟩
  · exact (le_max_right DV 4).trans ((le_max_right DE (max DV 4)).trans
      (le_max_right DR (max DE (max DV 4))))
  intro d hd Ω hfinite hpos v hv
  have hd4 : 4 ≤ d :=
    (le_max_right DV 4).trans ((le_max_right DE (max DV 4)).trans
      ((le_max_right DR (max DE (max DV 4))).trans hd))
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdd : (DV : ℝ) ≤ d := by
    exact_mod_cast (le_max_left DV 4).trans ((le_max_right DE (max DV 4)).trans
      ((le_max_right DR (max DE (max DV 4))).trans hd))
  have hdV : 4 * V ≤ (d : ℝ) := hDV.trans hdd
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have he := sourceRadialTransportShell_profiles hv (a :: b :: as)
  have hm (q : SourceRadialLetter) (hq : q ∈ a :: b :: as) :=
    sourceRadialTransportProfileList_mem (a :: b :: as) q hq
  have hr := hDR d ((le_max_left DR (max DE (max DV 4))).trans hd)
    Ω hfinite hpos T hT le_rfl v us a b as (fun q hq => (hm q hq).1) he.1 he.2 τ hτ
  have hc := hDE d ((le_max_left DE (max DV 4)).trans
    ((le_max_right DR (max DE (max DV 4))).trans hd))
    Ω hfinite hpos T hT le_rfl v a b as he.1 he.2 τ hτ
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB)
  have hc' := hc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB)
  have ha := (hm a List.mem_cons_self).1
  have hs (q : SourceRadialLetter) (hq : q ∈ b :: as) :=
    (hm q (List.mem_cons_of_mem a hq)).2.1
  have hid := sourceRadialRelative_derivative_error_identity Ω hfinite hτ a b as
    (he.1 _ ha) (fun q hq => he.1 _ (hs q hq))
  exact scalarRadialDerivativeError hdp hdV hV hv hr' hc' hid

theorem uniform_sourceRadialScalarTransport {V : ℝ} (hV : 0 ≤ V)
    (τ : ℝ≥0) (hτ : 0 < τ) (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ v : ℝ, |v| ≤ V →
          ‖sourceRadialRelativeTrace Ω v τ hτ a b as -
            (Real.exp v : ℂ) * sourceRadialRelativeTrace Ω 0 τ hτ a b as‖ ≤
              ((Real.exp V ^ 2 * V * sourceRadialDerivativeErrorConstant V τ a (b :: as)) /
                (d : ℝ)) * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD4, hD⟩ := uniform_sourceRadialDerivativeError hV τ hτ a b as
  refine ⟨D, hD4, ?_⟩
  intro d hd Ω hfinite hpos v hv
  have hd4 := hD4.trans hd
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd4
  have hconst := sourceRadialDerivativeErrorConstant_nonneg hV τ a (b :: as)
  have h := scalarExponentialTransport hV
    (mul_nonneg (div_nonneg hconst hdp.le) hB)
    (fun s _ => hasDerivAt_sourceRadialRelativeTrace Ω hfinite s hτ a b as)
    (fun s hs => hD d hd Ω hfinite hpos s (abs_le.mpr hs)) hv
  convert h using 1
  ring

theorem uniform_sourceRadialScalarTransport_smallError {V : ℝ} (hV : 0 ≤ V)
    (τ : ℝ≥0) (hτ : 0 < τ) (a b : SourceRadialLetter) (as : List SourceRadialLetter)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ v : ℝ, |v| ≤ V →
          ‖sourceRadialRelativeTrace Ω v τ hτ a b as -
            (Real.exp v : ℂ) * sourceRadialRelativeTrace Ω 0 τ hτ a b as‖ ≤
              ε * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD4, hD⟩ := uniform_sourceRadialScalarTransport hV τ hτ a b as
  let C := Real.exp V ^ 2 * V * sourceRadialDerivativeErrorConstant V τ a (b :: as)
  obtain ⟨Dε, hDε⟩ := exists_nat_ge (C / ε)
  refine ⟨max D Dε, ?_⟩
  intro d hd Ω hfinite hpos v hv
  have hdD := (le_max_left D Dε).trans hd
  have hd4 := hD4.trans hdD
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdε : (Dε : ℝ) ≤ d := by exact_mod_cast (le_max_right D Dε).trans hd
  have hC : C / (d : ℝ) ≤ ε := by
    have hc : C ≤ (d : ℝ) * ε := (div_le_iff₀ hε).mp (hDε.trans hdε)
    exact (div_le_iff₀ hdp).mpr (by linarith only [hc])
  exact (hD d hdD Ω hfinite hpos v hv).trans
    (mul_le_mul_of_nonneg_right hC (relativeHeatMass_nonneg Ω hfinite hpos hd4))

end HighDimensionalNeumannPolya

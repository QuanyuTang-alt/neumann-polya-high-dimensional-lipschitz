module

public import HighDimensionalNeumannPolya.FrozenRetainedCoefficients

/-!
Uniform radial commutator control after freezing the four nonradial
coordinates. The scalar value and C1 budgets remain fixed before every
Gaussian variable, dimension, domain and approximation.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Polynomial NNReal ENNReal InnerProductSpace ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem RetainedFrameCoefficient.frozenOriginalSymbol_cutoff (s : RetainedFrameCoefficient)
    (ε : ℝ≥0) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) (r y : Point d)
    (us : List CompactRadialProfile) (hs : s.radial ∈ us) (ξ : Point d) :
    ((radialEndpointCutoff us).symbol 0).symbol ξ *
      (s.frozenOriginalSymbol ε ha hδ t r y).symbol ξ =
        (s.frozenOriginalSymbol ε ha hδ t r y).symbol ξ :=
  frozenCompactScalarSymbol_radialEndpointCutoff ε t r y s.radial s.angular s.parameter
    _ _ _ _ us hs ξ

theorem RetainedFrameCoefficient.frozenApproximationSymbol_cutoff (s : RetainedFrameCoefficient)
    (ε : ℝ≥0) (t : ℝ) (r y : Point d) (q w : ℝ[X])
    (us : List CompactRadialProfile) (hs : s.radial ∈ us) (ξ : Point d) :
    ((radialEndpointCutoff us).symbol 0).symbol ξ *
      (s.frozenApproximationSymbol ε t r y q w).symbol ξ =
        (s.frozenApproximationSymbol ε t r y q w).symbol ξ :=
  frozenCompactScalarSymbol_radialEndpointCutoff ε t r y s.radial s.angular s.parameter
    _ _ _ _ us hs ξ

theorem contDiff_frozenScalarCoordinates (ε : ℝ≥0) (t : ℝ) (r y : Point d) :
    ContDiff ℝ ∞ (frozenScalarCoordinates ε t r y) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_id
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

def frozenScalarHeatConstant (H : ℝ) : ℝ :=
  radialCommutatorHeatConstant 1 1 H

theorem frozenScalarHeatConstant_nonneg (H : ℝ) : 0 ≤ frozenScalarHeatConstant H :=
  radialCommutatorHeatConstant_nonneg 1 1 H

theorem frozenCompactScalarSymbol_norm_le (ε : ℝ≥0) (t : ℝ)
    (r y : Point d) (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) {M : ℝ} (hv : ∀ v, |F v| ≤ M) (ξ : Point d) :
    ‖(frozenCompactScalarSymbol ε t r y F hF hc).symbol ξ‖ ≤ M := by
  change ‖(F _ : ℂ)‖ ≤ M
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hv _

theorem frozenCompactScalarSymbol_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (ε : ℝ≥0) (t : ℝ) (r y : Point d)
    (F : (Fin 5 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (M : ℝ≥0) (hv : ∀ v, |F v| ≤ M) (hD : ∀ v, ‖fderiv ℝ F v‖ ≤ M)
    {H : ℝ} (hH : 0 ≤ H) (hs : ∀ v, v 0 < -H → F v = 0)
    (hp : 2 * |H| ≤ (d : ℝ) / 2) :
    IsHilbertSchmidt (positionCommutator Ω (frozenCompactScalarSymbol ε t r y F hF hc)) ∧
      hilbertSchmidtNorm (positionCommutator Ω (frozenCompactScalarSymbol ε t r y F hF hc)) ≤
        M * Real.sqrt (frozenScalarHeatConstant H) *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let u : ℝ → ℝ := fun s => F (frozenScalarCoordinates ε t r y s)
  have hu : ContDiff ℝ 1 u := hF.comp ((contDiff_frozenScalarCoordinates ε t r y).of_le
    (by norm_num))
  have hvu : ∀ s, |u s| ≤ M := fun s => hv _
  have hDu : ∀ s, |deriv u s| ≤ M := fun s =>
    frozenScalarApproximation_deriv_le ε t r y s
      (hF.differentiable (by norm_num) _) M.coe_nonneg (hD _)
  have hsu : ∀ s, s < -H → u s = 0 := fun s h => hs _ h
  let m := radialWeightSymbol (d := d) u hu.continuous.measurable M hvu 0
  have he : m.operator volume =
      (frozenCompactScalarSymbol ε t r y F hF hc).operator volume :=
    BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)
  have hcomm : positionCommutator Ω m =
      positionCommutator Ω (frozenCompactScalarSymbol ε t r y F hF hc) := by
    unfold positionCommutator
    rw [he]
  have hb := radialWeightSymbol_commutator_heat_le (v := 0) (t := H) (T := H)
    Ω hfinite hpos hd hu M M hvu hDu
    hsu (by simpa only [zero_add] using (le_refl H)) hH le_rfl hp
  have hheat : hilbertSchmidtSq (positionCommutator Ω m) ≤
      ENNReal.ofReal ((M : ℝ) ^ 2 * frozenScalarHeatConstant H *
        relativeHeatMass Ω hfinite) := by
    apply hb.trans_eq
    congr 1
    dsimp only [frozenScalarHeatConstant, radialCommutatorHeatConstant,
      supportedPolynomialMassBound]
    simp only [NNReal.coe_one]
    ring
  rw [hcomm] at hheat
  have hK := frozenScalarHeatConstant_nonneg H
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨hheat.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt (mul_nonneg M.coe_nonneg (Real.sqrt_nonneg _))
  have h := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (sq_nonneg (M : ℝ)) hK) hB) hheat
  simpa only [mul_pow, Real.sq_sqrt hK, mul_assoc] using h

theorem retainedFrozenCoefficient_uniform_control {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (s : RetainedFrameCoefficient) :
    ∃ M : ℝ≥0, ∃ d₀ : ℕ, ∀ η : ℝ≥0, η ≤ 1 → ∀ q w : ℝ[X],
      retainedCoefficientC1Error a δ s.radiusParameter s.powers
        s.radial s.angular s.parameter q w η →
      ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞),
      0 < volume (Ω : Set (Point d)) → ∀ ε : ℝ≥0, ∀ t : ℝ, ∀ r y : Point d,
      let f := s.frozenOriginalSymbol ε ha hδ t r y
      let g := s.frozenApproximationSymbol ε t r y q w
      (∀ ξ, ‖f.symbol ξ‖ ≤ M ∧ ‖g.symbol ξ‖ ≤ M ∧ ‖g.symbol ξ - f.symbol ξ‖ ≤ η) ∧
      (IsHilbertSchmidt (positionCommutator Ω f) ∧
        hilbertSchmidtNorm (positionCommutator Ω f) ≤
          M * Real.sqrt (frozenScalarHeatConstant s.radial.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) ∧
      (IsHilbertSchmidt (positionCommutator Ω g) ∧
        hilbertSchmidtNorm (positionCommutator Ω g) ≤
          M * Real.sqrt (frozenScalarHeatConstant s.radial.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) ∧
      (IsHilbertSchmidt (positionCommutator Ω (boundedSymbolSub g f)) ∧
        hilbertSchmidtNorm (positionCommutator Ω (boundedSymbolSub g f)) ≤
          η * Real.sqrt (frozenScalarHeatConstant s.radial.radius) *
            Real.sqrt (relativeHeatMass Ω hfinite)) := by
  let F := envelopedRetainedScalarProduct (separatedScalarEnvelope s.radial s.angular s.parameter)
    (retainedNumeratorProfile a s.radiusParameter s.powers)
      (inversePowerExtension δ s.powers.powers.j)
  have hF : ContDiff ℝ 1 F := (contDiff_envelopedRetainedScalarProduct
    (contDiff_separatedScalarEnvelope s.radial s.angular s.parameter)
    (contDiff_retainedNumeratorProfile ha s.radiusParameter s.powers)
    (contDiff_inversePowerExtension hδ _)).of_le (by norm_num)
  have hcF : HasCompactSupport F := hasCompactSupport_envelopedRetainedScalarProduct
    (hasCompactSupport_separatedScalarEnvelope s.radial s.angular s.parameter) _ _
  let M : ℝ≥0 := compactScalarC1Bound F hF hcF + 1
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * (s.radial.radius : ℝ))
  refine ⟨M, max 4 n, ?_⟩
  intro η hη1 q w hqw d hd Ω hfinite hpos ε t r y
  let G := envelopedRetainedScalarProduct (separatedScalarEnvelope s.radial s.angular s.parameter)
    q.eval w.eval
  have hG : ContDiff ℝ 1 G := (contDiff_envelopedRetainedScalarProduct
    (contDiff_separatedScalarEnvelope s.radial s.angular s.parameter)
    (q.contDiff_aeval ∞) (w.contDiff_aeval ∞)).of_le (by norm_num)
  have hcG : HasCompactSupport G := hasCompactSupport_envelopedRetainedScalarProduct
    (hasCompactSupport_separatedScalarEnvelope s.radial s.angular s.parameter) _ _
  have hvF : ∀ v, |F v| ≤ M := fun v =>
    (compactScalar_value_le_C1Bound F hF hcF v).trans
      (by change _ ≤ (compactScalarC1Bound F hF hcF : ℝ) + 1; linarith)
  have hDF : ∀ v, ‖fderiv ℝ F v‖ ≤ M := fun v =>
    (compactScalar_derivative_le_C1Bound F hF hcF v).trans
      (by change _ ≤ (compactScalarC1Bound F hF hcF : ℝ) + 1; linarith)
  have hbG := compactScalar_C1_approximation_bounds F hF hcF hG
    (by exact_mod_cast hη1 : (η : ℝ) ≤ 1) (fun v => (hqw v).1) (fun v => (hqw v).2)
  let D := fun v => G v - F v
  have hD : ContDiff ℝ 1 D := hG.sub hF
  have hcD : HasCompactSupport D := hcG.sub hcF
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdn : (n : ℝ) ≤ d := by exact_mod_cast (le_max_right _ _).trans hd
  have hp : 2 * |(s.radial.radius : ℝ)| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg s.radial.radius.coe_nonneg]
    linarith only [hn, hdn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ
    refine ⟨frozenCompactScalarSymbol_norm_le ε t r y F hF hcF hvF ξ,
      frozenCompactScalarSymbol_norm_le ε t r y G hG hcG (fun v => (hbG v).1) ξ, ?_⟩
    change ‖(G _ : ℂ) - (F _ : ℂ)‖ ≤ η
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hqw _).1
  · exact frozenCompactScalarSymbol_commutator_control Ω hfinite hpos hd4 ε t r y F hF hcF
      M hvF hDF s.radial.radius.coe_nonneg
      (envelopedRetainedScalarProduct_zero_below s.radial s.angular s.parameter _ _) hp
  · exact frozenCompactScalarSymbol_commutator_control Ω hfinite hpos hd4 ε t r y G hG hcG
      M (fun v => (hbG v).1) (fun v => (hbG v).2) s.radial.radius.coe_nonneg
      (envelopedRetainedScalarProduct_zero_below s.radial s.angular s.parameter _ _) hp
  · have hsD : ∀ v, v 0 < -(s.radial.radius : ℝ) → D v = 0 := by
      intro v hv
      dsimp only [D, G, F]
      rw [envelopedRetainedScalarProduct_zero_below s.radial s.angular s.parameter _ _ v hv,
        envelopedRetainedScalarProduct_zero_below s.radial s.angular s.parameter _ _ v hv, sub_self]
    have h := frozenCompactScalarSymbol_commutator_control Ω hfinite hpos hd4 ε t r y D hD hcD
      η (fun v => (hqw v).1) (fun v => (hqw v).2) s.radial.radius.coe_nonneg hsD hp
    have he := BoundedSymbol.operator_eq_of_symbol_eq
      (boundedSymbolSub (s.frozenApproximationSymbol ε t r y q w)
        (s.frozenOriginalSymbol ε ha hδ t r y)) volume
      (frozenCompactScalarSymbol ε t r y D hD hcD)
      (fun _ => (Complex.ofReal_sub _ _).symm)
    unfold positionCommutator at h ⊢
    rw [he]
    exact h

end HighDimensionalNeumannPolya

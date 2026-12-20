module

public import HighDimensionalNeumannPolya.MidpointTraceHeat

/-!
Relative heat and high-tail bounds for the actual inside double term,
including the compression error. No trace-size hypotheses are assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def insideDoubleMainHeatConstant (n : ℕ) : ℝ :=
  midpointConstant (n + 1) * Real.exp 1 * midpointHeatConstant 1

def insideDoubleErrorHeatConstant (C : ℝ) : ℝ :=
  Real.sqrt (shellNumeratorCommutatorHeatConstant C) *
    Real.sqrt (midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2)

theorem shellInsideDoubleMain_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₀ : g 0 = 0)
    (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖operatorTrace ((shellTestSymbol g hg b hb h hk t).operator volume *
      positionProjection Ω *
        weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t)‖ ≤
      b * insideDoubleMainHeatConstant 0 * relativeHeatMass Ω hfinite := by
  apply operatorTrace_multiplier_position_double_heat_of_localization Ω hfinite hpos hd _
    (shellTestSymbol_norm_sq_integrable hg hg₀ b hb h hk t) h hk hroot b.coe_nonneg 0 ht ht1
  intro ξ η
  simpa only [shellTestSymbol, pow_zero, mul_one] using hb _

theorem shellInsideDoubleMain_highTail_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {T : ℝ} (hT : 0 < T) (hzero : ∀ y, y < T → g y = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖operatorTrace ((shellTestSymbol g hg b hb h hk t).operator volume *
      positionProjection Ω *
        weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t)‖ ≤
      ((b : ℝ) / T) * insideDoubleMainHeatConstant 2 * relativeHeatMass Ω hfinite := by
  apply operatorTrace_multiplier_position_double_heat_of_localization Ω hfinite hpos hd _
    (shellTestSymbol_norm_sq_integrable hg (hzero 0 hT) b hb h hk t) h hk hroot
    (div_nonneg b.coe_nonneg hT.le) 2 ht ht1
  intro ξ η
  have he : 1 + max (shellX d t η) 0 + max (shellX d t ξ) 0 =
      1 + max (shellX d t ξ) 0 + max (shellX d t η) 0 := by ring
  simpa only [he] using shellTestSymbol_highTail_norm_le hg b hb h hk hT hzero t η ξ

theorem shellInsideDoubleLinearTerm_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₀ : g 0 = 0)
    (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideDoubleLinearTerm Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideDoubleLinearTerm Ω g hg b hb h hk t)‖ ≤
      (b * insideDoubleMainHeatConstant 0 + L * insideDoubleErrorHeatConstant C) *
        relativeHeatMass Ω hfinite := by
  obtain ⟨hclass, he⟩ := shellInsideDoubleLinearTerm_trace_reduction Ω hfinite hpos hd
    hg hg₀ b hb h hk hroot ht ht1
  have hm := shellInsideDoubleMain_heat_le Ω hfinite hpos hd hg hg₀ b hb h hk hroot ht ht1
  have heB := (shellInsideDoubleCompressionError_heat_le Ω hfinite hpos hd hg b hb
    hL hLip h hk hroot ht ht1).2
  refine ⟨hclass, ?_⟩
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add hm heB)).trans_eq (by
    unfold insideDoubleErrorHeatConstant
    ring)

theorem shellInsideDoubleLinearTerm_highTail_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {T : ℝ} (hT : 0 < T) (hzero : ∀ y, y < T → g y = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideDoubleLinearTerm Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideDoubleLinearTerm Ω g hg b hb h hk t)‖ ≤
      (((b : ℝ) / T) * insideDoubleMainHeatConstant 2 +
        L * insideDoubleErrorHeatConstant C) * relativeHeatMass Ω hfinite := by
  obtain ⟨hclass, he⟩ := shellInsideDoubleLinearTerm_trace_reduction Ω hfinite hpos hd
    hg (hzero 0 hT) b hb h hk hroot ht ht1
  have hm := shellInsideDoubleMain_highTail_heat_le Ω hfinite hpos hd hg b hb h hk hroot
    hT hzero ht ht1
  have heB := (shellInsideDoubleCompressionError_heat_le Ω hfinite hpos hd hg b hb
    hL hLip h hk hroot ht ht1).2
  refine ⟨hclass, ?_⟩
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add hm heB)).trans_eq (by
    unfold insideDoubleErrorHeatConstant
    ring)

theorem shellInsideLinearTerm_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₀ : g 0 = 0)
    (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (positionProjection Ω * (shellTestSymbol g hg b hb h hk t).operator volume *
      positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t * positionProjection Ω) ∧
    ‖operatorTrace (positionProjection Ω * (shellTestSymbol g hg b hb h hk t).operator volume *
      positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t * positionProjection Ω)‖ ≤
      (b * (insideFirstThreeHeatConstant C 0 + insideDoubleMainHeatConstant 0) +
        L * insideDoubleErrorHeatConstant C) * relativeHeatMass Ω hfinite := by
  obtain ⟨h₁, hb₁⟩ := shellInsideFirstThreeTerm_heat_le Ω hfinite hpos hd hg b hb h hk ht ht1
  obtain ⟨h₂, hb₂⟩ := shellInsideDoubleLinearTerm_heat_le Ω hfinite hpos hd hg hg₀ b hb
    hL hLip h hk hroot ht ht1
  rw [shellInsideLinear_decomposition Ω hg b hb h hk t]
  refine ⟨h₁.add h₂, ?_⟩
  rw [operatorTrace_add h₁ h₂]
  exact ((norm_add_le _ _).trans (add_le_add hb₁ hb₂)).trans_eq (by ring)

theorem shellInsideLinearTerm_highTail_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x)
    {T : ℝ} (hT : 0 < T) (hzero : ∀ y, y < T → g y = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (positionProjection Ω * (shellTestSymbol g hg b hb h hk t).operator volume *
      positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t * positionProjection Ω) ∧
    ‖operatorTrace (positionProjection Ω * (shellTestSymbol g hg b hb h hk t).operator volume *
      positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t * positionProjection Ω)‖ ≤
      (((b : ℝ) / T) * (insideFirstThreeHeatConstant C 2 + insideDoubleMainHeatConstant 2) +
        L * insideDoubleErrorHeatConstant C) * relativeHeatMass Ω hfinite := by
  obtain ⟨h₁, hb₁⟩ := shellInsideFirstThreeTerm_highTail_heat_le Ω hfinite hpos hd hg b hb
    h hk hT hzero ht ht1
  obtain ⟨h₂, hb₂⟩ := shellInsideDoubleLinearTerm_highTail_heat_le Ω hfinite hpos hd hg b hb
    hL hLip h hk hroot hT hzero ht ht1
  rw [shellInsideLinear_decomposition Ω hg b hb h hk t]
  refine ⟨h₁.add h₂, ?_⟩
  rw [operatorTrace_add h₁ h₂]
  exact ((norm_add_le _ _).trans (add_le_add hb₁ hb₂)).trans_eq (by ring)

theorem smoothInsideLinearTerm_trace_heat_le {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0) :
    ∃ b L : ℝ≥0, ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
      (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
      0 < volume (Ω : Set (Point d)) →
      ∀ (k : ℝ → ℝ) (C : ℝ) (h : HasEdgeBounds k C 0) (hk : Measurable k),
      (∀ x, |k x| ≤ Real.sqrt x) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        IsTraceClass (smoothInsideLinearTerm Ω f h hk t) ∧
        ‖operatorTrace (smoothInsideLinearTerm Ω f h hk t)‖ ≤
          (b * (insideFirstThreeHeatConstant C 0 + insideDoubleMainHeatConstant 0) +
            L * insideDoubleErrorHeatConstant C) * relativeHeatMass Ω hfinite := by
  obtain ⟨b, L, hb, hLip⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  refine ⟨b, L, ?_⟩
  intro d hd Ω hfinite hpos k C h hk hroot t ht ht1
  rw [smoothInsideLinearTerm, shellTestSymbol_cfc
    (contDiff_infty_iff_deriv.mp hf).2.continuous b hb]
  exact shellInsideLinearTerm_heat_le Ω hfinite hpos hd
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable hf' b hb
    L.coe_nonneg hLip h hk hroot ht ht1

end HighDimensionalNeumannPolya

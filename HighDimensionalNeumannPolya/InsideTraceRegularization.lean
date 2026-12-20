module

public import HighDimensionalNeumannPolya.InsideDoubleRegularization

/-!
Uniform relative regularization of the full inside linear trace.
Every component is the actual term of the manuscript perturbation.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem edgeInsideLinearProduct_isTraceClass
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (l f : EdgeKind) :
    IsTraceClass (edgeInsideLinearProduct Ω g hg b hb h hk t l f) := by
  have hl : IsHilbertSchmidt
      (edgeShellMultiplier h hk t l * positionProjection Ω -
        positionProjection Ω * edgeShellMultiplier h hk t l) :=
    (edgeCommutator_heat_le Ω hfinite hpos hd h hk l ht ht1).trans_lt ENNReal.ofReal_lt_top
  have hr : IsHilbertSchmidt
      (edgeShellMultiplier h hk t f * positionProjection Ω -
        positionProjection Ω * edgeShellMultiplier h hk t f) :=
    (edgeCommutator_heat_le Ω hfinite hpos hd h hk f ht ht1).trans_lt ENNReal.ofReal_lt_top
  exact insideLinearProduct_isTraceClass (positionProjection_idempotent Ω)
    (hl.comp_left _) (by simpa only [mul_one] using hr)

theorem shellInsideFirstThreeTerm_trace_eq
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    operatorTrace (shellInsideFirstThreeTerm Ω g hg b hb h hk t) =
      -operatorTrace (edgeInsideLinearProduct Ω g hg b hb h hk t .defect .root) -
        operatorTrace (edgeInsideLinearProduct Ω g hg b hb h hk t .root .xroot) +
          operatorTrace (shellInsideRootProduct Ω g hg b hb h hk t) := by
  have h₁ := edgeInsideLinearProduct_isTraceClass Ω hfinite hpos hd hg b hb h hk ht ht1
    .defect .root
  have h₂ := edgeInsideLinearProduct_isTraceClass Ω hfinite hpos hd hg b hb h hk ht ht1
    .root .xroot
  have h₃ := (shellInsideRootProduct_heat_le Ω hfinite hpos hd hg b hb h hk ht ht1).1
  change operatorTrace (-edgeInsideLinearProduct Ω g hg b hb h hk t .defect .root -
    edgeInsideLinearProduct Ω g hg b hb h hk t .root .xroot +
      shellInsideRootProduct Ω g hg b hb h hk t) = _
  rw [operatorTrace_add (h₁.neg.sub h₂) h₃,
    operatorTrace_sub_of_isTraceClass h₁.neg h₂, operatorTrace_neg_of_isTraceClass h₁]

theorem complex_three_trace_difference_le (a a' b b' c c' : ℂ) :
    ‖(-a' - b' + c') - (-a - b + c)‖ ≤ ‖a' - a‖ + ‖b' - b‖ + ‖c' - c‖ := by
  rw [show (-a' - b' + c') - (-a - b + c) = -(a' - a) - (b' - b) + (c' - c) by abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (by rw [norm_neg])) le_rfl)

theorem shellInsideFirstThreeTerm_uniform_relative_convergence
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {β : ℝ} (hβ : 0 < β) (hzero : ∀ y, y ≤ β → g y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (shellInsideFirstThreeTerm Ω g hg b hb (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t) -
            operatorTrace (shellInsideFirstThreeTerm Ω g hg b hb sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t)‖ ≤ ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨δ₁, hδ₁, hconv₁⟩ := edgeInsideLinearProduct_uniform_relative_convergence hg b hb
    hβ hzero .defect .root (ε / 3) hη
  obtain ⟨δ₂, hδ₂, hconv₂⟩ := edgeInsideLinearProduct_uniform_relative_convergence hg b hb
    hβ hzero .root .xroot (ε / 3) hη
  obtain ⟨δ₃, hδ₃, hconv₃⟩ := shellInsideRootProduct_uniform_relative_convergence hg b hb
    hβ hzero (ε / 3) hη
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have h₁ := hconv₁ d hd Ω hfinite hpos t ht ht1 a ha (lt_min_iff.mp haδ).1
  have h₂ := hconv₂ d hd Ω hfinite hpos t ht ht1 a ha
    (lt_min_iff.mp (lt_min_iff.mp haδ).2).1
  have h₃ := hconv₃ d hd Ω hfinite hpos t ht ht1 a ha
    (lt_min_iff.mp (lt_min_iff.mp haδ).2).2
  rw [shellInsideFirstThreeTerm_trace_eq Ω hfinite hpos hd hg b hb
      (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable ht ht1,
    shellInsideFirstThreeTerm_trace_eq Ω hfinite hpos hd hg b hb
      sharpRoot_edgeBounds Real.continuous_sqrt.measurable ht ht1]
  exact (complex_three_trace_difference_le _ _ _ _ _ _).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))

theorem shellInsideLinearTerm_uniform_relative_convergence
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {L β : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|)
    (hβ : 0 < β) (hzero : ∀ y, y ≤ β → g y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (positionProjection Ω *
              (shellTestSymbol g hg b hb (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t).operator volume *
              positionProjection Ω * wholeSpacePerturbation Ω .inside (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t * positionProjection Ω) -
            operatorTrace (positionProjection Ω *
              (shellTestSymbol g hg b hb sharpRoot_edgeBounds Real.continuous_sqrt.measurable t).operator
                volume * positionProjection Ω * wholeSpacePerturbation Ω .inside sharpRoot_edgeBounds
                  Real.continuous_sqrt.measurable t * positionProjection Ω)‖ ≤
              ε * relativeHeatMass Ω hfinite := by
  intro ε hε
  have hη : 0 < ε / 2 := by positivity
  obtain ⟨δ₁, hδ₁, hconv₁⟩ := shellInsideFirstThreeTerm_uniform_relative_convergence hg b hb
    hβ hzero (ε / 2) hη
  obtain ⟨δ₂, hδ₂, hconv₂⟩ := shellInsideDoubleLinearTerm_uniform_relative_convergence hg b hb
    hL hLip hβ hzero (ε / 2) hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have h₁ := hconv₁ d hd Ω hfinite hpos t ht ht1 a ha (lt_min_iff.mp haδ).1
  have h₂ := hconv₂ d hd Ω hfinite hpos t ht ht1 a ha (lt_min_iff.mp haδ).2
  have hc₁ := (shellInsideFirstThreeTerm_heat_le Ω hfinite hpos hd hg b hb
    (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable ht ht1).1
  have hc₀ := (shellInsideFirstThreeTerm_heat_le Ω hfinite hpos hd hg b hb
    sharpRoot_edgeBounds Real.continuous_sqrt.measurable ht ht1).1
  have hd₁ := (shellInsideDoubleLinearTerm_heat_le Ω hfinite hpos hd hg (hzero 0 hβ.le) b hb
    hL hLip (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable
    (regularizedRoot_abs_le_sqrt a) ht ht1).1
  have hd₀ := (shellInsideDoubleLinearTerm_heat_le Ω hfinite hpos hd hg (hzero 0 hβ.le) b hb
    hL hLip sharpRoot_edgeBounds Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt ht ht1).1
  rw [shellInsideLinear_decomposition, shellInsideLinear_decomposition,
    operatorTrace_add hc₁ hd₁, operatorTrace_add hc₀ hd₀]
  rw [show ∀ a b c d : ℂ, (a + b) - (c + d) = (a - c) + (b - d) by intros; abel]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem smoothInsideLinearTerm_uniform_relative_convergence {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    {β : ℝ} (hβ : 0 < β) (hzero : ∀ y, y ≤ β → deriv f y = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal)),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          ‖operatorTrace (smoothInsideLinearTerm Ω f (regularizedRoot_edgeBounds ha)
              (FrozenTrial.cutoffRoot_continuous a).measurable t) -
            operatorTrace (smoothInsideLinearTerm Ω f sharpRoot_edgeBounds
              Real.continuous_sqrt.measurable t)‖ ≤ ε * relativeHeatMass Ω hfinite := by
  obtain ⟨b, L, hb, hLip⟩ := smoothDerivative_bounded_lipschitz hf hcomp
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := shellInsideLinearTerm_uniform_relative_convergence
    (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable b hb L.coe_nonneg hLip hβ hzero ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  simp only [smoothInsideLinearTerm, shellTestSymbol_cfc
    (contDiff_infty_iff_deriv.mp hf).2.continuous b hb]
  exact hconv d hd Ω hfinite hpos t ht ht1 a ha haδ

end HighDimensionalNeumannPolya

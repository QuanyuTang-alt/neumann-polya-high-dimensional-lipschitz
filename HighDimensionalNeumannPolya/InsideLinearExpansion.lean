module

public import HighDimensionalNeumannPolya.InsideLinearHeat

/-!
The first three inside factors are exactly the first three terms of the
actual compressed perturbation. The only remaining inside contribution
is the weighted double commutator.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

omit [CompleteSpace H] [SeparableSpace H] in
theorem projection_inside_linear_decomposition
    (P F b k c h L : H →L[ℂ] H) (hP : P * P = P) :
    P * F * P * (-b * (k * P - P * k) - k * (c * P - P * c) +
      k * (h * P - P * h) * P * k + L) * P =
      -insideLinearProduct P F b k 1 - insideLinearProduct P F k c 1 +
        insideLinearProduct P F k h (k * P) + P * F * P * L * P := by
  simp only [insideLinearProduct]
  have hPP (X : H →L[ℂ] H) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  noncomm_ring
  simp only [hP, hPP]
  abel

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def shellInsideFirstThreeTerm (Ω : Opens (Point d))
    (g : ℝ → ℂ) (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  -shellInsideLinearProduct Ω g hg b hb h hk (h.profiles .defect)
    (by unfold edgeProfile; fun_prop) h hk t -
      shellInsideLinearProduct Ω g hg b hb h hk h hk (h.profiles .xroot)
        (by unfold edgeProfile; fun_prop) t +
          shellInsideRootProduct Ω g hg b hb h hk t

def shellInsideDoubleLinearTerm (Ω : Opens (Point d))
    (g : ℝ → ℂ) (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  positionProjection Ω * (shellTestSymbol g hg b hb h hk t).operator volume *
    positionProjection Ω * channelRootDoubleCommutator Ω .inside h hk t *
      positionProjection Ω

theorem shellInsideLinear_decomposition (Ω : Opens (Point d))
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    positionProjection Ω * (shellTestSymbol g hg b hb h hk t).operator volume *
      positionProjection Ω * wholeSpacePerturbation Ω .inside h hk t *
        positionProjection Ω =
      shellInsideFirstThreeTerm Ω g hg b hb h hk t +
        shellInsideDoubleLinearTerm Ω g hg b hb h hk t := by
  rw [wholeSpacePerturbation_decomposition]
  have he := projection_inside_linear_decomposition (positionProjection Ω)
    ((shellTestSymbol g hg b hb h hk t).operator volume)
    (edgeShellMultiplier h hk t .defect) (edgeShellMultiplier h hk t .root)
    (edgeShellMultiplier h hk t .xroot) (edgeShellMultiplier h hk t .square)
    (channelRootDoubleCommutator Ω .inside h hk t) (positionProjection_idempotent Ω)
  simpa only [shellInsideFirstThreeTerm, shellInsideDoubleLinearTerm,
    shellInsideLinearProduct, shellInsideRootProduct, channelCommutator_inside,
    positionCommutator, ← ContinuousLinearMap.mul_def, shellProfileMultiplier,
    edgeShellMultiplier, edgeProfile, edgeProfileConstant, edgeProfileDegree,
    channelProjection] using he

theorem smoothInsideLinearTerm_decomposition (Ω : Opens (Point d)) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (b : ℝ≥0) (hb : ∀ y, ‖deriv f y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    smoothInsideLinearTerm Ω f h hk t =
      shellInsideFirstThreeTerm Ω (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable
        b hb h hk t +
      shellInsideDoubleLinearTerm Ω (deriv f) (contDiff_infty_iff_deriv.mp hf).2.continuous.measurable
        b hb h hk t := by
  rw [smoothInsideLinearTerm,
    shellTestSymbol_cfc (contDiff_infty_iff_deriv.mp hf).2.continuous b hb]
  exact shellInsideLinear_decomposition Ω _ b hb h hk t

def insideFirstThreeHeatConstant (C : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (weightedEdgeHeatConstant (edgeProfileConstant C .defect) 2 n * Real.exp 1) *
      Real.sqrt (weightedEdgeHeatConstant C 0 0 * Real.exp 1) +
    Real.sqrt (weightedEdgeHeatConstant C 0 n * Real.exp 1) *
      Real.sqrt (weightedEdgeHeatConstant (edgeProfileConstant C .xroot) 1 0 * Real.exp 1) +
    Real.sqrt (weightedEdgeHeatConstant C 0 n * Real.exp 1) *
      Real.sqrt (C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 *
        Real.exp 1)

theorem shellInsideFirstThreeTerm_heat_of_localization
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {S : ℝ} (hS : 0 ≤ S) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hloc : ∀ ξ η : Point d, ‖(shellTestSymbol g hg b hb h hk t).symbol ξ‖ ^ 2 ≤
      S ^ 2 * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ (2 * n)) :
    IsTraceClass (shellInsideFirstThreeTerm Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideFirstThreeTerm Ω g hg b hb h hk t)‖ ≤
      S * insideFirstThreeHeatConstant C n * relativeHeatMass Ω hfinite := by
  have h₁ := shellInsideLinearProduct_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    (h.profiles .defect) (by unfold edgeProfile; fun_prop) h hk hS n ht ht1 hloc
  have h₂ := shellInsideLinearProduct_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    h hk (h.profiles .xroot) (by unfold edgeProfile; fun_prop) hS n ht ht1 hloc
  have h₃ := shellInsideRootProduct_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    hS n ht ht1 hloc
  refine ⟨(h₁.1.neg.sub h₂.1).add h₃.1, ?_⟩
  let A : TraceOperator (FreeL2 d) (FreeL2 d) := ⟨_, h₁.1⟩
  let B : TraceOperator (FreeL2 d) (FreeL2 d) := ⟨_, h₂.1⟩
  let D : TraceOperator (FreeL2 d) (FreeL2 d) := ⟨_, h₃.1⟩
  change ‖TraceOperator.trace (-A - B + D)‖ ≤ _
  rw [map_add, map_sub, map_neg]
  apply ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (by rw [norm_neg])) le_rfl)).trans
  apply (add_le_add (add_le_add h₁.2 h₂.2) h₃.2).trans_eq
  unfold insideFirstThreeHeatConstant
  simp only [edgeProfileDegree]
  ring

theorem shellInsideFirstThreeTerm_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideFirstThreeTerm Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideFirstThreeTerm Ω g hg b hb h hk t)‖ ≤
      b * insideFirstThreeHeatConstant C 0 * relativeHeatMass Ω hfinite := by
  apply shellInsideFirstThreeTerm_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    b.coe_nonneg 0 ht ht1
  intro ξ η
  simpa only [shellTestSymbol, Nat.mul_zero, pow_zero, mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) (hb _) 2

theorem shellInsideFirstThreeTerm_highTail_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < (⊤ : ENNReal))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {g : ℝ → ℂ} (hg : Measurable g) (b : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ b)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    {T : ℝ} (hT : 0 < T) (hzero : ∀ y, y < T → g y = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTraceClass (shellInsideFirstThreeTerm Ω g hg b hb h hk t) ∧
    ‖operatorTrace (shellInsideFirstThreeTerm Ω g hg b hb h hk t)‖ ≤
      ((b : ℝ) / T) * insideFirstThreeHeatConstant C 2 * relativeHeatMass Ω hfinite := by
  apply shellInsideFirstThreeTerm_heat_of_localization Ω hfinite hpos hd hg b hb h hk
    (div_nonneg b.coe_nonneg hT.le) 2 ht ht1
  intro ξ η
  simpa only [mul_pow, ← pow_mul] using
    pow_le_pow_left₀ (norm_nonneg _)
      (shellTestSymbol_highTail_norm_le hg b hb h hk hT hzero t ξ η) 2

end HighDimensionalNeumannPolya

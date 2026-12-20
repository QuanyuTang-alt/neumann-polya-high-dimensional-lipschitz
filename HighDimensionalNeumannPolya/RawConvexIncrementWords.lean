module

public import HighDimensionalNeumannPolya.RawConvexSmoothTraceDerivative
public import HighDimensionalNeumannPolya.MarkedOpenProjectionWords

/-!
Actual raw increment prefixes. The index type records a positive
increment power, preserved by every exact merge. The open word bound
retains its exponential gain and has no radius-dependent dimension
threshold.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

abbrev RawIncrementPowers := {z : ConvexRetainedPowers // 0 < z.p}

def rawIncrementPowers (w : FixedProductPowers) : RawIncrementPowers :=
  ⟨⟨w, 0, 1⟩, by norm_num⟩

def RawIncrementPowers.advance (z : RawIncrementPowers) (u : FixedProductPowers) :
    RawIncrementPowers := ⟨z.val.advance u, z.property⟩

def rawIncrementCommutatorSquareConstant (a : ℝ) (ha : 0 < a)
    (z : RawIncrementPowers) : ℝ :=
  (6 + 4 / tailHeatDeficit 1) *
    supportedPolynomialMassBound 0 (rawConvexProfileDegree z.val + 1)
      (2 * rawConvexEnvelopeConstant a ha z.val * highXMarkConstant 0 0) 0

theorem rawIncrementCommutatorSquareConstant_nonneg {a : ℝ} (ha : 0 < a)
    (z : RawIncrementPowers) : 0 ≤ rawIncrementCommutatorSquareConstant a ha z :=
  mul_nonneg (add_nonneg (by norm_num)
    (div_nonneg (by norm_num) (tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)).le))
    (supportedPolynomialMassBound_nonneg 0 _ _ _)

def rawIncrementCommutatorConstant (a : ℝ) (ha : 0 < a) (z : RawIncrementPowers) : ℝ :=
  Real.sqrt (rawIncrementCommutatorSquareConstant a ha z)

def rawWordProductBudget (R : ℝ) : List FixedProductPowers → ℝ
  | [] => 1
  | u :: us => rawCoefficientNormBound (2 * R) u * rawWordProductBudget R us

def rawPrefixHilbertSchmidtBudget (R : ℝ) (C : RawIncrementPowers → ℝ) :
    RawIncrementPowers → List FixedProductPowers → ℝ
  | _, [] => 0
  | z, u :: us => C z * rawCoefficientNormBound (2 * R) u * rawWordProductBudget R us +
      rawPrefixHilbertSchmidtBudget R C (z.advance u) us

def rawPrefixTraceBudget (a : ℝ) (ha : 0 < a) (R : ℝ) (C : RawIncrementPowers → ℝ) :
    RawIncrementPowers → List FixedProductPowers → ℝ
  | _, [] => 0
  | z, u :: us => C z * rawCoefficientCommutatorBound a ha u * rawWordProductBudget R us +
      rawPrefixTraceBudget a ha R C (z.advance u) us

def rawIncrementOpenBudget (a : ℝ) (ha : 0 < a) (R : ℝ) (z : RawIncrementPowers)
    (us : List FixedProductPowers) (v : FixedProductPowers) : ℝ :=
  let C := rawIncrementCommutatorConstant a ha
  (rawPrefixHilbertSchmidtBudget R C z us + C (us.foldl RawIncrementPowers.advance z) +
    C z * rawWordProductBudget R us) * rawCoefficientNormBound (2 * R) v +
    C ((us.foldl RawIncrementPowers.advance z).advance v)

theorem cutoffPolynomial_rawWordProduct (us : List FixedProductPowers) :
    CutoffPolynomialBound (fun R => rawWordProductBudget R us) := by
  induction us with
  | nil => exact CutoffPolynomialBound.const 1
  | cons u us ih => exact (cutoffPolynomial_rawCoefficientNormBound u).double.mul ih

theorem cutoffPolynomial_rawPrefixHilbertSchmidt (C : RawIncrementPowers → ℝ)
    (z : RawIncrementPowers) (us : List FixedProductPowers) :
    CutoffPolynomialBound (fun R => rawPrefixHilbertSchmidtBudget R C z us) := by
  induction us generalizing z with
  | nil => exact CutoffPolynomialBound.const 0
  | cons u us ih =>
    exact (((CutoffPolynomialBound.const (C z)).mul
      (cutoffPolynomial_rawCoefficientNormBound u).double).mul
        (cutoffPolynomial_rawWordProduct us)).add (ih (z.advance u))

theorem cutoffPolynomial_rawPrefixTrace (a : ℝ) (ha : 0 < a)
    (C : RawIncrementPowers → ℝ) (z : RawIncrementPowers) (us : List FixedProductPowers) :
    CutoffPolynomialBound (fun R => rawPrefixTraceBudget a ha R C z us) := by
  induction us generalizing z with
  | nil => exact CutoffPolynomialBound.const 0
  | cons u us ih =>
    exact (((CutoffPolynomialBound.const (C z)).mul
      (CutoffPolynomialBound.const (rawCoefficientCommutatorBound a ha u))).mul
        (cutoffPolynomial_rawWordProduct us)).add (ih (z.advance u))

theorem cutoffPolynomial_rawIncrementOpen (a : ℝ) (ha : 0 < a)
    (z : RawIncrementPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    CutoffPolynomialBound (fun R => rawIncrementOpenBudget a ha R z us v) := by
  let C := rawIncrementCommutatorConstant a ha
  exact ((((cutoffPolynomial_rawPrefixHilbertSchmidt C z us).add
    (CutoffPolynomialBound.const (C (us.foldl RawIncrementPowers.advance z)))).add
    ((CutoffPolynomialBound.const (C z)).mul (cutoffPolynomial_rawWordProduct us))).mul
    (cutoffPolynomial_rawCoefficientNormBound v).double).add
      (CutoffPolynomialBound.const (C ((us.foldl RawIncrementPowers.advance z).advance v)))

variable {d : ℕ}

theorem rawConvexWord_productBudget {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (us : List FixedProductPowers) :
    projectionProductBudget (us.map (rawConvexCoefficientLetter (d := d) ha hR hs hs1)) =
      rawWordProductBudget R us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, projectionProductBudget, rawConvexCoefficientLetter_bound,
      rawWordProductBudget, ih]

theorem rawConvexPrefix_budgets {a R s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (C : RawIncrementPowers → ℝ)
    (z : RawIncrementPowers) (us : List FixedProductPowers) :
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    prefixHilbertSchmidtBudget RawIncrementPowers.advance C letter z us =
      rawPrefixHilbertSchmidtBudget R C z us ∧
    prefixTraceBudget RawIncrementPowers.advance C letter z us =
      rawPrefixTraceBudget a ha R C z us := by
  induction us generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons u us ih =>
    dsimp only
    simp only [prefixHilbertSchmidtBudget, prefixTraceBudget, rawPrefixHilbertSchmidtBudget,
      rawPrefixTraceBudget, rawConvexCoefficientLetter_bound,
      rawConvexCoefficientLetter_commutatorBound, rawConvexWord_productBudget,
      rawCoefficientCommutatorBound, (ih (z.advance u)).1, (ih (z.advance u)).2]
    trivial

theorem rawIncrement_commutator_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : RawIncrementPowers) :
    let M := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
    let P := positionProjection Ω
    IsHilbertSchmidt (M * P - P * M) ∧ hilbertSchmidtNorm (M * P - P * M) ≤
      fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawIncrementCommutatorConstant a ha z *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := rawConvexSupportedSymbol_increment_commutator_heat_le Ω hfinite hpos hd
    ha hR hs hs1 z.val z.property
  change hilbertSchmidtSq (positionCommutator Ω (rawConvexSupportedSymbol ha R s z.val)) ≤
    ENNReal.ofReal (Real.exp (-fullWeightExponent 0 * (2 * (R - 1)) / 4) *
      rawIncrementCommutatorSquareConstant a ha z * relativeHeatMass Ω hfinite) at h
  rw [← fixedProductMarkGain_highX_sq] at h
  have hC := rawIncrementCommutatorSquareConstant_nonneg ha z
  have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (fixedProductMarkGain_pos 0 .highX _).le (Real.sqrt_nonneg _))
  have hn := hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (mul_nonneg (sq_nonneg _) hC) hB) h
  simpa only [rawIncrementCommutatorConstant, mul_pow, Real.sq_sqrt hC, mul_assoc,
    positionCommutator, ← ContinuousLinearMap.mul_def] using hn

theorem rawIncrement_openWord_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (z : RawIncrementPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    let P := positionProjection Ω
    let M (z : RawIncrementPowers) := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    let final := (us.foldl RawIncrementPowers.advance z).advance v
    IsHilbertSchmidt (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ∧
      hilbertSchmidtNorm (M z * projectionWord P (us.map letter) * (letter v).operator - M final * P) ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawIncrementOpenBudget a ha R z us v *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let M (z : RawIncrementPowers) := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
  let C := rawIncrementCommutatorConstant a ha
  have hm (z : RawIncrementPowers) (u : FixedProductPowers) :
      M (z.advance u) = M z * (letter u).operator := by
    dsimp only [M, RawIncrementPowers.advance]
    rw [rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
    exact (rawConvexSupportedSymbol_mul_letter ha R s z.val u).symm
  have hc := rawConvexCoefficientLetter_controlled Ω hfinite hpos hd ha hR hs hs1
  have h := projectionPrefix_open_reduction (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
    (relativeHeatMass_nonneg Ω hfinite hpos hd) (fixedProductMarkGain_pos 0 .highX _).le
    M RawIncrementPowers.advance C (fun _ => Real.sqrt_nonneg _) letter us v
    (fun z u _ => hm z u) (fun z => hm z v)
    (rawIncrement_commutator_control Ω hfinite hpos hd ha hR hs hs1)
    (fun u _ => hc u) (hc v).1 z
  have hb := (rawConvexPrefix_budgets (d := d) ha hR hs hs1 C z us).1
  dsimp only [prefixOpenHilbertSchmidtBudget, letter] at h
  simp only [hb, rawConvexWord_productBudget, rawConvexCoefficientLetter_bound] at h
  simpa only [rawIncrementOpenBudget, C] using h

theorem rawConvexIncrementOperator_selfAdjoint {a : ℝ} (ha : 0 < a) (R : ℝ)
    (z : FixedProductPowers) :
    IsSelfAdjoint (rawConvexIncrementOperator (d := d) ha R z) := by
  rw [← rawConvexIncrementOperator_symbol ha R 0 z]
  exact BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)

theorem rawIncrementOperator_openWord_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (w : FixedProductPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    let P := positionProjection Ω
    let D := rawConvexIncrementOperator (d := d) ha R w
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    IsHilbertSchmidt (D * projectionWord P (us.map letter) * (letter v).operator -
      D * projectionFreeProduct (us.map letter) * (letter v).operator * P) ∧
      hilbertSchmidtNorm (D * projectionWord P (us.map letter) * (letter v).operator -
        D * projectionFreeProduct (us.map letter) * (letter v).operator * P) ≤
          fixedProductMarkGain 0 .highX (2 * (R - 1)) *
            rawIncrementOpenBudget a ha R (rawIncrementPowers w) us v *
              Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let M (z : RawIncrementPowers) := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
  have hm (z : RawIncrementPowers) (u : FixedProductPowers) :
      M (z.advance u) = M z * (letter u).operator := by
    dsimp only [M, RawIncrementPowers.advance]
    rw [rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
    exact (rawConvexSupportedSymbol_mul_letter ha R s z.val u).symm
  have hfree := projectionPrefix_freeProduct M RawIncrementPowers.advance letter us
    (fun z u _ => hm z u) (rawIncrementPowers w)
  have h := rawIncrement_openWord_control Ω hfinite hpos hd ha hR hs hs1
    (rawIncrementPowers w) us v
  change IsHilbertSchmidt (M (rawIncrementPowers w) *
      projectionWord (positionProjection Ω) (us.map letter) * (letter v).operator -
        M ((us.foldl RawIncrementPowers.advance (rawIncrementPowers w)).advance v) *
          positionProjection Ω) ∧
    hilbertSchmidtNorm (M (rawIncrementPowers w) *
      projectionWord (positionProjection Ω) (us.map letter) * (letter v).operator -
        M ((us.foldl RawIncrementPowers.advance (rawIncrementPowers w)).advance v) *
          positionProjection Ω) ≤ _ at h
  rw [hm, ← hfree] at h
  have he : M (rawIncrementPowers w) = rawConvexIncrementOperator ha R w :=
    rawConvexIncrementOperator_symbol ha R s w
  rw [he] at h
  exact h

theorem rawIncrementOperator_freeWord_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (w : FixedProductPowers) (us : List FixedProductPowers) (v : FixedProductPowers) :
    let P := positionProjection Ω
    let D := rawConvexIncrementOperator (d := d) ha R w
    let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
    let C := D * projectionFreeProduct (us.map letter) * (letter v).operator
    let z := (us.foldl RawIncrementPowers.advance (rawIncrementPowers w)).advance v
    IsSelfAdjoint C ∧ IsHilbertSchmidt (C * P - P * C) ∧
      hilbertSchmidtNorm (C * P - P * C) ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawIncrementCommutatorConstant a ha z *
          Real.sqrt (relativeHeatMass Ω hfinite) := by
  let letter := rawConvexCoefficientLetter (d := d) ha hR hs hs1
  let M (z : RawIncrementPowers) := (rawConvexSupportedSymbol (d := d) ha R s z.val).operator volume
  have hm (z : RawIncrementPowers) (u : FixedProductPowers) :
      M (z.advance u) = M z * (letter u).operator := by
    dsimp only [M, RawIncrementPowers.advance]
    rw [rawConvexCoefficientLetter_operator, ← rawConvexCoefficientOperator_symbol]
    exact (rawConvexSupportedSymbol_mul_letter ha R s z.val u).symm
  have hfree := projectionPrefix_freeProduct M RawIncrementPowers.advance letter us
    (fun z u _ => hm z u) (rawIncrementPowers w)
  have he : rawConvexIncrementOperator (d := d) ha R w *
      projectionFreeProduct (us.map letter) * (letter v).operator =
        M ((us.foldl RawIncrementPowers.advance (rawIncrementPowers w)).advance v) := by
    rw [hm, ← hfree, show M (rawIncrementPowers w) = rawConvexIncrementOperator ha R w from
      rawConvexIncrementOperator_symbol ha R s w]
  dsimp only
  rw [he]
  exact ⟨BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _),
    rawIncrement_commutator_control Ω hfinite hpos hd ha hR hs hs1 _⟩

def rawIncrementDampedConstant (a : ℝ) (ha : 0 < a) (v w : FixedProductPowers) : ℝ :=
  Real.sqrt (rawConvexProfileSquareConstant a ha ⟨v, 0, 1⟩ ⟨w, 1, 0⟩ .damped)

theorem rawIncrementOperator_damped_control (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R s : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (v w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let D := rawConvexIncrementOperator (d := d) ha R v
    let W := rawConvexCoefficientOperator (d := d) ha R w s
    let L := D * dampedPositionOperator Ω τ hτ * W
    IsHilbertSchmidt L ∧ hilbertSchmidtNorm L ≤
      Real.sqrt (Real.exp (-fullWeightExponent 0 * R / 4)) * rawIncrementDampedConstant a ha v w *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  have h := rawConvexProfileOperator_increment_hilbertSchmidt_bound Ω hfinite hpos hd
    ha hR hs hs1 ⟨v, 0, 1⟩ ⟨w, 1, 0⟩ (by norm_num) τ hτ .damped
  dsimp only at h ⊢
  rw [rawConvexProfileOperator_damped_eq, rawConvexIncrementOperator_symbol,
    rawConvexCoefficientOperator_symbol] at h
  simpa only [rawIncrementDampedConstant, PositionKernelKind.amplitude, mul_one] using h

end HighDimensionalNeumannPolya

module

public import HighDimensionalNeumannPolya.RawRadialTraceTail
public import HighDimensionalNeumannPolya.RawConvexVariationTrace
public import HighDimensionalNeumannPolya.UntruncatedSmoothComparison

/-!
Uniform radial removal for the actual raw operator defects. The tail
constants are chosen before every dimension, domain and positive damping.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal ContDiff

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def rawRetainedReference {a : ℝ} (ha : 0 < a) (R : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w (z : FixedProductPowers) := (rawRetainedCoefficient ha R z).operator volume
  threeWeightReference (w fixedLowXRootPowers) (w fixedLowXXRootPowers)
    (w fixedLowXSquarePowers)

def rawUntruncatedReference {a : ℝ} (ha : 0 < a) : FreeL2 d →L[ℂ] FreeL2 d :=
  let w (z : FixedProductPowers) := (rawUntruncatedCoefficient ha z).operator volume
  threeWeightReference (w fixedLowXRootPowers) (w fixedLowXXRootPowers)
    (w fixedLowXSquarePowers)

theorem rawConvexReference_endpoints {a : ℝ} (ha : 0 < a) (R : ℝ) :
    rawConvexReference (d := d) ha R 0 = rawRetainedReference ha R ∧
      rawConvexReference (d := d) ha R 1 = rawRetainedReference ha (2 * R) := by
  simp only [rawConvexReference, rawConvexCoefficientOperator_zero,
    rawConvexCoefficientOperator_one, rawRetainedReference]
  exact ⟨trivial, trivial⟩

theorem rawRetainedReference_stationary {a R : ℝ} (ha : 0 < a)
    (hR : (d : ℝ) / 2 ≤ R) :
    rawRetainedReference (d := d) ha R = rawUntruncatedReference ha := by
  simp only [rawRetainedReference, rawUntruncatedReference,
    rawRetainedCoefficient_stationary ha hR]

theorem continuous_rawConvexReferenceDerivative {a : ℝ} (ha : 0 < a) (R : ℝ) :
    Continuous (fun s => (rawConvexDerivativeSymbol (d := d) ha R s).operator volume) := by
  have hW (z : FixedProductPowers) :
      Continuous (rawConvexCoefficientOperator (d := d) ha R z) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_rawConvexCoefficientOperator ha R s z).continuousAt
  have he : (fun s => (rawConvexDerivativeSymbol (d := d) ha R s).operator volume) =
      fun s => threeWeightReferenceVariation
        (rawConvexCoefficientOperator ha R fixedLowXRootPowers s)
        (rawConvexCoefficientOperator ha R fixedLowXXRootPowers s)
        (rawConvexCoefficientOperator ha R fixedLowXSquarePowers s)
        (rawConvexIncrementOperator ha R fixedLowXRootPowers)
        (rawConvexIncrementOperator ha R fixedLowXXRootPowers)
        (rawConvexIncrementOperator ha R fixedLowXSquarePowers) :=
    funext fun s => (rawConvexReferenceVariation_eq_derivativeSymbol ha R s).symm
  rw [he]
  unfold threeWeightReferenceVariation
  fun_prop

theorem continuous_rawConvexNumeratorVariation (Ω : Opens (Point d)) {a : ℝ}
    (ha : 0 < a) (R : ℝ) (τ : ℝ≥0) (hτ : 0 < τ) :
    Continuous (rawConvexNumeratorVariation Ω ha R τ hτ) := by
  have hW (z : FixedProductPowers) :
      Continuous (rawConvexCoefficientOperator (d := d) ha R z) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_rawConvexCoefficientOperator ha R s z).continuousAt
  unfold rawConvexNumeratorVariation threeWeightDampedVariation
  fun_prop

set_option maxHeartbeats 1000000 in
theorem rawRetainedDefect_increment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (τ : ℝ≥0) (hτ : 0 < τ) :
    let P := positionProjection Ω
    let D X := rawRetainedNumerator Ω ha X τ hτ - rawRetainedReference ha X * P
    IsHilbertSchmidt (D (2 * R) - D R) ∧ hilbertSchmidtNorm (D (2 * R) - D R) ≤
      rawVariationDefectConstant a ha R * Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let A := rawConvexDampedNumerator Ω ha R τ hτ
  let V := rawConvexNumeratorVariation Ω ha R τ hτ
  let b := rawConvexReference (d := d) ha R
  let v := fun s => (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      IsHilbertSchmidt (V s - v s * P) ∧
        hilbertSchmidtNorm (V s - v s * P) ≤
          rawVariationDefectConstant a ha R * Real.sqrt (relativeHeatMass Ω hfinite) :=
    rawConvexNumeratorVariation_defect_control Ω hfinite hpos hd ha hR hs.1 hs.2 τ hτ
  have hc : Continuous (fun s => V s - v s * P) :=
    (continuous_rawConvexNumeratorVariation Ω ha R τ hτ).sub
      ((continuous_rawConvexReferenceDerivative ha R).mul continuous_const)
  have h := hilbertSchmidt_unitInterval_increment hc
    (fun s _ => (hasDerivAt_rawConvexDampedNumerator Ω ha R τ hτ s).sub
      ((hasDerivAt_rawConvexReference ha R s).mul_const P))
    ((hilbertSchmidtNorm_nonneg _).trans (hbound 0 ⟨le_rfl, by norm_num⟩).2) hbound
  simp only [Pi.sub_apply] at h
  change IsHilbertSchmidt ((A 1 - b 1 * P) - (A 0 - b 0 * P)) ∧ _ at h
  dsimp only [A, b] at h
  rw [rawConvexDampedNumerator_zero, rawConvexDampedNumerator_one,
    (rawConvexReference_endpoints (d := d) ha R).1,
    (rawConvexReference_endpoints (d := d) ha R).2] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem rawRetainedCommutator_increment (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞))
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) :
    let P := positionProjection Ω
    let D X := rawRetainedReference ha X * P - P * rawRetainedReference ha X
    IsHilbertSchmidt (D (2 * R) - D R) ∧ hilbertSchmidtNorm (D (2 * R) - D R) ≤
      fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawDerivativeCommutatorConstant a ha *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
  let P := positionProjection Ω
  let b := rawConvexReference (d := d) ha R
  let v := fun s => (rawConvexDerivativeSymbol (d := d) ha R s).operator volume
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      IsHilbertSchmidt (v s * P - P * v s) ∧ hilbertSchmidtNorm (v s * P - P * v s) ≤
        fixedProductMarkGain 0 .highX (2 * (R - 1)) * rawDerivativeCommutatorConstant a ha *
          Real.sqrt (relativeHeatMass Ω hfinite) :=
    rawConvexDerivative_commutator_control Ω hfinite hpos hd ha hR hs.1 hs.2
  have hc := continuous_rawConvexReferenceDerivative (d := d) ha R
  have h := hilbertSchmidt_unitInterval_increment
    ((hc.mul continuous_const).sub (continuous_const.mul hc))
    (fun s _ => ((hasDerivAt_rawConvexReference ha R s).mul_const P).sub
      ((hasDerivAt_rawConvexReference ha R s).const_mul P))
    ((hilbertSchmidtNorm_nonneg _).trans (hbound 0 ⟨le_rfl, by norm_num⟩).2) hbound
  simp only [Pi.sub_apply] at h
  change IsHilbertSchmidt ((b 1 * P - P * b 1) - (b 0 * P - P * b 0)) ∧ _ at h
  dsimp only [b] at h
  rw [(rawConvexReference_endpoints (d := d) ha R).1,
    (rawConvexReference_endpoints (d := d) ha R).2] at h
  exact h

theorem uniform_rawOperatorDefects_radialTail {a : ℝ} (ha : 0 < a) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ R : ℝ, 1 ≤ R → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
          let P := positionProjection Ω
          let A := rawUntruncatedNumerator Ω ha τ hτ
          let b := rawUntruncatedReference (d := d) ha
          let A_R := rawRetainedNumerator Ω ha R τ hτ
          let b_R := rawRetainedReference (d := d) ha R
          (IsHilbertSchmidt ((A - b * P) - (A_R - b_R * P)) ∧
            hilbertSchmidtNorm ((A - b * P) - (A_R - b_R * P)) ≤
              C * Real.exp (-(fullWeightExponent 0 / 16) * R) *
                Real.sqrt (relativeHeatMass Ω hfinite)) ∧
          (IsHilbertSchmidt ((b * P - P * b) - (b_R * P - P * b_R)) ∧
            hilbertSchmidtNorm ((b * P - P * b) - (b_R * P - P * b_R)) ≤
              D * Real.exp (-(fullWeightExponent 0 / 16) * R) *
                Real.sqrt (relativeHeatMass Ω hfinite)) := by
  obtain ⟨C, hC, hCdecay⟩ := cutoffExponential_rawVariation a ha
  have hcomm := ((cutoffExponential_highXGain 0).const_mul
    (rawDerivativeCommutatorConstant a ha)).mono
      (show fullWeightExponent 0 / 16 ≤ fullWeightExponent 0 / 4 by
        linarith only [fullWeightExponent_pos 0])
  obtain ⟨D, hD, hDdecay⟩ := hcomm
  let η := fullWeightExponent 0 / 16
  have hη : 0 < η := div_pos (fullWeightExponent_pos 0) (by norm_num)
  have hden : 0 < 1 - Real.exp (-η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη))
  refine ⟨C / (1 - Real.exp (-η)), D / (1 - Real.exp (-η)),
    div_nonneg hC hden.le, div_nonneg hD hden.le, ?_⟩
  intro d hd Ω hfinite hpos R hR τ hτ
  have hR0 := zero_le_one.trans hR
  let P := positionProjection Ω
  let g X := rawRetainedNumerator Ω ha X τ hτ - rawRetainedReference ha X * P
  let q X := rawRetainedReference ha X * P - P * rawRetainedReference ha X
  have hstep (k : ℕ) :
      IsHilbertSchmidt (g (expandingDyadicRadius R (k + 1)) - g (expandingDyadicRadius R k)) ∧
        hilbertSchmidtNorm (g (expandingDyadicRadius R (k + 1)) - g (expandingDyadicRadius R k)) ≤
          C * Real.exp (-η * expandingDyadicRadius R k) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    have hk0 := hR0.trans (expandingDyadicRadius_ge hR0 k)
    have h := rawRetainedDefect_increment Ω hfinite hpos hd ha hk0 τ hτ
    refine ⟨by simpa only [g, P, expandingDyadicRadius_succ] using h.1, ?_⟩
    have hn := h.2.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hCdecay _ hk0)) (Real.sqrt_nonneg _))
    simpa only [g, P, η, expandingDyadicRadius_succ] using hn
  have hqstep (k : ℕ) :
      IsHilbertSchmidt (q (expandingDyadicRadius R (k + 1)) - q (expandingDyadicRadius R k)) ∧
        hilbertSchmidtNorm (q (expandingDyadicRadius R (k + 1)) - q (expandingDyadicRadius R k)) ≤
          D * Real.exp (-η * expandingDyadicRadius R k) * Real.sqrt (relativeHeatMass Ω hfinite) := by
    have hk0 := hR0.trans (expandingDyadicRadius_ge hR0 k)
    have h := rawRetainedCommutator_increment Ω hfinite hpos hd ha hk0
    refine ⟨by simpa only [q, P, expandingDyadicRadius_succ] using h.1, ?_⟩
    have hn := h.2.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (by simpa only [mul_comm] using hDdecay _ hk0)) (Real.sqrt_nonneg _))
    simpa only [q, P, η, expandingDyadicRadius_succ, mul_comm] using hn
  obtain ⟨n, hn⟩ := exists_nat_ge ((d : ℝ) / 2)
  have hnR : (d : ℝ) / 2 ≤ expandingDyadicRadius R n :=
    hn.trans ((le_add_of_nonneg_left hR0).trans (expandingDyadicRadius_ge_add hR n))
  have hg := hilbertSchmidt_dyadic_telescope_le g hC (Real.sqrt_nonneg _) hη hR hstep n
  have hq := hilbertSchmidt_dyadic_telescope_le q hD (Real.sqrt_nonneg _) hη hR hqstep n
  dsimp only [g, q, P] at hg hq
  rw [rawRetainedNumerator_stationary Ω ha hnR,
    rawRetainedReference_stationary ha hnR] at hg
  rw [rawRetainedReference_stationary ha hnR] at hq
  exact ⟨⟨hg.1, hg.2.trans_eq (by dsimp only [η]; ring)⟩,
    ⟨hq.1, hq.2.trans_eq (by dsimp only [η]; ring)⟩⟩

theorem uniform_rawOperatorDefects {a : ℝ} (ha : 0 < a) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ d : ℕ, 4 ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < (⊤ : ℝ≥0∞), 0 < volume (Ω : Set (Point d)) →
        ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
          let P := positionProjection Ω
          let A := rawUntruncatedNumerator Ω ha τ hτ
          let b := rawUntruncatedReference (d := d) ha
          (IsHilbertSchmidt (A - b * P) ∧ hilbertSchmidtNorm (A - b * P) ≤
            C * Real.sqrt (relativeHeatMass Ω hfinite)) ∧
          (IsHilbertSchmidt (b * P - P * b) ∧ hilbertSchmidtNorm (b * P - P * b) ≤
            D * Real.sqrt (relativeHeatMass Ω hfinite)) := by
  obtain ⟨C, D, hC, hD, htail⟩ := uniform_rawOperatorDefects_radialTail ha
  refine ⟨C + |rawConvexDefectConstant a ha 1|,
    D + |rawConvexReferenceCommutatorConstant a ha 1|,
    add_nonneg hC (abs_nonneg _), add_nonneg hD (abs_nonneg _), ?_⟩
  intro d hd Ω hfinite hpos τ hτ
  have h := htail d hd Ω hfinite hpos 1 le_rfl τ hτ
  have hbase := rawConvexDampedNumerator_defect_control Ω hfinite hpos hd ha
    (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) τ hτ
  have hbase' := rawConvexReference_commutator_control Ω hfinite hpos hd ha
    (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (0 : ℝ) ≤ 0) (by norm_num)
  dsimp only at hbase hbase'
  rw [rawConvexDampedNumerator_zero,
    (rawConvexReference_endpoints (d := d) ha 1).1] at hbase
  rw [(rawConvexReference_endpoints (d := d) ha 1).1] at hbase'
  have hρ : Real.exp (-(fullWeightExponent 0 / 16) * 1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [fullWeightExponent_pos 0])
  exact ⟨hilbertSchmidt_bound_from_tail hC hρ (Real.sqrt_nonneg _) h.1 hbase,
    hilbertSchmidt_bound_from_tail hD hρ (Real.sqrt_nonneg _) h.2 hbase'⟩

end HighDimensionalNeumannPolya

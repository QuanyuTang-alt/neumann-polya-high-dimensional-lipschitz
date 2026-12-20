module

public import HighDimensionalNeumannPolya.SourceLayerSupremum

/-!
Actual finite products of smooth complex source factors. Polynomial
control is closed under finite multiplication. One selected factor
retains source, angular and lower-layer support for the entire product.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

structure ComplexSourceFactor (ε : ℝ≥0) (t : ℝ) (d : ℕ) where
  value : Point d → ℂ
  degree : ℕ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  smooth : ContDiff ℝ 1 value
  control : ComplexSourcePolynomialControl ε t degree bound value

def complexSourceWordValue {ε : ℝ≥0} {t : ℝ} :
    List (ComplexSourceFactor ε t d) → Point d → ℂ
  | [] => fun _ => 1
  | a :: as => fun y => a.value y * complexSourceWordValue as y

def complexSourceWordDegree {ε : ℝ≥0} {t : ℝ} :
    List (ComplexSourceFactor ε t d) → ℕ
  | [] => 0
  | a :: as => a.degree + complexSourceWordDegree as

def complexSourceWordBound {ε : ℝ≥0} {t : ℝ} :
    List (ComplexSourceFactor ε t d) → ℝ
  | [] => 1
  | a :: as => 2 * a.bound * complexSourceWordBound as

theorem complexSourceWordBound_nonneg {ε : ℝ≥0} {t : ℝ}
    (as : List (ComplexSourceFactor ε t d)) : 0 ≤ complexSourceWordBound as := by
  induction as with
  | nil => exact zero_le_one
  | cons a as ih => exact mul_nonneg (mul_nonneg (by norm_num) a.bound_nonneg) ih

theorem contDiff_complexSourceWordValue {ε : ℝ≥0} {t : ℝ}
    (as : List (ComplexSourceFactor ε t d)) : ContDiff ℝ 1 (complexSourceWordValue as) := by
  induction as with
  | nil => exact contDiff_const
  | cons a as ih => exact a.smooth.mul ih

theorem complexSourcePolynomialControl_word {ε : ℝ≥0} {t : ℝ}
    (as : List (ComplexSourceFactor ε t d)) :
    ComplexSourcePolynomialControl ε t (complexSourceWordDegree as)
      (complexSourceWordBound as) (complexSourceWordValue as) := by
  induction as with
  | nil => exact complexSourcePolynomialControl_one ε t
  | cons a as ih =>
    exact a.control.mul (a.smooth.differentiable (by norm_num))
      ((contDiff_complexSourceWordValue as).differentiable (by norm_num))
      a.bound_nonneg (complexSourceWordBound_nonneg as) ih

theorem complexSourceWordValue_zero_of_selected {ε : ℝ≥0} {t : ℝ}
    {as : List (ComplexSourceFactor ε t d)} {a : ComplexSourceFactor ε t d}
    (ha : a ∈ as) {y : Point d} (hz : a.value y = 0) :
    complexSourceWordValue as y = 0 := by
  induction as with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      simp only [complexSourceWordValue, hz, zero_mul]
    · simp only [complexSourceWordValue, ih h, mul_zero]

theorem complexSourceWordValue_sourceSupported {ε : ℝ≥0} {t : ℝ}
    {as : List (ComplexSourceFactor ε t d)} {a : ComplexSourceFactor ε t d}
    (ha : a ∈ as) (hs : ComplexPhysicalSourceSupported ε t a.value) :
    ComplexPhysicalSourceSupported ε t (complexSourceWordValue as) := by
  intro y hy
  exact complexSourceWordValue_zero_of_selected ha (hs y hy)

theorem complexSourceWordValue_bandSupported {ε : ℝ≥0} {t : ℝ}
    {as : List (ComplexSourceFactor ε t d)} {a : ComplexSourceFactor ε t d}
    {s : Finset (Fin d)} (ha : a ∈ as) (hs : ComplexPhysicalBandSupported s a.value) :
    ComplexPhysicalBandSupported s (complexSourceWordValue as) := by
  intro y hy
  exact complexSourceWordValue_zero_of_selected ha (hs y hy)

theorem complexSourceWordValue_lowerSupported {ε : ℝ≥0} {t H : ℝ}
    {as : List (ComplexSourceFactor ε t d)} {a : ComplexSourceFactor ε t d}
    {b : Point d → ℝ} (ha : a ∈ as) (hs : ComplexPhysicalLowerSupported b H a.value) :
    ComplexPhysicalLowerSupported b H (complexSourceWordValue as) := by
  intro y hy
  exact complexSourceWordValue_zero_of_selected ha (hs y hy)

def ComplexSourceFactor.layer {ε : ℝ≥0} {t : ℝ}
    (a : ComplexSourceFactor ε t d) (n : ℕ) : ComplexSourceFactor ε t d where
  value := physicalComplexSourceLayerPiece ε t n a.value
  degree := a.degree + 1
  bound := 2 * a.bound * sourceLayerConstant ε
  bound_nonneg := mul_nonneg (mul_nonneg (by norm_num) a.bound_nonneg)
    (sourceLayerConstant_nonneg ε)
  smooth := contDiff_physicalComplexSourceLayerPiece t n a.smooth
  control := a.control.layerPiece a.smooth a.bound_nonneg n

theorem ComplexSourceFactor.layer_sourceSupported {ε : ℝ≥0} {t : ℝ}
    (a : ComplexSourceFactor ε t d) (hs : ComplexPhysicalSourceSupported ε t a.value)
    (n : ℕ) :
    ComplexPhysicalSourceSupported ε t (a.layer n).value :=
  hs.layerPiece n

theorem ComplexSourceFactor.layer_lowerSupported {ε : ℝ≥0} {t : ℝ}
    (a : ComplexSourceFactor ε t d) (hs : ComplexPhysicalSourceSupported ε t a.value)
    (n : ℕ) :
    ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) ((n : ℝ) - 1)
      (a.layer n).value :=
  hs.layerPiece_lowerSupported n

theorem complexSourceWordValue_layer_bounds {ε : ℝ≥0} {t : ℝ}
    (as : List (ComplexSourceFactor ε t d)) (n : ℕ)
    (hd : 2 ≤ d) {a : ComplexSourceFactor ε t d} (ha : a ∈ as)
    (hs : ComplexPhysicalSourceSupported ε t a.value) (ξ : Point d) :
    ‖physicalComplexSourceLayerPiece ε t n (complexSourceWordValue as) (physicalMomentum ξ)‖ ≤
      complexSourceWordBound as * ((n : ℝ) + 3) ^ complexSourceWordDegree as :=
  physicalComplexSourceLayerPiece_norm_le hd (complexSourceWordValue_sourceSupported ha hs)
    (complexSourcePolynomialControl_word as) (complexSourceWordBound_nonneg as) n ξ

theorem uniform_complex_source_word_commutator (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ as : List (ComplexSourceFactor ε t d), complexSourceWordDegree as ≤ N →
            ∀ hs : ComplexPhysicalSourceSupported ε t (complexSourceWordValue as),
              ∀ s : Finset (Fin d),
                ComplexPhysicalBandSupported s (complexSourceWordValue as) →
                  ∀ H : ℝ, ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
                    (complexSourceWordValue as) →
                      hilbertSchmidtSq (positionCommutator Ω
                        (complexSourceBoundedSymbol (contDiff_complexSourceWordValue as) hs)) ≤
                        ENNReal.ofReal (complexSourceWordBound as ^ 2 * K *
                          Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32) *
                            domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
                              normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_complex_source_angular_lower_commutator ε hT N
  refine ⟨K, hK, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT as hN hs s hb H hl
  exact hD d hd Ω hfinite hpos t ht htT (complexSourceWordBound as) H
    (complexSourceWordValue as) hs (contDiff_complexSourceWordValue as)
    ((complexSourcePolynomialControl_word as).mono_degree (complexSourceWordBound_nonneg as) hN)
    s hb hl

end HighDimensionalNeumannPolya

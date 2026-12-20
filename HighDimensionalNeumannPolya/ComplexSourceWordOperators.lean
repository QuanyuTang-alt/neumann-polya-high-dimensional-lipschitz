module

public import HighDimensionalNeumannPolya.LiteralSignedSourceFactors
public import HighDimensionalNeumannPolya.FinitePrefixProjectionEstimates
public import HighDimensionalNeumannPolya.SymbolProjectionWords

/-!
Actual source word operators and their finite partial products.
Selected lower and angular supports are retained by every partial
product. The uniform commutator estimate supplies the common small
factor for the finite-prefix projection theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem complexSourceWordValue_append {ε : ℝ≥0} {t : ℝ}
    (as bs : List (ComplexSourceFactor ε t d)) (y : Point d) :
    complexSourceWordValue (as ++ bs) y =
      complexSourceWordValue as y * complexSourceWordValue bs y := by
  induction as with
  | nil => simp only [List.nil_append, complexSourceWordValue, one_mul]
  | cons a as ih =>
    simp only [List.cons_append, complexSourceWordValue, ih, mul_assoc]

theorem complexSourceWordDegree_append {ε : ℝ≥0} {t : ℝ}
    (as bs : List (ComplexSourceFactor ε t d)) :
    complexSourceWordDegree (as ++ bs) =
      complexSourceWordDegree as + complexSourceWordDegree bs := by
  induction as with
  | nil => simp only [List.nil_append, complexSourceWordDegree, zero_add]
  | cons a as ih =>
    simp only [List.cons_append, complexSourceWordDegree, ih, Nat.add_assoc]

theorem complexSourceWordDegree_take_le {ε : ℝ≥0} {t : ℝ}
    (as : List (ComplexSourceFactor ε t d)) (n : ℕ) :
    complexSourceWordDegree (as.take n) ≤ complexSourceWordDegree as := by
  have h := complexSourceWordDegree_append (as.take n) (as.drop n)
  rw [List.take_append_drop] at h
  omega

structure SupportedComplexSourceFactor (ε : ℝ≥0) (t : ℝ) (d : ℕ) where
  factor : ComplexSourceFactor ε t d
  source : ComplexPhysicalSourceSupported ε t factor.value

def SupportedComplexSourceFactor.symbol {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d) : BoundedSymbol (Point d) :=
  complexSourceBoundedSymbol a.factor.smooth a.source

def sourcePrefixFactors {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) (n : ℕ) :
    List (ComplexSourceFactor ε t d) :=
  a.factor :: (as.take n).map SupportedComplexSourceFactor.factor

theorem sourcePrefixFactors_source {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) (n : ℕ) :
    ComplexPhysicalSourceSupported ε t
      (complexSourceWordValue (sourcePrefixFactors a as n)) :=
  complexSourceWordValue_sourceSupported List.mem_cons_self a.source

def sourcePrefixSymbol {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) (n : ℕ) : BoundedSymbol (Point d) :=
  complexSourceBoundedSymbol (contDiff_complexSourceWordValue (sourcePrefixFactors a as n))
    (sourcePrefixFactors_source a as n)

theorem sourcePrefixSymbol_zero {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) :
    (sourcePrefixSymbol a as 0).operator volume = a.symbol.operator volume := by
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change complexSourceWordValue (a.factor :: (as.take 0).map _) _ = a.factor.value _
  simp only [List.take_zero, List.map_nil, complexSourceWordValue, mul_one]

theorem sourcePrefixSymbol_succ {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) (n : ℕ) (hn : n < as.length) :
    (sourcePrefixSymbol a as (n + 1)).operator volume =
      (sourcePrefixSymbol a as n).operator volume * as[n].symbol.operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change complexSourceWordValue (sourcePrefixFactors a as (n + 1)) _ =
    complexSourceWordValue (sourcePrefixFactors a as n) _ * as[n].factor.value _
  have he : sourcePrefixFactors a as (n + 1) =
      sourcePrefixFactors a as n ++ [as[n].factor] := by
    simp only [sourcePrefixFactors, List.take_succ_eq_append_getElem hn,
      List.map_append, List.map_cons, List.map_nil, List.cons_append]
  rw [he, complexSourceWordValue_append]
  simp only [complexSourceWordValue, mul_one]

theorem sourcePrefixFactors_degree_le {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) (n : ℕ) :
    complexSourceWordDegree (sourcePrefixFactors a as n) ≤
      a.factor.degree + complexSourceWordDegree (as.map SupportedComplexSourceFactor.factor) := by
  change a.factor.degree + complexSourceWordDegree ((as.take n).map _) ≤ _
  rw [List.map_take]
  exact Nat.add_le_add_left (complexSourceWordDegree_take_le _ n) _

theorem sourcePrefixFactors_band {ε : ℝ≥0} {t : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) (n : ℕ) (s : Finset (Fin d))
    (hb : ComplexPhysicalBandSupported s a.factor.value) :
    ComplexPhysicalBandSupported s (complexSourceWordValue (sourcePrefixFactors a as n)) :=
  complexSourceWordValue_bandSupported List.mem_cons_self hb

theorem sourcePrefixFactors_lower {ε : ℝ≥0} {t H : ℝ}
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) (n : ℕ)
    (hl : ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H a.factor.value) :
    ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
      (complexSourceWordValue (sourcePrefixFactors a as n)) :=
  complexSourceWordValue_lowerSupported List.mem_cons_self hl

theorem sourcePrefixSymbol_position_trace {ε : ℝ≥0} {t : ℝ}
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (a : SupportedComplexSourceFactor ε t d)
    (as : List (SupportedComplexSourceFactor ε t d)) (n : ℕ) :
    IsTraceClass (positionProjection Ω * (sourcePrefixSymbol a as n).operator volume *
      positionProjection Ω) ∧
      operatorTrace (positionProjection Ω * (sourcePrefixSymbol a as n).operator volume *
        positionProjection Ω) =
          (domainVolume (Ω : Set (Point d)) : ℂ) *
            ∫ ξ, complexSourceWordValue (sourcePrefixFactors a as n) (physicalMomentum ξ) := by
  let R : ℝ≥0 := frozenFrequencyRadius ε ((d : ℝ) / 2) (t + 1)
  have hs : ∀ ξ : Point d, (R : ℝ) < ‖ξ‖ → (sourcePrefixSymbol a as n).symbol ξ = 0 := by
    intro ξ hξ
    apply sourcePrefixFactors_source a as n
    rw [physicalXSymbol_physicalMomentum]
    have h := frozenXSymbol_neg_outside ε ((d : ℝ) / 2) (t + 1) ξ hξ
    unfold frozenXSymbol at h ⊢
    linarith only [h]
  exact supported_positionMultiplier_trace Ω hfinite R _ hs
    (boundedSymbol_norm_sq_integrable_of_support _ R (by
      intro ξ hξ
      apply hs ξ
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ))

theorem uniform_source_prefix_marked_commutators (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a : SupportedComplexSourceFactor ε t d,
            ∀ as : List (SupportedComplexSourceFactor ε t d),
              a.factor.degree + complexSourceWordDegree (as.map SupportedComplexSourceFactor.factor)
                ≤ N → ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                  ∀ H : ℝ, ComplexPhysicalLowerSupported (physicalLayerCoordinate ε t) H
                    a.factor.value → ∀ n : ℕ,
                      IsHilbertSchmidt (positionCommutator Ω (sourcePrefixSymbol a as n)) ∧
                        hilbertSchmidtNorm (positionCommutator Ω (sourcePrefixSymbol a as n)) ≤
                          Real.sqrt (K * Real.exp (-(fullWeightExponent ε) * H -
                            (s.card : ℝ) / 32)) *
                            complexSourceWordBound (sourcePrefixFactors a as n) *
                              Real.sqrt (domainVolume (Ω : Set (Point d)) *
                                weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  obtain ⟨K, hK, D, hD⟩ := uniform_complex_source_word_commutator ε hT N
  refine ⟨K, hK, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a as hN s hb H hl n
  have h := hD d hd Ω hfinite hpos t ht htT (sourcePrefixFactors a as n)
    ((sourcePrefixFactors_degree_le a as n).trans hN) (sourcePrefixFactors_source a as n)
    s (sourcePrefixFactors_band a as n s hb) H (sourcePrefixFactors_lower a as n hl)
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  let B := domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
    normalizedHeatLoss Ω hfinite (1 / 4)
  have hB : 0 ≤ B := by
    have hα := normalizedHeatLoss_nonneg Ω hfinite (1 / 4)
    have hw : 0 ≤ weyl d 1 ((d : ℝ) / 2) := by
      unfold weyl
      exact mul_nonneg (mul_nonneg (omega_pos d).le zero_le_one)
        (Real.rpow_nonneg (by positivity) _)
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hw) hα
  have hrate : 0 ≤ K * Real.exp (-(fullWeightExponent ε) * H - (s.card : ℝ) / 32) :=
    mul_nonneg hK (Real.exp_pos _).le
  apply hilbertSchmidtNorm_le_scale_sqrt
    (mul_nonneg (Real.sqrt_nonneg _) (complexSourceWordBound_nonneg _))
  apply hilbertSchmidtNorm_sq_le_of_bound
    (mul_nonneg (sq_nonneg _) hB)
  convert h using 1
  congr 1
  rw [mul_pow, Real.sq_sqrt hrate]
  dsimp only [B]
  ring_nf

end HighDimensionalNeumannPolya

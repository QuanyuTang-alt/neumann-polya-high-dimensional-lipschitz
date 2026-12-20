module

public import HighDimensionalNeumannPolya.SourceMixedPositionExponential

/-!
Separated actual source layers have zero multiplier product. The
heat-damped column therefore reduces to a genuine commutator. The
square column is split into this term and the heat replacement error;
all operators are the literal source sandwiches.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem physicalComplexSourceLayerPiece_separated {ε : ℝ≥0} {t : ℝ}
    {f g : Point d → ℂ} (hg : ComplexPhysicalSourceSupported ε t g)
    (m n : ℕ) (hmn : m + 2 ≤ n) (y : Point d) :
    physicalComplexSourceLayerPiece ε t m f y *
      physicalComplexSourceLayerPiece ε t n g y = 0 := by
  by_cases hx : (m : ℝ) + 1 ≤ physicalLayerCoordinate ε t y
  · rw [physicalComplexSourceLayerPiece_zero_above ε t m f y hx, zero_mul]
  · have hmn' : (m : ℝ) + 2 ≤ n := by exact_mod_cast hmn
    have hy : physicalLayerCoordinate ε t y < (n : ℝ) - 1 := by
      linarith only [lt_of_not_ge hx, hmn']
    rw [hg.layerPiece_lowerSupported n y hy, mul_zero]

theorem sourceLayer_multiplier_separated {ε : ℝ≥0} {t : ℝ}
    (b v : SupportedComplexSourceFactor ε t d) (m n : ℕ) (hmn : m + 2 ≤ n) :
    (b.layer m).symbol.operator volume * (v.layer n).symbol.operator volume = 0 := by
  rw [← boundedSymbolMul_operator]
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [((boundedSymbolMul (b.layer m).symbol (v.layer n).symbol).operator_coeFn
    volume f)] with ξ hξ
  change ((boundedSymbolMul (b.layer m).symbol (v.layer n).symbol).operator volume f) ξ =
    ((0 : FreeL2 d →L[ℂ] FreeL2 d) f) ξ
  rw [hξ]
  change (b.layer m).factor.value (physicalMomentum ξ) *
    (v.layer n).factor.value (physicalMomentum ξ) * f ξ = _
  have hz : (b.layer m).factor.value (physicalMomentum ξ) *
      (v.layer n).factor.value (physicalMomentum ξ) = 0 :=
    physicalComplexSourceLayerPiece_separated v.source m n hmn (physicalMomentum ξ)
  rw [hz, zero_mul]
  simp

theorem complexSourcePosition_separated_damped_column (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a b v : SupportedComplexSourceFactor ε t d) (m₁ m₂ n : ℕ) (hsep : m₂ + 2 ≤ n) :
    complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
      (a.layer m₁).source (b.layer m₂).source .damped *
        positionProjection Ω * (v.layer n).symbol.operator volume =
      -(complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
          (a.layer m₁).source (b.layer m₂).source .damped *
            positionCommutator Ω (v.layer n).symbol) := by
  let A := complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
    (a.layer m₁).source (b.layer m₂).source .damped
  have hz : A * (v.layer n).symbol.operator volume = 0 := by
    change (a.layer m₁).symbol.operator volume *
      (dampedPositionOperator Ω τ hτ * (b.layer m₂).symbol.operator volume) *
        (v.layer n).symbol.operator volume = 0
    rw [mul_assoc, mul_assoc, sourceLayer_multiplier_separated b v m₂ n hsep,
      mul_zero, mul_zero]
  change A * positionProjection Ω * (v.layer n).symbol.operator volume = _
  change _ = -(A * ((v.layer n).symbol.operator volume * positionProjection Ω -
    positionProjection Ω * (v.layer n).symbol.operator volume))
  rw [mul_sub, ← mul_assoc A _ (positionProjection Ω), hz, zero_mul, zero_sub, neg_neg,
    mul_assoc]

theorem complexSourcePosition_damped_layer_norm_le (Ω : Opens (Point d))
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t C D : ℝ} {N M : ℕ}
    (hd : 2 ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (a b : SupportedComplexSourceFactor ε t d)
    (ha : a.factor.degree ≤ N) (hb : b.factor.degree ≤ M)
    (haC : a.factor.bound ≤ C) (hbD : b.factor.bound ≤ D) (m₁ m₂ : ℕ) :
    ‖complexSourcePositionOperator Ω hτ (a.layer m₁).factor.smooth (b.layer m₂).factor.smooth
      (a.layer m₁).source (b.layer m₂).source .damped‖ ≤
        C * D * ((m₁ : ℝ) + 3) ^ N * ((m₂ : ℝ) + 3) ^ M * (2 / (τ : ℝ)) := by
  have hac := (a.factor.control.mono_degree a.factor.bound_nonneg ha).mono_bound haC
  have hbc := (b.factor.control.mono_degree b.factor.bound_nonneg hb).mono_bound hbD
  have h₁ := complexSourceLayer_norm_operator_le hd a.source a.factor.smooth hac hC m₁
  have h₂ := complexSourceLayer_norm_operator_le hd b.source b.factor.smooth hbc hD m₂
  change ‖(a.layer m₁).symbol.operator volume *
    (dampedPositionOperator Ω τ hτ * (b.layer m₂).symbol.operator volume)‖ ≤ _
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans
  exact (mul_le_mul h₁
    (mul_le_mul (norm_dampedPositionOperator_le Ω hτ) h₂ (norm_nonneg _)
      (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

theorem uniform_complex_source_layer_commutator_exponential (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ C : ℝ, 0 ≤ C → ∀ v : SupportedComplexSourceFactor ε t d,
            v.factor.degree ≤ N → v.factor.bound ≤ C → ∀ s : Finset (Fin d),
              ComplexPhysicalBandSupported s v.factor.value → ∀ n : ℕ,
                IsHilbertSchmidt (positionCommutator Ω (v.layer n).symbol) ∧
                  hilbertSchmidtNorm (positionCommutator Ω (v.layer n).symbol) ≤
                    C * Q * Real.exp (-sourceLayerWordRate ε * ((n : ℝ) + (s.card : ℝ))) *
                      Real.sqrt (relativeHeatMass Ω hfinite) := by
  obtain ⟨K, hK, d₀, h₀⟩ := uniform_complex_source_layer_commutator ε hT N
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, d₀, ?_⟩
  intro d hd Ω hfinite hpos t ht htT C hC v hv hvC s hs n
  have h := h₀ d hd Ω hfinite hpos t ht htT C hC v.factor.value v.source v.factor.smooth
    ((v.factor.control.mono_degree v.factor.bound_nonneg hv).mono_bound hvC) s hs n
  change hilbertSchmidtSq (positionCommutator Ω (v.layer n).symbol) ≤ _ at h
  have h' : hilbertSchmidtSq (positionCommutator Ω (v.layer n).symbol) ≤
    ENNReal.ofReal (C ^ 2 * K *
      Real.exp (-fullWeightExponent ε * (n : ℝ) - (s.card : ℝ) / 32) *
        relativeHeatMass Ω hfinite) :=
    h.trans_eq (by congr 1; unfold relativeHeatMass; ring)
  refine ⟨h'.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  apply (hilbertSchmidtNorm_le_sqrt_exponential hC hK
    (sourceProjectionHeatBudget_nonneg Ω hfinite) h').trans
  apply mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (Real.sqrt_nonneg _)
  unfold sourceLayerWordRate
  have he := fullWeightExponent_pos ε
  have hsmall : 0 ≤ 1 / 64 - fullWeightExponent ε / 8 := by
    have h := fullWeightExponent_le ε
    linarith only [h]
  nlinarith only [mul_nonneg he.le (Nat.cast_nonneg n),
    mul_nonneg hsmall (Nat.cast_nonneg s.card)]

end HighDimensionalNeumannPolya

module

public import HighDimensionalNeumannPolya.FixedProductWordAlgebra
public import HighDimensionalNeumannPolya.MixedProjectionTrace

/-!
Actual single damped factors in finite fixed-product projection words.
The complementary path is collapsed with the Hilbert--Schmidt estimate;
cyclicity and literal endpoint multiplication supply its remaining trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem fixedProductDampedWord_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (ε : ℝ≥0) {a δ T t l : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t) (htT : t ≤ T)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hp : 2 * (|t + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (us : List FixedProductPowers) (z w : FixedProductPowers) (τ : ℝ≥0) (hτ : 0 < τ) :
    let letters := us.map
      (fixedProductWordLetter ε a ha δ T t l (hδ.trans_le hδt) hl r hr)
    let S := frozenFixedProductDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
      z.m z.n z.j w.m w.n w.j τ hτ
    let v := FixedProductPowers.withEndpoint us z
    IsTraceClass (S * projectionWord (positionProjection Ω) letters) ∧
      ‖operatorTrace (S * projectionWord (positionProjection Ω) letters)‖ ≤
        (2 * Real.sqrt (fixedProductPositionConstant ε a ha δ T z.m z.n z.j w.m w.n w.j 2) *
          projectionCommutatorBudget letters +
            fixedProductSingleTraceConstant ε a ha δ T v.m v.n v.j w.m w.n w.j) *
              relativeHeatMass Ω hfinite := by
  let letters := us.map (fixedProductWordLetter ε a ha δ T t l (hδ.trans_le hδt) hl r hr)
  let U := projectionFreeProduct letters
  let P := positionProjection Ω
  let S := frozenFixedProductDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
    z.m z.n z.j w.m w.n w.j τ hτ
  let v := FixedProductPowers.withEndpoint us z
  let S' := frozenFixedProductDampedOperator Ω ε a ha t l (hδ.trans_le hδt) hl r hr
    v.m v.n v.j w.m w.n w.j τ hτ
  have ht : 0 < t := hδ.trans_le hδt
  have hT : 0 ≤ T := ht.le.trans htT
  have hp0 : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht.le]
    have hp' := hp
    rw [abs_of_nonneg (by positivity : 0 ≤ t + 800 * (ε : ℝ) ^ 2)] at hp'
    linarith only [hp', sq_nonneg (ε : ℝ)]
  have hc : ∀ u ∈ letters, ProjectionLetterControlled P (relativeHeatMass Ω hfinite) u := by
    intro u hu
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
    exact fixedProductWordLetter_controlled Ω hfinite hpos hd ε ha hδ hδt htT hl hl2 hp0 r hr y
  have hf := contDiff_physicalFixedProduct ε ha ht hl r hr z.m z.n z.j
  have hg := contDiff_physicalFixedProduct ε ha ht hl r hr w.m w.n w.j
  have hsf := physicalFixedProduct_supported ε ha t l r z.m z.n z.j
  have hsg := physicalFixedProduct_supported ε ha t l r w.m w.n w.j
  have hC := fixedProductEnvelopeConstant_nonneg ε ha hδ hT z.m z.n z.j
  have hD := fixedProductEnvelopeConstant_nonneg ε ha hδ hT w.m w.n w.j
  have hfc := physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr z.m z.n z.j
  have hgc := physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr w.m w.n w.j
  obtain ⟨e, he, _⟩ := exists_physicalDisplacementDirection (by omega : 0 < d) (0 : Point d)
  have hSclass : IsTraceClass S := (supportedDampedOperator_trace_zero Ω hfinite hτ hf hg hsf hsg).1
  have hhs := supportedDampedOperator_heat_le Ω hfinite hpos hd hτ hf hg hsf hsg
    hC hD hfc hgc ht.le htT hp e he
  have hhs' : hilbertSchmidtSq S ≤ ENNReal.ofReal
      (fixedProductPositionConstant ε a ha δ T z.m z.n z.j w.m w.n w.j 2 *
        relativeHeatMass Ω hfinite) := by
    simpa only [S, frozenFixedProductDampedOperator, fixedProductPositionConstant,
      relativeHeatMass, mul_assoc] using hhs
  have hS : IsHilbertSchmidt S := hhs'.trans_lt ENNReal.ofReal_lt_top
  have hnS := hilbertSchmidtNorm_le_scale_sqrt
    (Real.sqrt_nonneg (fixedProductPositionConstant ε a ha δ T z.m z.n z.j w.m w.n w.j 2))
      (by
        rw [Real.sq_sqrt (fixedProductPositionConstant_nonneg ε a ha δ T
          z.m z.n z.j w.m w.n w.j 2)]
        exact hilbertSchmidtNorm_sq_le_of_bound
          (mul_nonneg (fixedProductPositionConstant_nonneg ε a ha δ T z.m z.n z.j w.m w.n w.j 2)
            (relativeHeatMass_nonneg Ω hfinite hpos hd)) hhs')
  have heU : U = (boundedSymbolProduct
      (us.map (fixedProductWordSymbol ε a ha t l ht hl r hr))).operator volume :=
    fixedProductWord_freeProduct ε a ha δ T t l ht hl r hr us
  have heUS : U * S = S' := by
    rw [heU]
    exact fixedProductWord_left_damped Ω ε a ha t l ht hl r hr us z w τ hτ
  have hs1 := operatorTrace_cyclic (hSclass.comp_right P) U
  have hs2 := operatorTrace_cyclic (hSclass.comp_left U) P
  have hetrace : operatorTrace (S * (P * U)) = operatorTrace (P * S') := by
    calc
      _ = operatorTrace (U * (S * P)) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hs1.symm
      _ = operatorTrace (P * (U * S)) := by
        simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hs2.symm
      _ = _ := by rw [heUS]
  have hsingle := singleSupportedDamped_projection_trace Ω hfinite hpos hd hτ
    (contDiff_physicalFixedProduct ε ha ht hl r hr v.m v.n v.j) hg
    (physicalFixedProduct_supported ε ha t l r v.m v.n v.j) hsg
    (fixedProductEnvelopeConstant_nonneg ε ha hδ hT v.m v.n v.j) hD
    (physicalFixedProduct_control hd ε ha hδ hδt htT hl hl2 r hr v.m v.n v.j) hgc
    ht.le htT hp e he
  have hnSingle : ‖operatorTrace (S * (P * U))‖ ≤
      fixedProductSingleTraceConstant ε a ha δ T v.m v.n v.j w.m w.n w.j *
        relativeHeatMass Ω hfinite := by
    rw [hetrace]
    exact hsingle.2.2
  exact onePositionFactor_projectionWord_trace_le P (positionProjection_idempotent Ω)
    (norm_positionProjection_le Ω) (relativeHeatMass_nonneg Ω hfinite hpos hd)
      (Real.sqrt_nonneg _) letters hc hS hnS
        (hSclass.comp_right (P * U)) hnSingle

end HighDimensionalNeumannPolya

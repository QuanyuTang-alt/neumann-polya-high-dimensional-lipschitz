module

public import HighDimensionalNeumannPolya.SourceCyclicFiniteReconstruction
public import HighDimensionalNeumannPolya.SourceWordExponentialBounds

/-!
The complete original cyclic source word is trace class and its trace
differs from the literal scalar phase-space integral by an exponential
angular error. Finite reconstruction and all trace interchanges are
proved before the layer cube is summed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem norm_layer_cube_sum_le {G : Type*} [NormedAddCommGroup G]
    {c Q B : ℝ} (hc : 0 < c) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (k K j : ℕ) (A : (Fin k → Fin (K + 1)) → G)
    (hA : ∀ ns, ‖A ns‖ ≤ Q *
      Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) * B) :
    ‖∑ ns, A ns‖ ≤
      Q * finiteLayerCubeBudget c k * Real.exp (-c * (j : ℝ)) * B := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun ns _ => hA ns)).trans
  calc
    (∑ ns : Fin k → Fin (K + 1),
      Q * Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) * B) =
        (Q * B) * ∑ ns : Fin k → Fin (K + 1),
          Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ns _
      ring
    _ ≤ (Q * B) * (finiteLayerCubeBudget c k * Real.exp (-c * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left (finite_layer_cube_exp_sum_le hc k K j) (mul_nonneg hQ hB)
    _ = _ := by ring

theorem uniform_source_original_cyclic_exponential (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ as : List (SupportedComplexSourceFactor ε t d), as.length ≤ L →
            sourceCyclicLayerDegree as ≤ N → (∀ a ∈ as, a.factor.bound ≤ C) →
              ∀ j : ℕ, ∀ s : Finset (Fin d),
                (∃ a ∈ as, ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) →
                  IsTraceClass (sourceProjectionWord Ω as) ∧
                    ‖sourceCyclicTraceError Ω as‖ ≤
                      Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                        sourceProjectionHeatBudget Ω hfinite := by
  obtain ⟨Q, hQ, D, hD⟩ := uniform_source_cyclic_layer_exponential ε hT hC N L
  let c := sourceLayerWordRate ε
  have hc : 0 < c := sourceLayerWordRate_pos ε
  refine ⟨Q * finiteLayerCubeBudget c L,
    mul_nonneg hQ (finiteLayerCubeBudget_nonneg hc L), D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT as hlen hdegree hb j s hang
  obtain ⟨K, hK⟩ := exists_uniform_finite_source_layer_symbol_cutoff ε t d
  have hA : ∀ ns : Fin as.length → Fin (K + 1),
      IsTraceClass (sourceProjectionWord Ω (sourceLayerPairSources (sourceCyclicLayers K as ns))) ∧
        ‖sourceCyclicTraceError Ω (sourceLayerPairSources (sourceCyclicLayers K as ns))‖ ≤
          Q * Real.exp (-c * ((layerTupleMaximum ns : ℝ) + (j : ℝ))) *
            sourceProjectionHeatBudget Ω hfinite := by
    intro ns
    have h := hD d hd Ω hfinite hpos t ht htT (sourceCyclicLayers K as ns)
      (by simpa only [sourceCyclicLayers_length] using hlen)
      (by simpa only [sourceCyclicLayers_degree] using hdegree)
      (fun u hu => hb u.1 (sourceCyclicLayers_base_mem K as ns hu)) j s (by
        obtain ⟨a, ha, hs, hj⟩ := hang
        obtain ⟨n, hn⟩ := sourceCyclicLayers_member_layer K as ns ha
        exact ⟨(a, n), hn, hs, hj⟩)
    rw [sourceCyclicLayers_maximum] at h
    exact h
  have hne : as ≠ [] := by
    intro he
    obtain ⟨a, ha, _, _⟩ := hang
    rw [he] at ha
    exact List.not_mem_nil ha
  have htrace := sourceCyclicLayers_trace_error_sum K hK Ω as hne (fun ns => (hA ns).1)
  have hnorm := norm_layer_cube_sum_le hc hQ (sourceProjectionHeatBudget_nonneg Ω hfinite)
    as.length K j
      (fun ns => sourceCyclicTraceError Ω (sourceLayerPairSources (sourceCyclicLayers K as ns)))
      (fun ns => (hA ns).2)
  rw [htrace.2] at hnorm
  refine ⟨htrace.1, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (finiteLayerCubeBudget_mono hc hlen) hQ)
      (Real.exp_pos _).le) (sourceProjectionHeatBudget_nonneg Ω hfinite)

end HighDimensionalNeumannPolya

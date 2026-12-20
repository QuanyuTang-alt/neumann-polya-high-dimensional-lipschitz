module

public import HighDimensionalNeumannPolya.SmallMultiplierTwoDampedTrace

/-!
Every original compact complementary path of a damped edge. With a
second damped edge the two kernels are paired; otherwise the actual
marked projection-path estimate applies. The constant precedes every
dimension, domain, frame and small multiplier.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem smallMultiplier_compactDampedComplement_trace_constant (ε : ℝ≥0)
    (T : ℝ) (C τ : ℝ≥0) (hτ : 0 < τ) (s : FrameCompactEdge)
    (hk : s.kind = .damped) (before after : List FrameCompactEdge)
    (hne : before ++ after ≠ []) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → 4 ≤ d →
        ∀ r : Point d, (∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) →
        ∀ η : ℝ, 0 < η → ∀ m : BoundedSymbol (Point d),
        (∀ ξ, ‖m.symbol ξ‖ ≤ η) →
        IsHilbertSchmidt (positionCommutator Ω m) →
        hilbertSchmidtNorm (positionCommutator Ω m) ≤
          η * C * Real.sqrt (relativeHeatMass Ω hfinite) →
        ∀ v t : ℝ, s.Enclosed v t → (∀ x ∈ before ++ after, x.Enclosed v t) →
        0 ≤ t → t ≤ T → 2 * |t| ≤ (d : ℝ) / 2 → ∀ U : OrthogonalFrame d,
        let S := s.operator Ω v τ hτ ε r U
        let Y := frameCompactWordOperator Ω v τ hτ ε r before U
        let Z := frameCompactWordOperator Ω v τ hτ ε r after U
        IsTraceClass (S * (Y * m.operator volume * Z)) ∧
          ‖operatorTrace (S * (Y * m.operator volume * Z))‖ ≤
            η * K * relativeHeatMass Ω hfinite := by
  classical
  by_cases hmixed : ∃ q ∈ before ++ after, q.kind = .damped
  · obtain ⟨q, hqmem, hq⟩ := hmixed
    rcases List.mem_append.mp hqmem with hqmem | hqmem
    · obtain ⟨b₀, b₁, hb⟩ := List.mem_iff_append.mp hqmem
      subst before
      refine ⟨smallCompactTwoDampedConstant τ T s q b₀ b₁ after,
        smallCompactTwoDampedConstant_nonneg τ T s q b₀ b₁ after, ?_⟩
      intro d Ω hfinite hpos hd r _ η hη m hms _ _ v t hse hpaths ht htT hp U
      have hqe := hpaths q (by simp only [List.mem_append, List.mem_cons, true_or, or_true])
      have h := smallMultiplier_compactTwoDampedRight_trace_le Ω hfinite hpos hd ε r s q
        hk hq b₀ b₁ after hη.le (m.operator volume) (m.norm_operator_le_of_small_symbol hη hms)
        hse hqe ht htT hp hτ U
      refine ⟨?_, ?_⟩
      · convert h.1 using 1
        rw [frameCompactWordOperator_append]
        simp only [frameCompactWordOperator, List.map_cons, List.prod_cons, mul_assoc]
      · convert h.2 using 1
        rw [frameCompactWordOperator_append]
        simp only [frameCompactWordOperator, List.map_cons, List.prod_cons, mul_assoc]
    · obtain ⟨a₀, a₁, ha⟩ := List.mem_iff_append.mp hqmem
      subst after
      refine ⟨smallCompactTwoDampedConstant τ T s q before a₀ a₁,
        smallCompactTwoDampedConstant_nonneg τ T s q before a₀ a₁, ?_⟩
      intro d Ω hfinite hpos hd r _ η hη m hms _ _ v t hse hpaths ht htT hp U
      have hqe := hpaths q (by simp only [List.mem_append, List.mem_cons, true_or, or_true])
      have h := smallMultiplier_compactTwoDampedLeft_trace_le Ω hfinite hpos hd ε r s q
        hk hq before a₀ a₁ hη.le (m.operator volume) (m.norm_operator_le_of_small_symbol hη hms)
        hse hqe ht htT hp hτ U
      refine ⟨?_, ?_⟩
      · convert h.1 using 1
        rw [frameCompactWordOperator_append]
        simp only [frameCompactWordOperator, List.map_cons, List.prod_cons, mul_assoc]
      · convert h.2 using 1
        rw [frameCompactWordOperator_append]
        simp only [frameCompactWordOperator, List.map_cons, List.prod_cons, mul_assoc]
  · have hkind : ∀ x ∈ before ++ after, x.kind = .position := by
      intro x hx
      cases h : x.kind with
      | position => rfl
      | damped => exact (hmixed ⟨x, hx, h⟩).elim
    refine ⟨smallCompactDampedPathConstant ε T C s before after,
      smallCompactDampedPathConstant_nonneg ε C.coe_nonneg s before after, ?_⟩
    intro d Ω hfinite hpos hd r hr η hη m hms hmc hcnm v t hse hpaths ht htT hp U
    exact smallMultiplier_compactDampedProjectionPath_trace_le Ω hfinite hpos hd ε r hr hη
      m hms C hmc hcnm s hk before after hne hkind hse hpaths ht htT hp hτ U

end HighDimensionalNeumannPolya

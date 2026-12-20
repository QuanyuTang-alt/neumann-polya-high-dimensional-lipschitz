module

public import HighDimensionalNeumannPolya.SourceCyclicCancellation

/-!
Both unit weights in the linear cyclic trace are expanded before
estimating the actual source words. A projection on the left preserves
the trace because the full difference is trace class and supported on
the right. Its four classical integrals cancel separately.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem sourceCyclicLayerDegree_append {ε : ℝ≥0} {t : ℝ}
    (as bs : List (SupportedComplexSourceFactor ε t d)) :
    sourceCyclicLayerDegree (as ++ bs) =
      sourceCyclicLayerDegree as + sourceCyclicLayerDegree bs := by
  induction as with
  | nil => simp only [List.nil_append, sourceCyclicLayerDegree, zero_add]
  | cons a as ih =>
    simp only [List.cons_append, sourceCyclicLayerDegree, ih, Nat.add_assoc]

theorem source_unit_cyclic_expansion_algebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P U B V UV BV : H →L[ℂ] H) (hPP : P * P = P)
    (hPU : P * U = U) (hUP : U * P = U) (hUV : UV = U * V * P) (hBV : BV = B * V) :
    P * ((1 + V) * U * (1 + V) * P - (1 + V) * P * B * (1 + V) * P) =
      (U - P * B * P) + (P * V * U - P * V * (P * B * P)) +
        (UV - P * BV * P) + (P * V * UV - P * V * (P * BV * P)) := by
  rw [hUV, hBV]
  have hVUP : P * V * U * P = P * V * U := by rw [mul_assoc (P * V), hUP]
  simp only [mul_add, add_mul, mul_sub, one_mul, mul_one, ← mul_assoc, hPP, hPU, hUP, hVUP]
  abel

theorem source_unit_weighted_cyclic_expansion (Ω : Opens (Point d))
    {ε : ℝ≥0} {t : ℝ} (as : List (SupportedComplexSourceFactor ε t d))
    (b v : SupportedComplexSourceFactor ε t d) :
    positionProjection Ω *
      ((1 + v.symbol.operator volume) * sourceProjectionWord Ω as *
          (1 + v.symbol.operator volume) * positionProjection Ω -
        (1 + v.symbol.operator volume) * positionProjection Ω * b.symbol.operator volume *
          (1 + v.symbol.operator volume) * positionProjection Ω) =
      (sourceProjectionWord Ω as - sourceProjectionWord Ω [b]) +
      (sourceProjectionWord Ω (v :: as) - sourceProjectionWord Ω [v, b]) +
      (sourceProjectionWord Ω (as ++ [v]) - sourceProjectionWord Ω [b.mul v]) +
      (sourceProjectionWord Ω (v :: (as ++ [v])) -
        sourceProjectionWord Ω [v, b.mul v]) := by
  change _ = (sourceProjectionWord Ω as - positionProjection Ω * b.symbol.operator volume *
    positionProjection Ω) +
      (positionProjection Ω * v.symbol.operator volume * sourceProjectionWord Ω as -
        positionProjection Ω * v.symbol.operator volume *
          (positionProjection Ω * b.symbol.operator volume * positionProjection Ω)) +
      (sourceProjectionWord Ω (as ++ [v]) -
        positionProjection Ω * (b.mul v).symbol.operator volume * positionProjection Ω) +
      (positionProjection Ω * v.symbol.operator volume * sourceProjectionWord Ω (as ++ [v]) -
        positionProjection Ω * v.symbol.operator volume *
          (positionProjection Ω * (b.mul v).symbol.operator volume * positionProjection Ω))
  exact source_unit_cyclic_expansion_algebra _ _ _ _ _ _ (positionProjection_idempotent Ω)
    (sourceProjectionWord_left Ω as) (sourceProjectionWord_right Ω as)
    (sourceProjectionWord_append_singleton Ω as v) (b.mul_operator v)

theorem uniform_source_unit_weighted_cyclic_difference (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N L : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ as : List (SupportedComplexSourceFactor ε t d),
            as.length ≤ L → sourceCyclicLayerDegree as ≤ N →
              (∀ a ∈ as, a.factor.bound ≤ C) →
                ∀ b v : SupportedComplexSourceFactor ε t d,
                  b.factor.degree ≤ N → v.factor.degree ≤ N →
                    b.factor.bound ≤ C → v.factor.bound ≤ C →
                      (∀ ξ, sourceScalarWord as ξ = b.factor.value (physicalMomentum ξ)) →
                        ∀ j : ℕ, ∀ s : Finset (Fin d),
                          (∃ a ∈ as, ComplexPhysicalBandSupported s a.factor.value ∧ j ≤ s.card) →
                            ComplexPhysicalBandSupported s b.factor.value → j ≤ s.card →
                              let P := positionProjection Ω
                              let H := 1 + v.symbol.operator volume
                              let A := H * sourceProjectionWord Ω as * H * P -
                                H * P * b.symbol.operator volume * H * P
                              IsTraceClass A ∧ ‖operatorTrace A‖ ≤
                                Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                                  relativeHeatMass Ω hfinite := by
  let C' := C + 2 * C * C
  have hCC' : C ≤ C' := by dsimp only [C']; nlinarith only [sq_nonneg C]
  have hC' : 0 ≤ C' := hC.trans hCC'
  obtain ⟨Q, hQ, D, h₀⟩ := uniform_source_cyclic_word_difference ε hT hC' (3 * (N + 1)) (L + 2)
  refine ⟨4 * Q, by positivity, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT as hlen hdegree hb b v hbd hvd hbC hvC hscalar
    j s hang hbs hj
  have hbound (ws : List (SupportedComplexSourceFactor ε t d))
      (hw : ∀ a ∈ ws, a ∈ as ∨ a = b ∨ a = v ∨ a = b.mul v) :
      ∀ a ∈ ws, a.factor.bound ≤ C' := by
    intro a ha
    rcases hw a ha with ha | rfl | rfl | rfl
    · exact (hb a ha).trans hCC'
    · exact hbC.trans hCC'
    · exact hvC.trans hCC'
    · change 2 * b.factor.bound * v.factor.bound ≤ C + 2 * C * C
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hbC (by norm_num))
        hvC v.factor.bound_nonneg (by positivity)).trans (by nlinarith only [hC])
  have hbvs := b.mul_band_left v hbs
  have h00 := h₀ d hd Ω hfinite hpos t ht htT as [b]
    (by omega) (by simp)
    (by omega) (by simp only [sourceCyclicLayerDegree]; omega)
    (hbound _ (by intro a ha; exact Or.inl ha))
    (hbound _ (by intro a ha; simp at ha; tauto))
    (by intro ξ; simpa only [sourceScalarWord, List.map_cons, List.map_nil,
      complexSourceWordValue, mul_one] using hscalar ξ) j s hang ⟨b, by simp, hbs, hj⟩
  have h10 := h₀ d hd Ω hfinite hpos t ht htT (v :: as) [v, b]
    (by simp only [List.length_cons]; omega) (by simp)
    (by simp only [sourceCyclicLayerDegree]; omega)
    (by simp only [sourceCyclicLayerDegree]; omega)
    (hbound _ (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ha))
    (hbound _ (by intro a ha; simp at ha; tauto))
    (by
      intro ξ
      change v.factor.value _ * sourceScalarWord as ξ = _
      rw [hscalar]
      simp only [sourceScalarWord, List.map_cons, List.map_nil, complexSourceWordValue,
        mul_one]) j s (by
        obtain ⟨a, ha, hs, hja⟩ := hang
        exact ⟨a, List.mem_cons_of_mem _ ha, hs, hja⟩)
      ⟨b, by simp, hbs, hj⟩
  have h01 := h₀ d hd Ω hfinite hpos t ht htT (as ++ [v]) [b.mul v]
    (by simp only [List.length_append, List.length_singleton]; omega) (by simp)
    (by simp only [sourceCyclicLayerDegree_append, sourceCyclicLayerDegree]; omega)
    (by change b.factor.degree + v.factor.degree + 1 + 0 ≤ _; omega)
    (hbound _ (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp ha)))))
    (hbound _ (by intro a ha; exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp ha)))))
    (by
      intro ξ
      rw [sourceScalarWord_append, hscalar]
      simp only [sourceScalarWord, List.map_cons, List.map_nil, complexSourceWordValue, mul_one]
      rfl)
    j s (by
      obtain ⟨a, ha, hs, hja⟩ := hang
      exact ⟨a, List.mem_append_left _ ha, hs, hja⟩)
      ⟨b.mul v, by simp, hbvs, hj⟩
  have h11 := h₀ d hd Ω hfinite hpos t ht htT (v :: (as ++ [v])) [v, b.mul v]
    (by simp only [List.length_cons, List.length_append, List.length_nil]; omega) (by simp)
    (by simp only [sourceCyclicLayerDegree, sourceCyclicLayerDegree_append]; omega)
    (by change v.factor.degree + 1 + (b.factor.degree + v.factor.degree + 1 + 0) ≤ _; omega)
    (hbound _ (by
      intro a ha
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
      tauto))
    (hbound _ (by intro a ha; simp at ha; tauto))
    (by
      intro ξ
      change v.factor.value _ * sourceScalarWord (as ++ [v]) ξ = _
      rw [sourceScalarWord_append, hscalar]
      simp only [sourceScalarWord, List.map_cons, List.map_nil, complexSourceWordValue, mul_one]
      rfl)
    j s (by
      obtain ⟨a, ha, hs, hja⟩ := hang
      exact ⟨a, List.mem_cons_of_mem _ (List.mem_append_left _ ha), hs, hja⟩)
      ⟨b.mul v, by simp, hbvs, hj⟩
  have hne : as ≠ [] := by
    intro he
    obtain ⟨a, ha, _, _⟩ := hang
    rw [he] at ha
    exact List.not_mem_nil ha
  have hU := sourceProjectionWord_isTraceClass Ω hfinite as hne
  let H := 1 + v.symbol.operator volume
  have hreference : IsTraceClass
      (H * positionProjection Ω * b.symbol.operator volume * H * positionProjection Ω) := by
    have he : H * positionProjection Ω * b.symbol.operator volume * H * positionProjection Ω =
        H * (sourceProjectionWord Ω [b] + sourceProjectionWord Ω [b.mul v]) := by
      change H * positionProjection Ω * b.symbol.operator volume * (1 + v.symbol.operator volume) *
        positionProjection Ω = _
      simp only [sourceProjectionWord, sourceProjectionLetters, List.map_cons, List.map_nil,
        projectionWord, symbolProjectionLetter, b.mul_operator v, mul_add, add_mul, mul_one,
        mul_assoc]
    rw [he]
    exact ((sourceProjectionCorner_isTraceClass Ω hfinite b).add
      (sourceProjectionCorner_isTraceClass Ω hfinite (b.mul v))).comp_left H
  let A := H * sourceProjectionWord Ω as * H * positionProjection Ω -
    H * positionProjection Ω * b.symbol.operator volume * H * positionProjection Ω
  have hA : IsTraceClass A := (((hU.comp_left H).comp_right H).comp_right _).sub hreference
  have hAP : A * positionProjection Ω = A := by
    dsimp only [A]
    simp only [sub_mul, mul_assoc, positionProjection_idempotent]
  have htrace : operatorTrace A = operatorTrace (positionProjection Ω * A) := by
    have h := operatorTrace_cyclic hA (positionProjection Ω)
    change operatorTrace (positionProjection Ω * A) = operatorTrace (A * positionProjection Ω) at h
    rw [hAP] at h
    exact h.symm
  dsimp only at h00 h10 h01 h11 ⊢
  refine ⟨hA, ?_⟩
  change ‖operatorTrace A‖ ≤ _
  rw [htrace]
  change ‖operatorTrace (positionProjection Ω *
    ((1 + v.symbol.operator volume) * sourceProjectionWord Ω as * (1 + v.symbol.operator volume) *
      positionProjection Ω - (1 + v.symbol.operator volume) * positionProjection Ω *
        b.symbol.operator volume * (1 + v.symbol.operator volume) * positionProjection Ω))‖ ≤ _
  rw [source_unit_weighted_cyclic_expansion,
    operatorTrace_add ((h00.1.add h10.1).add h01.1) h11.1,
    operatorTrace_add (h00.1.add h10.1) h01.1, operatorTrace_add h00.1 h10.1]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
      ((add_le_add (add_le_add (add_le_add h00.2 h10.2) h01.2) h11.2).trans_eq (by ring))

end HighDimensionalNeumannPolya

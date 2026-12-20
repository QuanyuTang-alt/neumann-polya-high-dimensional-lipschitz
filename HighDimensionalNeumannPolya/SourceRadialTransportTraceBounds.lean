module

public import HighDimensionalNeumannPolya.FreeRadialCorrectionWords
public import HighDimensionalNeumannPolya.SourceRadialTransportProfileList
public import HighDimensionalNeumannPolya.SourceRadialTraceBounds

/-!
The complete genuine relative transport correction is bounded by C B.
The constant is an explicit finite sum, independent of dimension and
domain. No estimate on the correction is a hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceRadialRelativeWordTrace (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (as : List SourceRadialLetter) : ℂ :=
  operatorTrace (sourceRadialWordOperator Ω v τ hτ as) - sourceRadialFreeWordTrace Ω v as

theorem sourceRadialRelativeWordTrace_cons_cons (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a b : SourceRadialLetter) (as : List SourceRadialLetter) :
    sourceRadialRelativeWordTrace Ω v τ hτ (a :: b :: as) =
      sourceRadialRelativeTrace Ω v τ hτ a b as := rfl

theorem sourceRadialRelativeTransportCorrection_words (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {v t : ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    (a b : SourceRadialLetter) (as : List SourceRadialLetter)
    (ha : v + a.weight.radius ≤ t)
    (hs : ∀ q ∈ b :: as, v + q.weight.derivative.radius ≤ t) :
    sourceRadialRelativeTransportCorrection Ω v t τ hτ a b as =
      ((sourceRadialCorrectionWords a (b :: as)).map
        (sourceRadialRelativeWordTrace Ω v τ hτ)).sum +
          operatorTrace (sourceRadialDisplacementSum Ω v t τ hτ a (b :: as)) := by
  have hsum := operatorTrace_list_sum (sourceRadialCorrectionWords a (b :: as))
    (sourceRadialWordOperator Ω v τ hτ) (by
      intro w hw
      apply sourceRadialWord_isTraceClass_of_length Ω hfinite v hτ w
      rw [sourceRadialCorrectionWords_length a (b :: as) w hw]
      simp only [List.length_cons]
      omega)
  have hdisp := operatorTrace_list_sum (firstWordDescriptors (b :: as))
    (sourceRadialEndpointDisplacement Ω v t τ hτ a) (by
      intro s hmem
      apply sourceRadialEndpointDisplacement_isTraceClass Ω hfinite hτ a s ha
      apply hs s.edge
      rw [← firstWordDescriptors_spec (b :: as) s hmem]
      simp [FirstWordDescriptor.word])
  have he (ws : List (List SourceRadialLetter)) :
      (ws.map (fun w => operatorTrace (sourceRadialWordOperator Ω v τ hτ w))).sum -
        (ws.map (sourceRadialFreeWordTrace Ω v)).sum =
          (ws.map (sourceRadialRelativeWordTrace Ω v τ hτ)).sum := by
    induction ws with
    | nil => simp only [List.map_nil, List.sum_nil, sub_zero]
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, sourceRadialRelativeWordTrace]
      linear_combination ih
  have hdc : IsTraceClass (sourceRadialDisplacementSum Ω v t τ hτ a (b :: as)) := hdisp.1
  unfold sourceRadialRelativeTransportCorrection
  rw [sourceRadialTransportCorrection_words, operatorTrace_add hsum.1 hdc,
    hsum.2, sourceRadialFreeTransportCorrection_words]
  rw [show ∀ x y z : ℂ, x + z - y = (x - y) + z from by intros; abel, he]

def sourceRadialTransportTraceBudget (T : ℝ) (τ : ℝ≥0)
    (a : SourceRadialLetter) (as : List SourceRadialLetter) : ℝ :=
  ((sourceRadialCorrectionWords a as).map
    (sourceRadialRelativeTraceBudget T τ (sourceRadialTransportProfileList (a :: as)))).sum +
      sourceRadialDisplacementSumConstant T τ (sourceRadialTransportProfileList (a :: as)) a as

theorem finiteScalar_sum_bound {β : Type*} (ws : List β) (f : β → ℂ)
    (C : β → ℝ) (B : ℝ) (hf : ∀ w ∈ ws, ‖f w‖ ≤ C w * B) :
    ‖(ws.map f).sum‖ ≤ (ws.map C).sum * B := by
  induction ws with
  | nil => simp only [List.map_nil, List.sum_nil, norm_zero, zero_mul, le_refl]
  | cons w ws ih =>
    have hw := hf w List.mem_cons_self
    have ht := ih (fun q hq => hf q (List.mem_cons_of_mem w hq))
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hw ht)

theorem uniform_sourceRadialTransportCorrection {T : ℝ} (hT : 0 ≤ T) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ a b : SourceRadialLetter, ∀ as : List SourceRadialLetter,
            (∀ u ∈ sourceRadialTransportProfileList (a :: b :: as), v + u.radius ≤ t) →
              v + (radialEndpointCutoff
                (sourceRadialTransportProfileList (a :: b :: as))).radius ≤ t →
                  ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                    ‖sourceRadialRelativeTransportCorrection Ω v t τ hτ a b as‖ ≤
                      sourceRadialTransportTraceBudget T τ a (b :: as) *
                        relativeHeatMass Ω hfinite := by
  obtain ⟨DR, hDR⟩ := uniform_sourceRadialRelativeTrace hT
  obtain ⟨DD, hDD⟩ := uniform_sourceRadialDisplacementSum (T := T)
  refine ⟨max DR DD, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v a b as hu hC τ hτ
  let us := sourceRadialTransportProfileList (a :: b :: as)
  have ha := sourceRadialTransportProfileList_mem (a :: b :: as) a List.mem_cons_self
  have hs (q : SourceRadialLetter) (hq : q ∈ b :: as) :=
    sourceRadialTransportProfileList_mem (a :: b :: as) q (List.mem_cons_of_mem a hq)
  have hbound (w : List SourceRadialLetter) (hw : w ∈ sourceRadialCorrectionWords a (b :: as)) :
      ‖sourceRadialRelativeWordTrace Ω v τ hτ w‖ ≤
        sourceRadialRelativeTraceBudget T τ us w * relativeHeatMass Ω hfinite := by
    have hn : 2 ≤ w.length := by
      rw [sourceRadialCorrectionWords_length a (b :: as) w hw]
      simp only [List.length_cons]
      omega
    have hm := sourceRadialCorrectionWords_profiles a (b :: as) w hw
    cases w with
    | nil => simp only [List.length_nil] at hn; omega
    | cons x xs =>
      cases xs with
      | nil => simp only [List.length_cons, List.length_nil] at hn; omega
      | cons y ys =>
        exact hDR d ((le_max_left DR DD).trans hd) Ω hfinite hpos t ht htT v us
          x y ys hm hu hC τ hτ
  have hr := finiteScalar_sum_bound (sourceRadialCorrectionWords a (b :: as))
    (sourceRadialRelativeWordTrace Ω v τ hτ)
    (sourceRadialRelativeTraceBudget T τ us) (relativeHeatMass Ω hfinite) hbound
  have hd := hDD d ((le_max_right DR DD).trans hd) Ω hfinite hpos t ht htT v us a (b :: as)
    ha.1 (fun q hq => ⟨(hs q hq).1, (hs q hq).2.1⟩) hu hC τ hτ
  rw [sourceRadialRelativeTransportCorrection_words Ω hfinite hτ a b as
    (hu _ ha.1) (fun q hq => hu _ (hs q hq).2.1)]
  exact (norm_add_le _ _).trans (by
    simpa only [sourceRadialTransportTraceBudget, add_mul] using add_le_add hr hd)

end HighDimensionalNeumannPolya

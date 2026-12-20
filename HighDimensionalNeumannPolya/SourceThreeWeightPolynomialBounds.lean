module

public import HighDimensionalNeumannPolya.SourceThreeWeightScaling

/-!
One dimension threshold precedes every source bound C >= 1. The four
actual Hilbert--Schmidt products and both actual linear traces have
explicit fifth-power dependence on C. No threshold is chosen after a
boundary parameter has been fixed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

set_option maxHeartbeats 800000 in
theorem uniform_source_three_weight_polynomial_bounds (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∀ C : ℝ, 1 ≤ C →
        ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
          0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
            ∀ a x h f v : SupportedComplexSourceFactor ε t d,
              a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
                f.factor.degree ≤ N → v.factor.degree ≤ N →
                  a.factor.bound ≤ C → x.factor.bound ≤ C → h.factor.bound ≤ C →
                    f.factor.bound ≤ C → v.factor.bound ≤ C →
                      ∀ s w : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                        ComplexPhysicalBandSupported w v.factor.value →
                          ∀ j : ℕ, j ≤ s.card → j ≤ w.card → ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
                            (∀ k, IsHilbertSchmidt (sourceFiniteHSProducts Ω hτ a x h f v k)) ∧
                            (∀ k, IsTraceClass (sourceFiniteTraceProducts Ω hτ a x h v k)) ∧
                            (∑ k, hilbertSchmidtNorm (sourceFiniteHSProducts Ω hτ a x h f v k)) ≤
                              Q * C ^ 5 * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                                Real.sqrt (relativeHeatMass Ω hfinite) ∧
                            (∑ k, ‖operatorTrace (sourceFiniteTraceProducts Ω hτ a x h v k)‖) ≤
                              Q * C ^ 5 * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
                                relativeHeatMass Ω hfinite := by
  obtain ⟨Q, hQ, D, hD, h₀⟩ :=
    uniform_source_three_weight_finite_products ε (C := 4) hT (by norm_num) N
  refine ⟨256 * Q, by positivity, D, hD, ?_⟩
  intro d hd C hC Ω hfinite hpos t ht htT a x h f v ha hx hh hf hv haC hxC hhC hfC hvC
    s w hsa hsv j hj hjw τ hτ
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let n (b : SupportedComplexSourceFactor ε t d) := b.scale ((C⁻¹ : ℝ) : ℂ)
  let r (i : Fin 4) : ℂ := ((i.val + 1 : ℕ) : ℂ)
  have hnormr (i : Fin 4) : ‖r i‖ ≤ 4 := by
    dsimp only [r]
    rw [Complex.norm_natCast]
    exact_mod_cast (show i.val + 1 ≤ 4 by omega)
  have hb (b : SupportedComplexSourceFactor ε t d) (hbC : b.factor.bound ≤ C) (i : Fin 4) :
      ((n b).scale (r i)).factor.bound ≤ 4 := by
    change ‖r i‖ * (n b).factor.bound ≤ 4
    exact (mul_le_mul (hnormr i) (b.normalized_bound hCpos hbC)
      (n b).factor.bound_nonneg (by norm_num)).trans_eq (by ring)
  let A (i : Fin 4) := sourceFiniteHSProducts Ω hτ
    ((n a).scale (r i)) ((n x).scale (r i)) ((n h).scale (r i))
      ((n f).scale (r i)) ((n v).scale (r i))
  let B (i : Fin 4) := sourceFiniteTraceProducts Ω hτ
    ((n a).scale (r i)) ((n x).scale (r i)) ((n h).scale (r i)) ((n v).scale (r i))
  have hs (i : Fin 4) := h₀ d hd Ω hfinite hpos t ht htT
    ((n a).scale (r i)) ((n x).scale (r i)) ((n h).scale (r i))
      ((n f).scale (r i)) ((n v).scale (r i))
      ha hx hh hf hv (hb a haC i) (hb x hxC i) (hb h hhC i) (hb f hfC i) (hb v hvC i)
      s w ((n a).scale_band (r i) (a.scale_band _ hsa))
        ((n v).scale_band (r i) (v.scale_band _ hsv)) j hj hjw τ hτ
  have hA (i : Fin 4) (k : Fin 4) : IsHilbertSchmidt (A i k) := by
    have hi := hs i
    dsimp only at hi
    fin_cases k
    · exact hi.1
    · exact hi.2.1
    · exact hi.2.2.1
    · exact hi.2.2.2.1
  have hB (i : Fin 4) (k : Fin 2) : IsTraceClass (B i k) := by
    have hi := hs i
    dsimp only at hi
    fin_cases k
    · exact hi.2.2.2.2.1
    · exact hi.2.2.2.2.2.1
  have hAb (i : Fin 4) : (∑ k, hilbertSchmidtNorm (A i k)) ≤
      Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
        Real.sqrt (relativeHeatMass Ω hfinite) := by
    have hi := (hs i).2.2.2.2.2.2.1
    simpa only [A, sourceFiniteHSProducts, Fin.sum_univ_four, Matrix.cons_val, add_assoc] using hi
  have hBb (i : Fin 4) : (∑ k, ‖operatorTrace (B i k)‖) ≤
      Q * Real.exp (-sourceColumnWordRate ε * (j : ℝ)) *
        relativeHeatMass Ω hfinite := by
    have hi := (hs i).2.2.2.2.2.2.2
    simpa only [B, sourceFiniteTraceProducts, Fin.sum_univ_two, Matrix.cons_val] using hi
  have hrecover (b : SupportedComplexSourceFactor ε t d) :
      ((n b).scale (C : ℂ)).symbol.operator volume = b.symbol.operator volume := by
    rw [(n b).scale_operator]
    exact b.normalized_scale_operator hCpos
  have hreA := sourceFiniteHSProducts_congr_operators Ω hτ
    ((n a).scale (C : ℂ)) ((n x).scale (C : ℂ)) ((n h).scale (C : ℂ))
      ((n f).scale (C : ℂ)) ((n v).scale (C : ℂ)) a x h f v
      (hrecover a) (hrecover x) (hrecover h) (hrecover f) (hrecover v)
  have hreB := sourceFiniteTraceProducts_congr_operators Ω hτ
    ((n a).scale (C : ℂ)) ((n x).scale (C : ℂ)) ((n h).scale (C : ℂ))
      ((n v).scale (C : ℂ)) a x h v
      (hrecover a) (hrecover x) (hrecover h) (hrecover v)
  have heA (k : Fin 4) : sourceFiniteHSProducts Ω hτ a x h f v k =
      ∑ i : Fin 4, sourceScaleCoefficient (C : ℂ) i • A i k := by
    rw [← hreA]
    exact sourceFiniteHSProducts_scale_reconstruction Ω hτ (n a) (n x) (n h) (n f) (n v) _ k
  have heB (k : Fin 2) : sourceFiniteTraceProducts Ω hτ a x h v k =
      ∑ i : Fin 4, sourceScaleCoefficient (C : ℂ) i • B i k := by
    rw [← hreB]
    exact sourceFiniteTraceProducts_scale_reconstruction Ω hτ (n a) (n x) (n h) (n v) _ k
  have hAS := sourceScale_hilbertSchmidt_sum_bound hC A hA hAb
  have hBS := sourceScale_trace_sum_bound hC B hB hBb
  simp only [← heA] at hAS
  simp only [← heB] at hBS
  exact ⟨hAS.1, hBS.1, hAS.2.trans_eq (by ring), hBS.2.trans_eq (by ring)⟩

end HighDimensionalNeumannPolya

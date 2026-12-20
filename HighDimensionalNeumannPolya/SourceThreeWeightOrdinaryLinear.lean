module

public import HighDimensionalNeumannPolya.SourceUnitWeightedCyclic

/-!
The ordinary part of the actual weighted linear trace. The two
quadratic scalar products and the cubic scalar product are bundled
as actual supported source factors before the cyclic estimates apply.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem source_three_weight_ordinary_linear_algebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P U V K F B₁ B₂ B₃ : H →L[ℂ] H) (hPP : P * P = P)
    (h₁ : B₁ = V * U) (h₂ : B₂ = U * V) (h₃ : B₃ = U * K * U) :
    F * P * (threeWeightNumerator P U V K 0 * P -
        P * threeWeightReference U V K) * F * P =
      (F * (P * V * (P * U * P)) * F * P - F * P * B₁ * F * P) +
      (F * (P * U * (P * V * P)) * F * P - F * P * B₂ * F * P) -
      (F * (P * U * (P * K * (P * U * P))) * F * P - F * P * B₃ * F * P) := by
  rw [h₁, h₂, h₃]
  have hFPP : F * P * P = F * P := by rw [mul_assoc, hPP]
  simp only [threeWeightNumerator, threeWeightReference, add_zero, mul_add, add_mul,
    mul_sub, sub_mul, ← mul_assoc, hFPP]
  abel

theorem uniform_source_three_weight_ordinary_linear (ε : ℝ≥0) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ Ω : Opens (Point d), ∀ hfinite : volume (Ω : Set (Point d)) < ∞,
        0 < volume (Ω : Set (Point d)) → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          ∀ a x h v : SupportedComplexSourceFactor ε t d,
            a.factor.degree ≤ N → x.factor.degree ≤ N → h.factor.degree ≤ N →
              v.factor.degree ≤ N → a.factor.bound ≤ C → x.factor.bound ≤ C →
                h.factor.bound ≤ C → v.factor.bound ≤ C →
                  ∀ s : Finset (Fin d), ComplexPhysicalBandSupported s a.factor.value →
                    ∀ j : ℕ, j ≤ s.card →
                      let P := positionProjection Ω
                      let H := 1 + v.symbol.operator volume
                      let O := threeWeightNumerator P (a.symbol.operator volume)
                        (x.symbol.operator volume) (h.symbol.operator volume) 0
                      let ν := threeWeightReference (a.symbol.operator volume)
                        (x.symbol.operator volume) (h.symbol.operator volume)
                      let A := H * P * (O * P - P * ν) * H * P
                      IsTraceClass A ∧ ‖operatorTrace A‖ ≤
                        Q * Real.exp (-sourceLayerWordRate ε * (j : ℝ)) *
                          relativeHeatMass Ω hfinite := by
  let C' := C + 2 * C * C + 4 * C * C * C
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have hCC' : C ≤ C' :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * C * C)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * C * C * C))
  have h₂C : 2 * C * C ≤ C' :=
    (le_add_of_nonneg_left hC).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * C * C * C))
  have h₃C : 4 * C * C * C ≤ C' := le_add_of_nonneg_left (by positivity)
  obtain ⟨Q, hQ, D, h₀⟩ :=
    uniform_source_unit_weighted_cyclic_difference ε hT hC' (3 * (N + 1)) 3
  refine ⟨3 * Q, by positivity, D, ?_⟩
  intro d hd Ω hfinite hpos t ht htT a x h v ha hx hh hv haC hxC hhC hvC s hsa j hj
  have hbound (ws : List (SupportedComplexSourceFactor ε t d))
      (hw : ∀ b ∈ ws, b = a ∨ b = x ∨ b = h) :
      ∀ b ∈ ws, b.factor.bound ≤ C' := by
    intro b hb
    rcases hw b hb with rfl | rfl | rfl
    · exact haC.trans hCC'
    · exact hxC.trans hCC'
    · exact hhC.trans hCC'
  have hquad (b c : SupportedComplexSourceFactor ε t d)
      (hb : b.factor.bound ≤ C) (hc : c.factor.bound ≤ C) :
      (b.mul c).factor.bound ≤ 2 * C * C :=
    mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hc c.factor.bound_nonneg (by positivity)
  have hcubic : ((a.mul h).mul a).factor.bound ≤ C' := by
    change 2 * (2 * a.factor.bound * h.factor.bound) * a.factor.bound ≤ C'
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left (hquad a h haC hhC) (by norm_num))
      haC a.factor.bound_nonneg (by positivity)).trans_eq (by ring)).trans h₃C
  have h₁ := h₀ d hd Ω hfinite hpos t ht htT [x, a]
    (by simp) (by simp only [sourceCyclicLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto)) (x.mul a) v
    (by change x.factor.degree + a.factor.degree ≤ _; omega) (by omega)
    ((hquad x a hxC haC).trans h₂C) (hvC.trans hCC')
    (by intro ξ; simp only [sourceScalarWord, List.map_cons, List.map_nil,
      complexSourceWordValue, mul_one]; rfl) j s ⟨a, by simp, hsa, hj⟩
      (by
        intro y hy
        change x.factor.value y * a.factor.value y = 0
        rw [hsa y hy, mul_zero]) hj
  have h₂ := h₀ d hd Ω hfinite hpos t ht htT [a, x]
    (by simp) (by simp only [sourceCyclicLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto)) (a.mul x) v
    (by change a.factor.degree + x.factor.degree ≤ _; omega) (by omega)
    ((hquad a x haC hxC).trans h₂C) (hvC.trans hCC')
    (by intro ξ; simp only [sourceScalarWord, List.map_cons, List.map_nil,
      complexSourceWordValue, mul_one]; rfl) j s ⟨a, by simp, hsa, hj⟩
      (a.mul_band_left x hsa) hj
  have h₃ := h₀ d hd Ω hfinite hpos t ht htT [a, h, a]
    (by simp) (by simp only [sourceCyclicLayerDegree]; omega)
    (hbound _ (by intro b hb; simp at hb; tauto)) ((a.mul h).mul a) v
    (by change a.factor.degree + h.factor.degree + a.factor.degree ≤ _; omega) (by omega)
    hcubic (hvC.trans hCC')
    (by intro ξ; simp only [sourceScalarWord, List.map_cons, List.map_nil,
      complexSourceWordValue, mul_one]
        change a.factor.value _ * (h.factor.value _ * a.factor.value _) =
          (a.factor.value _ * h.factor.value _) * a.factor.value _
        exact (mul_assoc _ _ _).symm) j s ⟨a, by simp, hsa, hj⟩
      ((a.mul h).mul_band_left a (a.mul_band_left h hsa)) hj
  have he₃ : ((a.mul h).mul a).symbol.operator volume =
      a.symbol.operator volume * h.symbol.operator volume * a.symbol.operator volume := by
    rw [(a.mul h).mul_operator a, a.mul_operator h]
  have he := source_three_weight_ordinary_linear_algebra (positionProjection Ω)
    (a.symbol.operator volume) (x.symbol.operator volume) (h.symbol.operator volume)
    (1 + v.symbol.operator volume) ((x.mul a).symbol.operator volume)
    ((a.mul x).symbol.operator volume) (((a.mul h).mul a).symbol.operator volume)
    (positionProjection_idempotent Ω) (x.mul_operator a) (a.mul_operator x) he₃
  dsimp only at h₁ h₂ h₃ ⊢
  change _ = (1 + v.symbol.operator volume) * sourceProjectionWord Ω [x, a] *
    (1 + v.symbol.operator volume) * positionProjection Ω -
      (1 + v.symbol.operator volume) * positionProjection Ω * (x.mul a).symbol.operator volume *
        (1 + v.symbol.operator volume) * positionProjection Ω +
    ((1 + v.symbol.operator volume) * sourceProjectionWord Ω [a, x] *
      (1 + v.symbol.operator volume) * positionProjection Ω -
        (1 + v.symbol.operator volume) * positionProjection Ω * (a.mul x).symbol.operator volume *
          (1 + v.symbol.operator volume) * positionProjection Ω) -
    ((1 + v.symbol.operator volume) * sourceProjectionWord Ω [a, h, a] *
      (1 + v.symbol.operator volume) * positionProjection Ω -
        (1 + v.symbol.operator volume) * positionProjection Ω * ((a.mul h).mul a).symbol.operator volume *
          (1 + v.symbol.operator volume) * positionProjection Ω) at he
  rw [he]
  refine ⟨(h₁.1.add h₂.1).sub h₃.1, ?_⟩
  rw [operatorTrace_sub_traceClass (h₁.1.add h₂.1) h₃.1, operatorTrace_add h₁.1 h₂.1]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h₁.2 h₂.2) h₃.2).trans_eq (by ring))

end HighDimensionalNeumannPolya

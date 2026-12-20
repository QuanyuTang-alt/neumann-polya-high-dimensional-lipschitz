module

public import HighDimensionalNeumannPolya.SourceLayerSupremum
public import HighDimensionalNeumannPolya.SupportedIntersection

/-!
Actual complex source endpoints on X ≥ -1. Translation of the shell
parameter puts both endpoints in the previously proved intersection.
The overlap has three independent bounds: Gaussian intersection mass,
the left endpoint mass, and the right endpoint mass.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceEndpointOverlap (f g : Point d → ℂ) (v ξ : Point d) : ℝ :=
  ‖f (physicalMomentum ξ)‖ ^ 2 * ‖g (physicalMomentum (ξ + v))‖ ^ 2

theorem sourceEndpointOverlap_nonneg (f g : Point d → ℂ) (v ξ : Point d) :
    0 ≤ sourceEndpointOverlap f g v ξ :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem measurable_sourceEndpointOverlap {f g : Point d → ℂ}
    (hf : Continuous f) (hg : Continuous g) (v : Point d) :
    Measurable (sourceEndpointOverlap f g v) := by
  have hp : Continuous (physicalMomentum (d := d)) := by
    unfold physicalMomentum
    fun_prop
  exact (((hf.comp hp).norm.pow 2).mul
    (((hg.comp hp).comp (continuous_id.add continuous_const)).norm.pow 2)).measurable

theorem sourceEndpointOverlap_le_intersection {ε : ℝ≥0} {t A B : ℝ}
    {f g : Point d → ℂ} (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g)
    (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hf : ∀ ξ, ‖f (physicalMomentum ξ)‖ ≤ A)
    (hg : ∀ ξ, ‖g (physicalMomentum ξ)‖ ≤ B) (v ξ : Point d) :
    sourceEndpointOverlap f g v ξ ≤
      A ^ 2 * B ^ 2 * frozenIntersectionIndicator ε (t + 1) v ξ := by
  by_cases hx : ξ ∈ frozenSupportIntersection ε (t + 1) v
  · rw [frozenIntersectionIndicator, indicator_of_mem hx, mul_one]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hf ξ) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hg (ξ + v)) 2)
      (sq_nonneg _) (sq_nonneg _)
  · have hx' : frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ < 0 ∨
        frozenXSymbol ε ((d : ℝ) / 2) (t + 1) (ξ + v) < 0 := by
      change ¬ (0 ≤ frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ ∧
        0 ≤ frozenXSymbol ε ((d : ℝ) / 2) (t + 1) (ξ + v)) at hx
      by_cases hfirst : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) (t + 1) ξ
      · exact Or.inr (lt_of_not_ge (fun hsecond => hx ⟨hfirst, hsecond⟩))
      · exact Or.inl (lt_of_not_ge hfirst)
    rw [frozenIntersectionIndicator, indicator_of_notMem hx, mul_zero]
    rcases hx' with hx' | hx'
    · have hz : f (physicalMomentum ξ) = 0 := by
        apply hsf
        rw [physicalXSymbol_physicalMomentum]
        unfold frozenXSymbol at hx' ⊢
        linarith only [hx']
      simp only [sourceEndpointOverlap, hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
        zero_mul, le_refl]
    · have hz : g (physicalMomentum (ξ + v)) = 0 := by
        apply hsg
        rw [physicalXSymbol_physicalMomentum]
        unfold frozenXSymbol at hx' ⊢
        linarith only [hx']
      simp only [sourceEndpointOverlap, hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero, le_refl]

theorem integrable_sourceEndpointOverlap {f g : Point d → ℂ} {B : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun ξ => ‖f (physicalMomentum ξ)‖ ^ 2))
    (_hB : 0 ≤ B) (hb : ∀ ξ, ‖g (physicalMomentum ξ)‖ ≤ B) (v : Point d) :
    Integrable (sourceEndpointOverlap f g v) := by
  apply (hi.const_mul (B ^ 2)).mono'
  · exact (measurable_sourceEndpointOverlap hf hg v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sourceEndpointOverlap_nonneg f g v ξ)]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hb (ξ + v)) 2) (sq_nonneg _)).trans_eq
          (mul_comm _ _)

theorem integral_sourceEndpointOverlap_le_left {f g : Point d → ℂ} {B : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun ξ => ‖f (physicalMomentum ξ)‖ ^ 2))
    (hB : 0 ≤ B) (hb : ∀ ξ, ‖g (physicalMomentum ξ)‖ ≤ B) (v : Point d) :
    (∫ ξ, sourceEndpointOverlap f g v ξ) ≤
      B ^ 2 * (∫ ξ, ‖f (physicalMomentum ξ)‖ ^ 2) := by
  rw [← integral_const_mul]
  apply integral_mono (integrable_sourceEndpointOverlap hf hg hi hB hb v)
    (hi.const_mul (B ^ 2))
  intro ξ
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hb (ξ + v)) 2) (sq_nonneg _)).trans_eq
      (mul_comm _ _)

theorem integral_sourceEndpointOverlap_le_right {f g : Point d → ℂ} {A : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun ξ => ‖g (physicalMomentum ξ)‖ ^ 2))
    (_hA : 0 ≤ A) (ha : ∀ ξ, ‖f (physicalMomentum ξ)‖ ≤ A) (v : Point d) :
    (∫ ξ, sourceEndpointOverlap f g v ξ) ≤
      A ^ 2 * (∫ ξ, ‖g (physicalMomentum ξ)‖ ^ 2) := by
  have his := hi.comp_add_right v
  have henv := his.const_mul (A ^ 2)
  have hov : Integrable (sourceEndpointOverlap f g v) := by
    apply henv.mono'
    · exact (measurable_sourceEndpointOverlap hf hg v).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sourceEndpointOverlap_nonneg f g v ξ)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (ha ξ) 2) (sq_nonneg _)
  have hm := integral_mono hov henv (fun ξ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha ξ) 2) (sq_nonneg _))
  rw [integral_const_mul, show (∫ ξ : Point d, ‖g (physicalMomentum (ξ + v))‖ ^ 2) =
    ∫ ξ : Point d, ‖g (physicalMomentum ξ)‖ ^ 2 from
      integral_add_right_eq_self (fun ξ : Point d => ‖g (physicalMomentum ξ)‖ ^ 2) v] at hm
  exact hm

theorem normalized_sourceEndpointOverlap_le_intersection
    {ε : ℝ≥0} {t A B : ℝ} {f g : Point d → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hsf : ComplexPhysicalSourceSupported ε t f)
    (hsg : ComplexPhysicalSourceSupported ε t g)
    (hi : Integrable (fun ξ => ‖f (physicalMomentum ξ)‖ ^ 2))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ ξ, ‖f (physicalMomentum ξ)‖ ≤ A)
    (hb : ∀ ξ, ‖g (physicalMomentum ξ)‖ ≤ B)
    (hp : 2 * (|t + 1 + 800 * (ε : ℝ) ^ 2| + 40 * ε +
      1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (hw : 0 ≤ weyl d 1 ((d : ℝ) / 2)) (v : Point d) :
    (∫ ξ, sourceEndpointOverlap f g v ξ) / weyl d 1 ((d : ℝ) / 2) ≤
      A ^ 2 * B ^ 2 *
        ((∫ ξ, frozenIntersectionIndicator ε (t + 1) v ξ) / weyl d 1 ((d : ℝ) / 2)) := by
  have hm := integral_mono (integrable_sourceEndpointOverlap hf hg hi hB hb v)
    ((integrable_frozenIntersectionIndicator ε (t + 1) hp v).const_mul (A ^ 2 * B ^ 2))
    (sourceEndpointOverlap_le_intersection hsf hsg hA hB ha hb v)
  rw [integral_const_mul] at hm
  exact (div_le_div_of_nonneg_right hm hw).trans_eq (by rw [mul_div_assoc])

theorem le_exponential_geometric_mean {x K a b : ℝ}
    (hx : 0 ≤ x) (hK : 0 ≤ K)
    (ha : x ≤ K * Real.exp a) (hb : x ≤ K * Real.exp b) :
    x ≤ K * Real.exp ((a + b) / 2) := by
  have hm := mul_le_mul ha hb hx (mul_nonneg hK (Real.exp_pos _).le)
  have he : (K * Real.exp ((a + b) / 2)) ^ 2 =
      (K * Real.exp a) * (K * Real.exp b) := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
      show (a + b) / 2 + (a + b) / 2 = a + b by ring, Real.exp_add]
    ring
  have hsq : x ^ 2 ≤ (K * Real.exp ((a + b) / 2)) ^ 2 := by
    rw [he, pow_two]
    exact hm
  exact (sq_le_sq₀ hx (mul_nonneg hK (Real.exp_pos _).le)).mp hsq

end HighDimensionalNeumannPolya

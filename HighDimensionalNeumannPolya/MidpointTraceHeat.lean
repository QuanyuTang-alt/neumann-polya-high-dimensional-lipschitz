module

public import HighDimensionalNeumannPolya.WeightedDoubleTrace

/-!
The scalar double-commutator trace is bounded by the actual midpoint
kernel mass. Polynomial localization retains the relative heat factor.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def midpointKernelDensity (Ω : Opens (Point d)) (N n : ℕ) (t : ℝ)
    (z : Point d × Point d) : ℝ :=
  shellOverlapProfile t N (z.2 - z.1) z.1 *
    momentumLength (z.2 - z.1) ^ (2 * n) * ‖positionKernel Ω z.1 z.2‖ ^ 2

theorem midpointKernelDensity_nonneg (Ω : Opens (Point d)) (N n : ℕ) (t : ℝ)
    (z : Point d × Point d) : 0 ≤ midpointKernelDensity Ω N n t z :=
  mul_nonneg (mul_nonneg (shellOverlapProfile_nonneg t N _ _)
    (pow_nonneg (momentumLength_nonneg _) _)) (sq_nonneg _)

theorem measurable_midpointKernelDensity (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (N n : ℕ) (t : ℝ) :
    Measurable (midpointKernelDensity Ω N n t) := by
  have hx : Continuous (fun z : Point d × Point d => shellX d t z.1) :=
    (continuous_shellX d t).comp continuous_fst
  have hy : Continuous (fun z : Point d × Point d => shellX d t z.2) :=
    (continuous_shellX d t).comp continuous_snd
  have hs : Measurable (fun z : Point d × Point d =>
      shellOverlapProfile t N (z.2 - z.1) z.1) := by
    have hi : Measurable ({z : Point d × Point d |
        0 < shellX d t z.1 ∧ 0 < shellX d t z.2}.indicator
          (fun z => (1 + shellX d t z.1 + shellX d t z.2) ^ N)) :=
      (((continuous_const.add hx).add hy).pow N).measurable.indicator
      ((isOpen_lt continuous_const hx).measurableSet.inter
        (isOpen_lt continuous_const hy).measurableSet)
    convert hi using 1
    funext z
    simp only [shellOverlapProfile, Set.indicator_apply, Set.mem_ofPred_eq, add_sub_cancel]
  have hr : Measurable (fun z : Point d × Point d =>
      momentumLength (z.2 - z.1) ^ (2 * n)) :=
    ((continuous_momentumLength.comp (continuous_snd.sub continuous_fst)).measurable).pow_const _
  exact (hs.mul hr).mul ((measurable_positionKernel_joint Ω hfinite).norm.pow_const 2)

theorem lintegral_midpointKernelDensity (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (N n : ℕ) (t : ℝ) :
    (∫⁻ z : Point d × Point d, ENNReal.ofReal (midpointKernelDensity Ω N n t z)
      ∂volume.prod volume) = midpointPositionKernelSq Ω N n t := by
  rw [lintegral_prod (fun z : Point d × Point d =>
    ENNReal.ofReal (midpointKernelDensity Ω N n t z)) ((ENNReal.measurable_ofReal.comp
    (measurable_midpointKernelDensity Ω hfinite N n t)).aemeasurable)]
  rfl

theorem integrable_midpointKernelDensity (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (N : ℕ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Integrable (midpointKernelDensity Ω N n t) (volume.prod volume) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_midpointKernelDensity Ω hfinite N n t).aestronglyMeasurable
    (Filter.Eventually.of_forall (midpointKernelDensity_nonneg Ω N n t))).mp
  rw [lintegral_midpointKernelDensity Ω hfinite N n t]
  exact ((midpointPositionKernelSq_heat_le Ω hfinite hpos hd ht ht1 N hn).trans_lt
    ENNReal.ofReal_lt_top).ne

theorem integral_midpointKernelDensity_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (N : ℕ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ z : Point d × Point d, midpointKernelDensity Ω N n t z ∂volume.prod volume) ≤
      (midpointConstant N * Real.exp 1 * midpointHeatConstant n) *
        relativeHeatMass Ω hfinite := by
  have hi := integrable_midpointKernelDensity Ω hfinite hpos hd N hn ht ht1
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (midpointKernelDensity_nonneg Ω N n t))
  rw [lintegral_midpointKernelDensity Ω hfinite N n t] at he
  have hb := midpointPositionKernelSq_heat_le Ω hfinite hpos hd ht ht1 N hn
  rw [← he] at hb
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (integral_nonneg
    (midpointKernelDensity_nonneg Ω N n t))] at hr
  have hc : 0 ≤ midpointConstant N * Real.exp 1 * midpointHeatConstant n *
      domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
        normalizedHeatLoss Ω hfinite (1 / 4) := by
    have hB := relativeHeatMass_nonneg Ω hfinite hpos hd
    have hK := mul_nonneg (mul_nonneg (midpointConstant_pos N).le
      (Real.exp_pos 1).le) (midpointHeatConstant_pos n).le
    simpa only [relativeHeatMass, mul_assoc] using mul_nonneg hK hB
  rw [ENNReal.toReal_ofReal hc] at hr
  simpa only [relativeHeatMass, mul_assoc] using hr

theorem rootProduct_abs_le_sum {k : ℝ → ℝ}
    (hk : ∀ x, |k x| ≤ Real.sqrt x) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |k x * k y| ≤ 1 + x + y := by
  rw [abs_mul]
  have hm := mul_le_mul (hk x) (hk y) (abs_nonneg (k y)) (Real.sqrt_nonneg x)
  apply hm.trans
  nlinarith only [sq_nonneg (Real.sqrt x - Real.sqrt y),
    Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem weightedDoubleTrace_integrand_norm_le
    (Ω : Opens (Point d)) (m : BoundedSymbol (Point d))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (t : ℝ)
    (hloc : ∀ ξ η : Point d, ‖m.symbol η‖ ≤
      S * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ n)
    (z : Point d × Point d) :
    ‖m.symbol z.2 * ((k (shellX d t z.1) * k (shellX d t z.2) *
      momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 : ℝ) : ℂ)‖ ≤
        S * midpointKernelDensity Ω (n + 1) 1 t z := by
  have hn : ‖m.symbol z.2 * ((k (shellX d t z.1) * k (shellX d t z.2) *
      momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 : ℝ) : ℂ)‖ =
      ‖m.symbol z.2‖ * |k (shellX d t z.1) * k (shellX d t z.2)| *
        momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, sq_abs,
      abs_of_nonneg (sq_nonneg ‖positionKernel Ω z.1 z.2‖)]
    ring
  rw [hn]
  by_cases hξ : 0 < shellX d t z.1
  · by_cases hη : 0 < shellX d t z.2
    · have hm := hloc z.1 z.2
      rw [max_eq_left hξ.le, max_eq_left hη.le] at hm
      have hk := rootProduct_abs_le_sum hroot hξ.le hη.le
      have hmem : 0 < shellX d t z.1 ∧ 0 < shellX d t (z.1 + (z.2 - z.1)) := by
        simpa only [add_sub_cancel] using And.intro hξ hη
      rw [midpointKernelDensity, shellOverlapProfile, indicator_of_mem hmem,
        add_sub_cancel]
      calc
        _ ≤ (S * (1 + shellX d t z.1 + shellX d t z.2) ^ n) *
            (1 + shellX d t z.1 + shellX d t z.2) *
            momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hm hk (abs_nonneg _) (by positivity)) (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by rw [pow_succ]; ring
    · rw [h.zero _ (le_of_not_gt hη), mul_zero, abs_zero, mul_zero, zero_mul, zero_mul]
      exact mul_nonneg hS (midpointKernelDensity_nonneg Ω (n + 1) 1 t z)
  · rw [h.zero _ (le_of_not_gt hξ), zero_mul, abs_zero, mul_zero, zero_mul, zero_mul]
    exact mul_nonneg hS (midpointKernelDensity_nonneg Ω (n + 1) 1 t z)

theorem operatorTrace_multiplier_position_double_heat_of_localization
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (m : BoundedSymbol (Point d)) (hi : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2))
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) {S : ℝ} (hS : 0 ≤ S) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hloc : ∀ ξ η : Point d, ‖m.symbol η‖ ≤
      S * (1 + max (shellX d t ξ) 0 + max (shellX d t η) 0) ^ n) :
    ‖operatorTrace (m.operator volume * positionProjection Ω *
      weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t)‖ ≤
      S * (midpointConstant (n + 1) * Real.exp 1 * midpointHeatConstant 1) *
        relativeHeatMass Ω hfinite := by
  rw [operatorTrace_multiplier_position_double_eq_scalar Ω hfinite hpos hd m hi h hk hroot ht ht1]
  apply (norm_integral_le_integral_norm _).trans
  have hi₁ := (multiplier_position_double_pairing_integrable Ω hfinite hpos hd m hi
    h hk hroot ht ht1).norm
  have hi₂ := (integrable_midpointKernelDensity Ω hfinite hpos hd (n + 1)
    (by norm_num : 1 ≤ 1) ht ht1).const_mul S
  apply (integral_mono hi₁ hi₂
    (weightedDoubleTrace_integrand_norm_le Ω m h hroot hS n t hloc)).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (integral_midpointKernelDensity_heat_le Ω hfinite hpos hd (n + 1)
      (by norm_num : 1 ≤ 1) ht ht1) hS).trans_eq (by ring)

end HighDimensionalNeumannPolya

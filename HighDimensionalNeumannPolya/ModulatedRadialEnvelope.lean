module

public import HighDimensionalNeumannPolya.ModulatedSphereEnvelope

/-!
Uniform domination and actual integrability of the modulated radial
envelope, with its exact normalized radial density. Both signs of s
are treated, including radii at which the support is empty.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceSphereEnvelope (ε : ℝ≥0) (t : ℝ) (e : Point d) (a b s : ℝ) : ℝ :=
  ∫ θ : UnitSphere d, supportedSphereWeight ε s t e
    (Real.sqrt ((d : ℝ) / 2 - s)) a b θ ∂sphereAverage d

def modulatedRadialEnvelope (ε : ℝ≥0) (t : ℝ) (e : Point d) (a b s : ℝ) : ℝ :=
  radialDensity ((d : ℝ) / 2) 0 s * sourceSphereEnvelope ε t e a b s

theorem sourceSphereEnvelope_nonneg (ε : ℝ≥0) (t : ℝ)
    (e : Point d) (a b s : ℝ) : 0 ≤ sourceSphereEnvelope ε t e a b s :=
  integral_nonneg (supportedSphereWeight_nonneg ε s t e _ a b)

theorem modulatedRadialEnvelope_nonneg (hd : 0 < d) (ε : ℝ≥0)
    (t : ℝ) (e : Point d) (a b s : ℝ) :
    0 ≤ modulatedRadialEnvelope ε t e a b s :=
  mul_nonneg (radialDensity_nonneg (by positivity : (0 : ℝ) < d / 2) s)
    (sourceSphereEnvelope_nonneg ε t e a b s)

theorem measurable_sourceSphereEnvelope (ε : ℝ≥0) (t : ℝ)
    (e : Point d) (a b : ℝ) :
    Measurable (sourceSphereEnvelope ε t e a b) := by
  have hy : Continuous (fun z : ℝ × UnitSphere d =>
      Real.sqrt ((d : ℝ) / 2 - z.1) • (z.2 : Point d)) := by fun_prop
  have hg := (regularization_continuous ε).comp (momentumToFrequency_continuous.comp hy)
  have hf : Measurable (fun z : ℝ × UnitSphere d =>
      supportedSphereWeight ε z.1 t e (Real.sqrt ((d : ℝ) / 2 - z.1)) a b z.2) := by
    unfold supportedSphereWeight
    exact (Real.continuous_exp.comp
      ((continuous_const.mul (hg.pow 2)).add
        (continuous_const.mul ((hy.inner continuous_const).pow 2)))).measurable.ite
      (measurableSet_le measurable_const
        (((continuous_fst.add continuous_const).add hg).measurable))
      measurable_const
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_modulatedRadialEnvelope (hd : 2 ≤ d)
    (ε : ℝ≥0) (t : ℝ) (e : Point d) (a b : ℝ) :
    Measurable (modulatedRadialEnvelope ε t e a b) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact (measurable_radialDensity (by linarith only [hd']) 0).mul
    (measurable_sourceSphereEnvelope ε t e a b)

theorem sourceSphereEnvelope_eq_zero_of_large_radius (ε : ℝ≥0) {s t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (hs : s < (d : ℝ) / 2)
    (hρ : (d : ℝ) < (Real.sqrt ((d : ℝ) / 2 - s)) ^ 2)
    (e : Point d) (a b : ℝ) :
    sourceSphereEnvelope ε t e a b s = 0 := by
  have hρ2 := Real.sq_sqrt (sub_nonneg.mpr hs.le)
  have hw (θ : UnitSphere d) :
      supportedSphereWeight ε s t e (Real.sqrt ((d : ℝ) / 2 - s)) a b θ = 0 := by
    unfold supportedSphereWeight
    split_ifs with hx
    · have hn : ‖physicalMomentum (momentumToFrequency
          (Real.sqrt ((d : ℝ) / 2 - s) • (θ : Point d)))‖ ^ 2 =
            (Real.sqrt ((d : ℝ) / 2 - s)) ^ 2 := by
        rw [physicalMomentum_momentumToFrequency, norm_smul, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp θ.property, mul_one, sq_abs]
      have hX : 0 ≤ frozenXSymbol ε ((d : ℝ) / 2) t (momentumToFrequency
          (Real.sqrt ((d : ℝ) / 2 - s) • (θ : Point d))) := by
        rw [frozenXSymbol, hn]
        linarith only [hx, hρ2]
      have h := frozenX_support_radius_sq_le ε hp _ hX
      rw [hn] at h
      exfalso
      linarith only [h, hρ]
    · exact rfl
  unfold sourceSphereEnvelope
  simp only [hw, integral_zero]

theorem sourceSphereEnvelope_le (hd : 0 < d) (ε : ℝ≥0) {s t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (hs : s < (d : ℝ) / 2) (e : Point d) (he : ‖e‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : 1600 * (2 * a) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) :
    sourceSphereEnvelope ε t e a b s ≤ sphereJointMomentBound ε a b := by
  by_cases hρ : (Real.sqrt ((d : ℝ) / 2 - s)) ^ 2 ≤ d
  · exact integral_supportedSphereWeight_le hd ε s t e he _ ha hb hsmall hbsmall hρ
  · rw [sourceSphereEnvelope_eq_zero_of_large_radius ε hp hs (lt_of_not_ge hρ) e a b]
    exact sphereJointMomentBound_nonneg ε a b

theorem sourceSphereEnvelope_negative_le (hd : 0 < d) (ε : ℝ≥0) {s t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (hs : s ≤ 0) (ht : 0 ≤ t) (e : Point d) (he : ‖e‖ = 1)
    {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hsmall : 1600 * (2 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) :
    sourceSphereEnvelope ε t e a b s ≤
      Real.exp (2 * k * t ^ 2 - k * s ^ 2) *
        sphereJointMomentBound ε (a + 2 * k) b := by
  by_cases hρ : (Real.sqrt ((d : ℝ) / 2 - s)) ^ 2 ≤ d
  · exact integral_supportedSphereWeight_negative_le hd ε hs ht e he _ ha hb hk
      hsmall hbsmall hρ
  · rw [sourceSphereEnvelope_eq_zero_of_large_radius ε hp
      (hs.trans_lt (by positivity : (0 : ℝ) < d / 2)) (lt_of_not_ge hρ) e a b]
    exact mul_nonneg (Real.exp_pos _).le (sphereJointMomentBound_nonneg ε _ _)

theorem modulatedRadialEnvelope_positive_le (hd : 4 ≤ d) (ε : ℝ≥0) {s t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (hs : 0 ≤ s) (e : Point d) (he : ‖e‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : 1600 * (2 * a) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) :
    modulatedRadialEnvelope ε t e a b s ≤
      sphereJointMomentBound ε a b * Real.exp (-s / 2) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hsp : s < (d : ℝ) / 2
  · have h := mul_le_mul (radialDensity_le_exp
        (by linarith only [hd'] : (2 : ℝ) ≤ d / 2) (le_refl 0) hs)
      (sourceSphereEnvelope_le (by omega : 0 < d) ε hp hsp e he ha hb hsmall hbsmall)
      (sourceSphereEnvelope_nonneg ε t e a b s)
      (by positivity : 0 ≤ Real.exp 0 * Real.exp (-s / 2))
    simpa only [modulatedRadialEnvelope, Real.exp_zero, one_mul, mul_comm] using h
  · rw [modulatedRadialEnvelope, radialDensity, indicator_of_notMem
      (show ¬s < (d : ℝ) / 2 + 0 by simpa only [add_zero] using hsp), zero_mul]
    exact mul_nonneg (sphereJointMomentBound_nonneg ε a b) (Real.exp_pos _).le

theorem modulatedRadialEnvelope_negative_le (hd : 4 ≤ d) (ε : ℝ≥0) {s t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (hs : s ≤ 0) (ht : 0 ≤ t) (e : Point d) (he : ‖e‖ = 1)
    {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hsmall : 1600 * (2 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) :
    modulatedRadialEnvelope ε t e a b s ≤
      (Real.exp (2 * k * t ^ 2) * Real.exp (1 / (2 * k)) *
        sphereJointMomentBound ε (a + 2 * k) b) * Real.exp (-(k / 2) * s ^ 2) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h := mul_le_mul (radialDensity_le_exp_negative
      (by linarith only [hd'] : (2 : ℝ) ≤ d / 2) (le_refl 0) hs)
    (sourceSphereEnvelope_negative_le (by omega : 0 < d) ε hp hs ht e he ha hb
      hk.le hsmall hbsmall)
    (sourceSphereEnvelope_nonneg ε t e a b s) (Real.exp_pos _).le
  have heq : Real.exp (0 - s) * Real.exp (2 * k * t ^ 2 - k * s ^ 2) =
      Real.exp (2 * k * t ^ 2) * Real.exp (-s - k * s ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change modulatedRadialEnvelope ε t e a b s ≤ _ at h
  rw [← mul_assoc, heq] at h
  exact h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_linear_gaussian_le hk s) (Real.exp_pos _).le)
    (sphereJointMomentBound_nonneg ε _ _)).trans_eq (by ring))

theorem integrable_modulatedRadialEnvelope (hd : 4 ≤ d) (ε : ℝ≥0) {t : ℝ}
    (hp : 2 * (|t| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (ht : 0 ≤ t) (e : Point d) (he : ‖e‖ = 1)
    {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hsmall : 1600 * (2 * (a + 2 * k)) * (ε : ℝ) ^ 2 < 1 / 2)
    (hbsmall : 2 * b < 1 / 2) :
    Integrable (modulatedRadialEnvelope ε t e a b) := by
  have hsmall' : 1600 * (2 * a) * (ε : ℝ) ^ 2 < 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hk] : 2 * a ≤ 2 * (a + 2 * k)) (by norm_num : (0 : ℝ) ≤ 1600))
      (sq_nonneg _)).trans_lt hsmall
  have hi : Integrable (fun s : ℝ => (Ici (0 : ℝ)).indicator
      (fun s => Real.exp (-s / 2)) s) := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).congr
    exact Filter.Eventually.of_forall fun s => by
      change Real.exp ((-1 / 2) * s) = Real.exp (-s / 2)
      congr 1
      ring
  have hg := integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)
  apply ((hi.const_mul (sphereJointMomentBound ε a b)).add
    (hg.const_mul (Real.exp (2 * k * t ^ 2) * Real.exp (1 / (2 * k)) *
      sphereJointMomentBound ε (a + 2 * k) b))).mono'
  · exact (measurable_modulatedRadialEnvelope (by omega : 2 ≤ d) ε t e a b).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (modulatedRadialEnvelope_nonneg (by omega : 0 < d) ε t e a b s)]
      dsimp only [Pi.add_apply]
      by_cases hs : 0 ≤ s
      · rw [indicator_of_mem hs]
        exact (modulatedRadialEnvelope_positive_le hd ε hp hs e he ha hb hsmall'
          hbsmall).trans (le_add_of_nonneg_right (by
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                (sphereJointMomentBound_nonneg ε _ _)) (Real.exp_pos _).le))
      · rw [indicator_of_notMem hs, mul_zero, zero_add]
        exact modulatedRadialEnvelope_negative_le hd ε hp (le_of_not_ge hs) ht e he
          ha hb hk hsmall hbsmall

end HighDimensionalNeumannPolya

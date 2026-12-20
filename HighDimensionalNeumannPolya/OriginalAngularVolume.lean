module

public import HighDimensionalNeumannPolya.UniformAngularFrequencyVolume
public import HighDimensionalNeumannPolya.PolynomialWeightTails

/-!
The literal source weight `(1 + x₊ + g + |ξ·e|)^N exp(c(x+g))`
on `x ≥ -1`, including its full frequency normalization. The small
exponent and dimension threshold are chosen without analytic premises.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def originalSourceVolumeWeight (N : ℕ) (c v t g z : ℝ) : ℝ :=
  if -1 ≤ v + t + g then
    (1 + max (v + t + g) 0 + g + |z|) ^ N * Real.exp (c * (v + t + 2 * g))
  else 0

theorem originalSourceVolumeWeight_nonneg (N : ℕ) (c v t z : ℝ)
    {g : ℝ} (hg : 0 ≤ g) : 0 ≤ originalSourceVolumeWeight N c v t g z := by
  unfold originalSourceVolumeWeight
  split_ifs
  · exact mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le
  · exact le_refl 0

theorem originalSourceVolumeWeight_le_full (N : ℕ) {c t T g : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (htT : t ≤ T) (hg : 0 ≤ g) (v z : ℝ) :
    originalSourceVolumeWeight N c v t g z ≤
      (T + 2) ^ N * fullSupportedWeight N c v (t + 1) g z := by
  have hT : 0 ≤ T := ht.trans htT
  unfold originalSourceVolumeWeight
  split_ifs with hx
  · rw [fullSupportedWeight, ite_eq_left (by linarith only [hx] : 0 ≤ v + (t + 1) + g)]
    have hmax : max (v + t + g) 0 ≤ |v| + t + g :=
      max_le (by linarith only [le_abs_self v]) (by positivity)
    have hB : 1 ≤ 1 + |v| + g + |z| := by linarith only [abs_nonneg v, hg, abs_nonneg z]
    have hgB : g ≤ 1 + |v| + g + |z| := by linarith only [abs_nonneg v, abs_nonneg z]
    have hp : 1 + max (v + t + g) 0 + g + |z| ≤
        (T + 2) * (1 + |v| + g + |z|) := by
      have hm := mul_nonneg hT (sub_nonneg.mpr hB)
      nlinarith only [hmax, hgB, htT, hm]
    have hpN := pow_le_pow_left₀
      (by positivity : 0 ≤ 1 + max (v + t + g) 0 + g + |z|) hp N
    rw [mul_pow] at hpN
    have hE : Real.exp (c * (v + t + 2 * g)) ≤
        Real.exp (c * (v + (t + 1) + g + g ^ 2)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hc
      nlinarith only [sq_nonneg (g - 1)]
    exact (mul_le_mul hpN hE (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  · have hw := fullSupportedWeight_nonneg N c v (t + 1) z hg
    exact mul_nonneg (pow_nonneg (by positivity : 0 ≤ T + 2) N) hw

def originalFrequencyVolumeWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e ξ : Point d) : ℝ :=
  originalSourceVolumeWeight N c (shellX d 0 ξ) t (regularization ε ξ)
    ⟪physicalMomentum ξ, e⟫_ℝ

def originalBandFrequencyVolumeWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) : Point d → ℝ :=
  (physicalMomentum ⁻¹' coordinateBand s (1 / 5)).indicator
    (originalFrequencyVolumeWeight ε N c t e)

theorem originalFrequencyVolumeWeight_literal (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e ξ : Point d) :
    originalFrequencyVolumeWeight ε N c t e ξ =
      if -1 ≤ frozenXSymbol ε ((d : ℝ) / 2) t ξ then
        (1 + max (frozenXSymbol ε ((d : ℝ) / 2) t ξ) 0 +
          regularization ε ξ + |⟪physicalMomentum ξ, e⟫_ℝ|) ^ N *
            Real.exp (c * (frozenXSymbol ε ((d : ℝ) / 2) t ξ + regularization ε ξ))
      else 0 := by
  have hx : shellX d 0 ξ + t + regularization ε ξ =
      frozenXSymbol ε ((d : ℝ) / 2) t ξ := by
    unfold shellX frozenXSymbol
    ring
  unfold originalFrequencyVolumeWeight originalSourceVolumeWeight
  rw [hx, show shellX d 0 ξ + t + 2 * regularization ε ξ =
    frozenXSymbol ε ((d : ℝ) / 2) t ξ + regularization ε ξ by rw [← hx]; ring]

theorem measurable_originalFrequencyVolumeWeight (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) : Measurable (originalFrequencyVolumeWeight ε N c t e) := by
  change Measurable (fun ξ => originalFrequencyVolumeWeight ε N c t e ξ)
  simp_rw [originalFrequencyVolumeWeight_literal ε N c t e]
  have hx := frozenXSymbol_continuous (d := d) ε ((d : ℝ) / 2) t
  have hg := regularization_continuous (d := d) ε
  have hz : Continuous (fun ξ : Point d => ⟪physicalMomentum ξ, e⟫_ℝ) := by
    unfold physicalMomentum; fun_prop
  exact ((((continuous_const.add (hx.max continuous_const)).add hg).add hz.abs).pow N |>.mul
    (Real.continuous_exp.comp (continuous_const.mul (hx.add hg)))).measurable.ite
      (measurableSet_le measurable_const hx.measurable) measurable_const

theorem originalFrequencyVolumeWeight_nonneg (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e ξ : Point d) : 0 ≤ originalFrequencyVolumeWeight ε N c t e ξ :=
  originalSourceVolumeWeight_nonneg N c _ t _ (regularization_nonneg ε ξ)

theorem originalFrequencyVolumeWeight_le_full (ε : ℝ≥0) (N : ℕ)
    {c t T : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (htT : t ≤ T) (e ξ : Point d) :
    originalFrequencyVolumeWeight ε N c t e ξ ≤
      (T + 2) ^ N * fullFrequencyWeight ε N c (t + 1) e ξ := by
  rw [fullFrequencyWeight_eq]
  exact originalSourceVolumeWeight_le_full N hc ht htT (regularization_nonneg ε ξ) _ _

theorem integrable_originalFrequencyVolumeWeight (ε : ℝ≥0) (N : ℕ)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2)
    (e : Point d) :
    Integrable (originalFrequencyVolumeWeight ε N c t e) := by
  apply ((integrable_fullFrequencyWeight ε N c (t + 1) hp e).const_mul
    ((t + 2) ^ N)).mono'
  · exact (measurable_originalFrequencyVolumeWeight ε N c t e).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (originalFrequencyVolumeWeight_nonneg ε N c t e ξ)]
      exact originalFrequencyVolumeWeight_le_full ε N hc ht (le_refl t) e ξ

theorem fullBandFrequencyWeight_eq_indicator (ε : ℝ≥0) (N : ℕ) (c t : ℝ)
    (e : Point d) (s : Finset (Fin d)) :
    fullBandFrequencyWeight ε N c t e s =
      (physicalMomentum ⁻¹' coordinateBand s (1 / 5)).indicator
        (fullFrequencyWeight ε N c t e) := by
  funext ξ
  by_cases hξ : physicalMomentum ξ ∈ coordinateBand s (1 / 5)
  · simp only [fullBandFrequencyWeight, fullBandEuclideanWeight,
      indicator_of_mem hξ, indicator_of_mem (show ξ ∈
        physicalMomentum ⁻¹' coordinateBand s (1 / 5) from hξ)]
    rfl
  · simp only [fullBandFrequencyWeight, fullBandEuclideanWeight,
      indicator_of_notMem hξ, indicator_of_notMem (show ξ ∉
        physicalMomentum ⁻¹' coordinateBand s (1 / 5) from hξ)]

theorem originalBandFrequencyVolumeWeight_le_full (ε : ℝ≥0) (N : ℕ)
    {c t T : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (htT : t ≤ T)
    (e : Point d) (s : Finset (Fin d)) (ξ : Point d) :
    originalBandFrequencyVolumeWeight ε N c t e s ξ ≤
      (T + 2) ^ N * fullBandFrequencyWeight ε N c (t + 1) e s ξ := by
  rw [fullBandFrequencyWeight_eq_indicator]
  unfold originalBandFrequencyVolumeWeight
  by_cases hξ : ξ ∈ physicalMomentum ⁻¹' coordinateBand s (1 / 5)
  · rw [indicator_of_mem hξ, indicator_of_mem hξ]
    exact originalFrequencyVolumeWeight_le_full ε N hc ht htT e ξ
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, mul_zero]

theorem uniform_originalBandFrequencyVolumeWeight (ε : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ e : Point d, ‖e‖ = 1 →
        ∀ s : Finset (Fin d),
          (∫ ξ : Point d, originalBandFrequencyVolumeWeight ε N
            (fullWeightExponent ε) t e s ξ) / weyl d 1 ((d : ℝ) / 2) ≤
              C * Real.exp (-(s.card : ℝ) / 32) := by
  obtain ⟨D, hD⟩ := uniform_fullBandFrequencyWeight ε
    (by linarith only [hT] : 0 ≤ T + 1) N
  obtain ⟨D', hD'⟩ := exists_nat_ge (4 * (T + 1 + 40 * ε + 1600 * (ε : ℝ) ^ 2))
  refine ⟨(T + 2) ^ N * uniformAngularVolumeConstant ε N (T + 1),
    mul_nonneg (pow_nonneg (by positivity : 0 ≤ T + 2) N)
      (uniformAngularVolumeConstant_nonneg ε N _), max D (max D' 4), ?_⟩
  intro d hd t ht htT e he s
  have hd4 : 4 ≤ d := (le_max_right D' 4).trans ((le_max_right D _).trans hd)
  have hDd : (D' : ℝ) ≤ d := by
    exact_mod_cast (le_max_left D' 4).trans ((le_max_right D _).trans hd)
  have hp : 2 * (|t + 1| + 40 * ε + 1600 * (ε : ℝ) ^ 2) ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg (by linarith only [ht] : 0 ≤ t + 1)]
    linarith only [hD', hDd, htT]
  have hset : MeasurableSet (physicalMomentum (d := d) ⁻¹' coordinateBand s (1 / 5)) :=
    (measurableSet_coordinateBand s _).preimage (by unfold physicalMomentum; fun_prop)
  have hj : Integrable (fullBandFrequencyWeight ε N (fullWeightExponent ε) (t + 1) e s) := by
    rw [fullBandFrequencyWeight_eq_indicator]
    exact (integrable_fullFrequencyWeight ε N _ _ hp e).indicator hset
  have hi : Integrable (originalBandFrequencyVolumeWeight ε N (fullWeightExponent ε) t e s) := by
    apply (hj.const_mul ((T + 2) ^ N)).mono'
    · exact ((measurable_originalFrequencyVolumeWeight ε N _ t e).indicator hset).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        have hn : 0 ≤ originalBandFrequencyVolumeWeight ε N (fullWeightExponent ε) t e s ξ :=
          indicator_nonneg (fun ξ _ => originalFrequencyVolumeWeight_nonneg ε N _ t e ξ) ξ
        rw [Real.norm_eq_abs, abs_of_nonneg hn]
        exact originalBandFrequencyVolumeWeight_le_full ε N (fullWeightExponent_pos ε).le ht htT e s ξ
  have hmass := integral_mono hi (hj.const_mul _) (originalBandFrequencyVolumeWeight_le_full
    ε N (fullWeightExponent_pos ε).le ht htT e s)
  rw [integral_const_mul] at hmass
  have hw : 0 < weyl d 1 ((d : ℝ) / 2) := by
    have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd4
    exact weyl_pos d (by norm_num) (by linarith only [hd'])
  exact ((div_le_div_of_nonneg_right hmass hw.le).trans_eq (by rw [mul_div_assoc])).trans
    ((mul_le_mul_of_nonneg_left
      (hD d ((le_max_left D _).trans hd) (t + 1) (by linarith only [ht])
        (by linarith only [htT]) e he s) (pow_nonneg (by positivity : 0 ≤ T + 2) N)).trans_eq
      (by ring))

end HighDimensionalNeumannPolya

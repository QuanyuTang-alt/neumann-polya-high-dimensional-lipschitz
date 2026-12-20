module

public import HighDimensionalNeumannPolya.ScalarBoundaryIntegral

/-!
The complex logarithmic integrals, rather than only their imaginary
integrands, exist near the actual boundary. Compact frequency support and
a tube neighborhood give this assertion without a dimension-uniform
bound on the real logarithm.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

set_option maxHeartbeats 800000

theorem compactParameter_eventually_positive
    {F : ℝ × Point d → ℝ} {K : Set (Point d)} {s : ℝ}
    (hF : Continuous F) (hK : IsCompact K) (hpos : ∀ ξ ∈ K, 0 < F (s, ξ)) :
    ∀ᶠ u : ℝ in 𝓝 s, ∀ ξ ∈ K, 0 < F (u, ξ) := by
  have hn : IsOpen (F ⁻¹' Ioi 0) := isOpen_Ioi.preimage hF
  have hp : ({s} : Set ℝ) ×ˢ K ⊆ F ⁻¹' Ioi 0 := by
    rintro ⟨u, ξ⟩ ⟨hu, hξ⟩
    rw [mem_singleton_iff] at hu
    change u = s at hu
    subst u
    exact hpos ξ hξ
  obtain ⟨u, v, huopen, _, hsu, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hn hp
  filter_upwards [huopen.mem_nhds (hsu (mem_singleton s))] with w hw
  intro ξ hξ
  exact huv (show (w, ξ) ∈ u ×ˢ v from ⟨hw, hKv hξ⟩)

theorem real_quotient_noPositiveRealValue (N : ℝ) {q : ℂ} (hq : 0 < q.im) :
    NoPositiveRealValue ((N : ℂ) / q) := by
  intro r hr he
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_im] at hq
    exact lt_irrefl 0 hq
  have hh := congrArg Complex.im ((div_eq_iff hq0).mp he)
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero] at hh
  exact (mul_pos hr hq).ne' hh.symm

theorem compactRational_principalLog_integrable
    {N q : Point d → ℂ} {K : Set (Point d)} {Λ : ℝ}
    (hN : Continuous N) (hq : Continuous q) (hK : IsCompact K)
    (hsupp : ∀ ξ, ξ ∉ K → N ξ = 0)
    (hunit : ∀ ξ ∈ K, q ξ ≠ 0) (hΛ : 0 < Λ)
    (hno : ∀ ξ ∈ K, NoPositiveRealValue (N ξ / q ξ)) :
    Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) * (N ξ / q ξ))) := by
  have hc : ContinuousOn (fun ξ => 1 - (Λ⁻¹ : ℂ) * (N ξ / q ξ)) K :=
    continuousOn_const.sub (continuousOn_const.mul
      (hN.continuousOn.div hq.continuousOn hunit))
  have hl := hc.clog (fun ξ hξ => by
    rw [← Complex.ofReal_inv]
    exact one_sub_scalar_mem_slitPlane (hno ξ hξ) (inv_pos.mpr hΛ).le)
  exact (hl.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    (fun ξ hξ => by
      simp only [hsupp ξ hξ, zero_div, mul_zero, sub_zero, Complex.log_one])

theorem centralSignedScalarAnalyticFamily_log_integrable (ε : ℝ≥0) (hd : 0 < d)
    {a t s u Λ : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : 0 ≤ s)
    (hu : 0 < u) (hΛ : 0 < Λ)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → ∀ i : Fin d, |y i| ≤ 1 / 5) :
    Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) *
      centralSignedScalarAnalyticFamily ε a t r b ((s : ℂ) + Complex.I * u) ξ)) := by
  have hqcont : Continuous (fun ξ : Point d =>
      centralFrozenDenominatorPolynomial ε t r ξ ((s : ℂ) + Complex.I * u)) := by
    have hY := frozenDSymbol_continuous ε t r
    have hm : Continuous (fun ξ : Point d =>
        physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)) :=
      (contDiff_physicalCentralCutoff _).continuous.comp (by unfold physicalMomentum; fun_prop)
    unfold centralFrozenDenominatorPolynomial centralDenominatorPolynomial
    exact (Complex.continuous_ofReal.comp (hY.pow 2)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hm))
  unfold centralSignedScalarAnalyticFamily signedScalarAnalyticFamily
  dsimp only
  refine compactRational_principalLog_integrable
    (q := fun ξ => centralFrozenDenominatorPolynomial ε t r ξ
      ((s : ℂ) + Complex.I * u))
    (continuous_signedScalarAnalyticNumerator ε ha t hb)
    hqcont
    (isCompact_closedBall (0 : Point d) (frozenFrequencyRadius ε ((d : ℝ) / 2) t))
    (signedScalarAnalyticNumerator_compact_support ε a t hsource) ?_ hΛ ?_
  · intro ξ _ hq
    have hY : 0 < frozenDSymbol ε t r ξ :=
      ht.trans_le (frozenDSymbol_ge ε t r ξ hr)
    have hh := centralFrozenDenominator_upper_re_lower ε t r ξ hs u
    rw [hq, Complex.zero_re] at hh
    exact (sq_pos_of_pos hY).not_ge hh
  · intro ξ _
    by_cases hbe : b (physicalMomentum ξ) = 0
    · simp only [signedScalarAnalyticNumerator, hbe, zero_pow (by decide : 2 ≠ 0),
        zero_mul, Complex.ofReal_zero, zero_div]
      intro r hr he
      have hh := congrArg Complex.re he
      simp only [Complex.zero_re, Complex.ofReal_re] at hh
      exact hr.ne' hh.symm
    · exact real_quotient_noPositiveRealValue
        (b (physicalMomentum ξ) ^ 2 *
          physicalSignedScalarNumerator ε a t (physicalMomentum ξ))
        (by
          rw [centralFrozenDenominator_upper_im_on_central ε hd t r ξ (hang _ hbe) s u]
          exact hu)

theorem ordinaryFrozenDenominator_continuous_shifted (ε : ℝ≥0)
    (t l : ℝ) (r : Point d) (j : Fin d) (σ s : ℝ) :
    Continuous (fun p : ℝ × Point d =>
      ordinaryFrozenDenominatorPolynomial ε t l r p.2 j σ
        ((s : ℂ) + Complex.I * p.1)) := by
  have hY : Continuous (fun p : ℝ × Point d => frozenDSymbol ε t r p.2) :=
    (frozenDSymbol_continuous ε t r).comp continuous_snd
  have hm : Continuous (fun p : ℝ × Point d => physicalMomentum p.2) := by
    unfold physicalMomentum
    fun_prop
  have hv : Continuous (fun p : ℝ × Point d => σ * (physicalMomentum p.2 j + r j)) := by
    fun_prop
  have hc := (contDiff_physicalCentralCutoff ((d : ℝ) / 2)).continuous.comp hm
  unfold ordinaryFrozenDenominatorPolynomial ordinaryDenominatorPolynomial
  fun_prop

theorem ordinarySignedScalarAnalyticFamily_eventually_log_integrable (ε : ℝ≥0)
    {a δ t l s σ Λ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδt : δ ≤ t)
    (hl : 0 ≤ l) (hΛ : 0 < Λ)
    (hε : (ε : ℝ) ≤ 1 / 1000) (hεδ : (ε : ℝ) ≤ δ / 1000)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val)
    (j : Fin d) (hσ : |σ| = 1) (hs : |s| ≤ ε * decayWeight j.val)
    {b : Point d → ℝ} (hb : Continuous b)
    (hsource : ∀ y, physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0 → b y = 0)
    (hang : ∀ y, b y ≠ 0 → 1 / 25 ≤ σ * y j) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      Integrable (fun ξ => Complex.log (1 - (Λ⁻¹ : ℂ) *
        ordinarySignedScalarAnalyticFamily ε a t l r j σ b ((s : ℂ) + Complex.I * u) ξ)) := by
  let K := originalAnalyticFrequencySet (d := d) ε t
  have hK : IsCompact K := isCompact_closedBall _ _
  let Y : Point d → ℝ := frozenDSymbol ε t r
  let v : Point d → ℝ := fun ξ => σ * (physicalMomentum ξ j + r j)
  have hY : Continuous Y := frozenDSymbol_continuous ε t r
  have hv : Continuous v := by
    unfold v physicalMomentum
    fun_prop
  have hlin : Continuous (fun p : ℝ × Point d =>
      Y p.2 + 2 * v p.2 * s + s ^ 2 - p.1 ^ 2) :=
    (((hY.comp continuous_snd).add
      ((continuous_const.mul (hv.comp continuous_snd)).mul continuous_const)).add
        continuous_const).sub (continuous_fst.pow 2)
  have hlinpos : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ∀ ξ ∈ K,
      0 < Y ξ + 2 * v ξ * s + s ^ 2 - u ^ 2 :=
    compactParameter_eventually_positive hlin hK (fun ξ _ => by
      simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using
        ordinaryFrozen_real_linear_pos ε hδ hδt hε hεδ r ξ hr j hσ hs)
  have hqcont : Continuous (fun p : ℝ × Point d =>
      (ordinaryFrozenDenominatorPolynomial ε t l r p.2 j σ
        ((s : ℂ) + Complex.I * p.1)).re) := by
    have hh := ordinaryFrozenDenominator_continuous_shifted ε t l r j σ s
    fun_prop
  have hqpos : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ∀ ξ ∈ K,
      0 < (ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
        ((s : ℂ) + Complex.I * u)).re :=
    compactParameter_eventually_positive hqcont hK (fun ξ _ => by
      simp only [Complex.ofReal_zero, mul_zero, add_zero,
        ordinaryFrozenDenominatorPolynomial, ordinaryDenominatorPolynomial_real,
        Complex.ofReal_re]
      exact add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (ordinaryFrozen_real_linear_pos ε hδ hδt hε hεδ r ξ hr j hσ hs))
        (mul_nonneg hl (FrozenTrial.centralCutoff_nonneg _)))
  filter_upwards [hlinpos.filter_mono nhdsWithin_le_nhds,
    hqpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hpu hqu hu
  have hqcont' : Continuous (fun ξ : Point d =>
      ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ ((s : ℂ) + Complex.I * u)) := by
    have hm : Continuous (fun ξ : Point d =>
        physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ)) :=
      (contDiff_physicalCentralCutoff _).continuous.comp (by unfold physicalMomentum; fun_prop)
    unfold ordinaryFrozenDenominatorPolynomial ordinaryDenominatorPolynomial
    change Continuous (fun ξ => ((Y ξ : ℂ) + 2 * (v ξ : ℂ) *
      ((s : ℂ) + Complex.I * u) + ((s : ℂ) + Complex.I * u) ^ 2) ^ 2 +
      ((l * physicalCentralCutoff ((d : ℝ) / 2) (physicalMomentum ξ) : ℝ) : ℂ))
    exact (((Complex.continuous_ofReal.comp hY).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp hv)).mul continuous_const)).add
        continuous_const).pow 2 |>.add (Complex.continuous_ofReal.comp (continuous_const.mul hm))
  unfold ordinarySignedScalarAnalyticFamily signedScalarAnalyticFamily
  dsimp only
  refine compactRational_principalLog_integrable
    (q := fun ξ => ordinaryFrozenDenominatorPolynomial ε t l r ξ j σ
      ((s : ℂ) + Complex.I * u))
    (continuous_signedScalarAnalyticNumerator ε ha t hb)
    hqcont'
    hK (signedScalarAnalyticNumerator_compact_support ε a t hsource) ?_ hΛ ?_
  · intro ξ hξ hq
    have hh := hqu ξ hξ
    rw [hq, Complex.zero_re] at hh
    exact lt_irrefl 0 hh
  · intro ξ hξ
    by_cases hbe : b (physicalMomentum ξ) = 0
    · simp only [signedScalarAnalyticNumerator, hbe, zero_pow (by decide : 2 ≠ 0),
        zero_mul, Complex.ofReal_zero, zero_div]
      intro r hr he
      have hh := congrArg Complex.re he
      simp only [Complex.zero_re, Complex.ofReal_re] at hh
      exact hr.ne' hh.symm
    · exact real_quotient_noPositiveRealValue
        (b (physicalMomentum ξ) ^ 2 *
          physicalSignedScalarNumerator ε a t (physicalMomentum ξ))
        (by
          rw [ordinaryFrozenDenominatorPolynomial, ordinaryDenominatorPolynomial_shifted_im]
          exact mul_pos (mul_pos (mul_pos (by norm_num) hu)
            (ordinaryFrozen_real_active_pos ε hε r ξ hr j hσ hs (hang _ hbe))) (hpu ξ hξ))

end HighDimensionalNeumannPolya

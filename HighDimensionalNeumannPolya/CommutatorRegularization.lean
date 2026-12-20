module

public import HighDimensionalNeumannPolya.WholeSpaceHeat
public import HighDimensionalNeumannPolya.EdgeProfileConvergence

/-!
Uniform relative continuity of the first two commutator factors in
the whole-space perturbation. Both the outside multiplier and the
middle profile are allowed to vary with the edge cutoff.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem shellProfileMultiplier_norm_le_uniform {f : ℝ → ℝ} {C η : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hη : 0 ≤ η)
    (hsize : ∀ x, ‖f x‖ ≤ η) (t : ℝ) :
    ‖shellProfileMultiplier (d := d) f C M h hf t‖ ≤ η := by
  apply ContinuousLinearMap.opNorm_le_bound _ hη
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [shellProfileMultiplier_coeFn f C M h hf t u] with ξ hu
  rw [hu, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hsize _) (norm_nonneg _)

theorem channelShellCommutator_sub (Ω : Opens (Point d)) (b : PositionChannel)
    {f g : ℝ → ℝ} {C D : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hg : HasEdgeBounds g D M)
    (hf : Measurable f) (hgm : Measurable g) (t : ℝ) :
    channelCommutator Ω b
      (shellProfileSymbol (fun x => f x - g x) (C + D) M (h.sub hg) (hf.sub hgm) t) =
        channelCommutator Ω b (shellProfileSymbol f C M h hf t) -
          channelCommutator Ω b (shellProfileSymbol g D M hg hgm t) := by
  change (shellProfileMultiplier _ _ _ _ _ t).comp (channelProjection Ω b) -
    (channelProjection Ω b).comp (shellProfileMultiplier _ _ _ _ _ t) = _
  rw [shellProfileMultiplier_sub h hg hf hgm t]
  simp only [channelCommutator, multiplierCommutator, shellProfileMultiplier,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  abel

theorem channelShellCommutator_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    hilbertSchmidtSq (channelCommutator Ω b (shellProfileSymbol f C M h hf t)) =
      weightedPositionKernelSq Ω f 0 t := by
  cases b with
  | inside => exact shellCommutator_hilbertSchmidtSq_eq Ω hfinite h hf t
  | outside =>
    rw [channelCommutator_outside, hilbertSchmidtSq_neg]
    exact shellCommutator_hilbertSchmidtSq_eq Ω hfinite h hf t

theorem hilbertSchmidtSq_comp_of_norm_le (A B : FreeL2 d →L[ℂ] FreeL2 d)
    {η : ℝ} (_hη : 0 ≤ η) (hB : ‖B‖ ≤ η) :
    hilbertSchmidtSq (B.comp A) ≤ ENNReal.ofReal (η ^ 2) * hilbertSchmidtSq A :=
  (hilbertSchmidtSq_comp_le B A).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) hB 2)) _)

def edgeLeftCommutatorFactor (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (t : ℝ) (l f : EdgeKind) : FreeL2 d →L[ℂ] FreeL2 d :=
  (edgeShellMultiplier h hk t l).comp
    ((edgeShellMultiplier h hk t f).comp (channelProjection Ω b) -
      (channelProjection Ω b).comp (edgeShellMultiplier h hk t f))

theorem edgeLeftCommutatorFactor_difference_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (t : ℝ) (l f : EdgeKind) :
    hilbertSchmidtSq
      (edgeLeftCommutatorFactor Ω b (regularizedRoot_edgeBounds ha)
          (FrozenTrial.cutoffRoot_continuous a).measurable t l f -
        edgeLeftCommutatorFactor Ω b sharpRoot_edgeBounds Real.continuous_sqrt.measurable t l f) ≤
      2 * (ENNReal.ofReal ((edgeProfileConstant FrozenTrial.edgeDerivativeConstant l) ^ 2) *
          weightedPositionKernelSq Ω
            (fun x => regularizedEdgeProfile a f x - sharpEdgeProfile f x)
              (edgeProfileDegree l + 1) t +
        ENNReal.ofReal (64 * a) * weightedPositionKernelSq Ω (sharpEdgeProfile f) 0 t) := by
  let h₁ := regularizedRoot_edgeBounds ha
  let h₀ := sharpRoot_edgeBounds
  let hm₁ := (FrozenTrial.cutoffRoot_continuous a).measurable
  let hm₀ := Real.continuous_sqrt.measurable
  let L₁ := edgeShellMultiplier (d := d) h₁ hm₁ t l
  let L₀ := edgeShellMultiplier (d := d) h₀ hm₀ t l
  let F₁ := edgeShellMultiplier (d := d) h₁ hm₁ t f
  let F₀ := edgeShellMultiplier (d := d) h₀ hm₀ t f
  let R := channelProjection Ω b
  let A₁ := F₁.comp R - R.comp F₁
  let A₀ := F₀.comp R - R.comp F₀
  have hsplit : L₁.comp A₁ - L₀.comp A₀ =
      L₁.comp (A₁ - A₀) + (L₁ - L₀).comp A₀ := by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  change hilbertSchmidtSq (L₁.comp A₁ - L₀.comp A₀) ≤ _
  rw [hsplit]
  apply (hilbertSchmidtSq_add_le _ _).trans
  apply mul_le_mul_right _ 2
  apply add_le_add
  · have hsub := channelShellCommutator_sub Ω b (regularizedEdgeProfile_bounds ha f)
      (sharpEdgeProfile_bounds f) (continuous_regularizedEdgeProfile a f).measurable
      (continuous_sharpEdgeProfile f).measurable t
    have he := channelLeftFactorCommutator_hilbertSchmidtSq_le Ω hfinite b
      (regularizedEdgeProfile_difference_bounds ha f) (regularizedEdgeProfile_bounds ha l)
      ((continuous_regularizedEdgeProfile a f).sub (continuous_sharpEdgeProfile f)).measurable
      (continuous_regularizedEdgeProfile a l).measurable t
    rw [hsub] at he
    exact he
  · have hsub := shellProfileMultiplier_sub (d := d) (regularizedEdgeProfile_bounds ha l)
      (sharpEdgeProfile_bounds l) (continuous_regularizedEdgeProfile a l).measurable
      (continuous_sharpEdgeProfile l).measurable t
    change shellProfileMultiplier _ _ _ _ _ t = L₁ - L₀ at hsub
    have hn : ‖L₁ - L₀‖ ≤ 8 * Real.sqrt a := by
      rw [← hsub]
      exact shellProfileMultiplier_norm_le_uniform (regularizedEdgeProfile_difference_bounds ha l)
        ((continuous_regularizedEdgeProfile a l).sub (continuous_sharpEdgeProfile l)).measurable
        (by positivity) (regularizedEdgeProfile_error_le ha ha1 l) t
    have he := hilbertSchmidtSq_comp_of_norm_le A₀ (L₁ - L₀) (by positivity) hn
    rw [show (8 * Real.sqrt a) ^ 2 = 64 * a by rw [mul_pow, Real.sq_sqrt ha.le]; ring] at he
    have hsq : hilbertSchmidtSq A₀ = weightedPositionKernelSq Ω (sharpEdgeProfile f) 0 t :=
      channelShellCommutator_hilbertSchmidtSq_eq Ω hfinite b
        (sharpEdgeProfile_bounds f) (continuous_sharpEdgeProfile f).measurable t
    rw [hsq] at he
    exact he

theorem edgeLeftCommutatorFactor_difference_uniform_convergence
    (b : PositionChannel) (l f : EdgeKind) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            (edgeLeftCommutatorFactor Ω b (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t l f -
              edgeLeftCommutatorFactor Ω b sharpRoot_edgeBounds
                Real.continuous_sqrt.measurable t l f) ≤
            ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  let D := (edgeProfileConstant FrozenTrial.edgeDerivativeConstant l) ^ 2
  let K := weightedEdgeHeatConstant (edgeProfileConstant 1 f) (edgeProfileDegree f) 0 * Real.exp 1
  have hD : 0 ≤ D := sq_nonneg _
  have hK : 0 ≤ K := mul_nonneg (weightedEdgeHeatConstant_nonneg _ _ _) (Real.exp_pos _).le
  let η := ε / (4 * (D + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ₁, hδ₁, hconv⟩ :=
    weightedPositionKernelSq_profileDifference_uniform_convergence (edgeProfileDegree l + 1) f η hη
  refine ⟨min 1 (min δ₁ (ε / (256 * (K + 1)))), lt_min (by norm_num)
    (lt_min hδ₁ (by positivity)), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have ha1 : a ≤ 1 := (lt_min_iff.mp haδ).1.le
  have haδ₁ : a < δ₁ := (lt_min_iff.mp (lt_min_iff.mp haδ).2).1
  have haε : a < ε / (256 * (K + 1)) := (lt_min_iff.mp (lt_min_iff.mp haδ).2).2
  let B := relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hdiff : weightedPositionKernelSq Ω
      (fun x => regularizedEdgeProfile a f x - sharpEdgeProfile f x)
        (edgeProfileDegree l + 1) t ≤ ENNReal.ofReal (η * B) := by
    convert hconv d hd Ω hfinite hpos t ht ht1 a ha haδ₁ using 1
    dsimp only [B, relativeHeatMass]
    congr 1
    ring
  have hsharp : weightedPositionKernelSq Ω (sharpEdgeProfile f) 0 t ≤ ENNReal.ofReal (K * B) := by
    convert weightedPositionKernelSq_heat_le Ω hfinite hpos (sharpEdgeProfile_bounds f)
      (continuous_sharpEdgeProfile f).measurable hd ht ht1 0 using 1
    dsimp only [K, B, relativeHeatMass]
    congr 1
    ring
  have hscalar : 2 * (D * η + 64 * a * K) ≤ ε := by
    have hηeq : η * (4 * (D + 1)) = ε :=
      div_mul_cancel₀ ε (by positivity : 4 * (D + 1) ≠ 0)
    have haeq := (lt_div_iff₀ (by positivity : 0 < 256 * (K + 1))).mp haε
    nlinarith only [hD, hK, hη.le, ha.le, hηeq, haeq]
  apply (edgeLeftCommutatorFactor_difference_le Ω hfinite b ha ha1 t l f).trans
  apply (mul_le_mul_right (add_le_add (mul_le_mul_right hdiff (ENNReal.ofReal D))
    (mul_le_mul_right hsharp (ENNReal.ofReal (64 * a)))) 2).trans
  rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 64 * a),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  exact (show 2 * (D * (η * B) + 64 * a * (K * B)) =
    (2 * (D * η + 64 * a * K)) * B by ring).trans_le
      (mul_le_mul_of_nonneg_right hscalar hB)

end HighDimensionalNeumannPolya

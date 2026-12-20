module

public import HighDimensionalNeumannPolya.CommutatorRegularization

/-!
Relative continuity of a projected middle commutator with two varying
square-root factors. The outside-factor error uses the endpoint
weight, so no dimension-dependent multiplier norm is introduced.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem rootDifference_sq_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (FrozenTrial.cutoffRoot a x - Real.sqrt x) ^ 2 ≤ a := by
  have he := pow_le_pow_left₀ (abs_nonneg _)
    (FrozenTrial.abs_cutoffRoot_sub_sqrt_le ha x) 2
  simpa only [sq_abs, Real.sq_sqrt ha.le] using he

def rootDifferenceSymbol (a : ℝ) (ha : 0 < a) (t : ℝ) : BoundedSymbol (Point d) :=
  shellProfileSymbol (fun x => regularizedEdgeProfile a .root x - sharpEdgeProfile .root x)
    (edgeProfileConstant FrozenTrial.edgeDerivativeConstant .root + edgeProfileConstant 1 .root)
    0 (regularizedEdgeProfile_difference_bounds ha .root)
    ((continuous_regularizedEdgeProfile a .root).sub
      (continuous_sharpEdgeProfile .root)).measurable t

theorem rootDifferenceSymbol_left_endpoint_bound {a : ℝ} (ha : 0 < a)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) (ξ η : Point d) :
    ‖(rootDifferenceSymbol a ha t).symbol ξ‖ ^ 2 *
      ‖(shellProfileSymbol k C 0 h hk t).symbol η‖ ^ 2 ≤
        a * (‖(shellOnePositiveSymbol t).symbol ξ‖ ^ 2 +
          ‖(shellOnePositiveSymbol t).symbol η‖ ^ 2) := by
  have he : ‖(rootDifferenceSymbol a ha t).symbol ξ‖ ^ 2 ≤ a := by
    simpa only [rootDifferenceSymbol, shellProfileSymbol, regularizedEdgeProfile,
      sharpEdgeProfile, edgeProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      rootDifference_sq_le ha (shellX d t ξ)
  have hp := mul_le_mul he (shellRootSymbol_sq_le_positive h hk hroot t η)
    (sq_nonneg _) ha.le
  apply hp.trans
  simp only [shellOnePositiveSymbol, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply mul_le_mul_of_nonneg_left _ ha.le
  nlinarith only [le_max_right (shellX d t ξ) 0, le_max_right (shellX d t η) 0,
    sq_nonneg (max (shellX d t ξ) 0), sq_nonneg (max (shellX d t η) 0)]

theorem rootDifferenceSymbol_right_endpoint_bound {a : ℝ} (ha : 0 < a)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) (ξ η : Point d) :
    ‖(shellProfileSymbol k C 0 h hk t).symbol ξ‖ ^ 2 *
      ‖(rootDifferenceSymbol a ha t).symbol η‖ ^ 2 ≤
        a * (‖(shellOnePositiveSymbol t).symbol ξ‖ ^ 2 +
          ‖(shellOnePositiveSymbol t).symbol η‖ ^ 2) := by
  convert rootDifferenceSymbol_left_endpoint_bound ha h hk hroot t η ξ using 1 <;> ring

def edgeProjectedCommutatorFactor (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (t : ℝ) (f : EdgeKind) : FreeL2 d →L[ℂ] FreeL2 d :=
  let K := edgeShellMultiplier h hk t .root
  let F := edgeShellMultiplier h hk t f
  let R := channelProjection Ω b
  K * (F * R - R * F) * R * K

theorem edgeProjectedCommutatorFactor_difference_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (f : EdgeKind) :
    hilbertSchmidtSq
      (edgeProjectedCommutatorFactor Ω b (regularizedRoot_edgeBounds ha)
          (FrozenTrial.cutoffRoot_continuous a).measurable t f -
        edgeProjectedCommutatorFactor Ω b sharpRoot_edgeBounds Real.continuous_sqrt.measurable t f) ≤
      4 * (5 * weightedPositionKernelSq Ω
          (fun x => regularizedEdgeProfile a f x - sharpEdgeProfile f x) 1 t +
        ENNReal.ofReal (5 * a) * weightedPositionKernelSq Ω (sharpEdgeProfile f) 1 t +
        ENNReal.ofReal (5 * a) * weightedPositionKernelSq Ω (sharpEdgeProfile f) 1 t) := by
  let h₁ := regularizedRoot_edgeBounds ha
  let h₀ := sharpRoot_edgeBounds
  let hm₁ := (FrozenTrial.cutoffRoot_continuous a).measurable
  let hm₀ := Real.continuous_sqrt.measurable
  let K₁ := edgeShellMultiplier (d := d) h₁ hm₁ t .root
  let K₀ := edgeShellMultiplier (d := d) h₀ hm₀ t .root
  let F₁ := edgeShellMultiplier (d := d) h₁ hm₁ t f
  let F₀ := edgeShellMultiplier (d := d) h₀ hm₀ t f
  let R := channelProjection Ω b
  let A₁ := F₁ * R - R * F₁
  let A₀ := F₀ * R - R * F₀
  let KD := (rootDifferenceSymbol (d := d) a ha t).operator volume
  have hKD : KD = K₁ - K₀ :=
    shellProfileMultiplier_sub (regularizedEdgeProfile_bounds ha .root)
      (sharpEdgeProfile_bounds .root) (continuous_regularizedEdgeProfile a .root).measurable
      (continuous_sharpEdgeProfile .root).measurable t
  have hsplit : K₁ * A₁ * R * K₁ - K₀ * A₀ * R * K₀ =
      K₁ * (A₁ - A₀) * R * K₁ + (K₁ - K₀) * A₀ * R * K₁ +
        K₀ * A₀ * R * (K₁ - K₀) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  change hilbertSchmidtSq (K₁ * A₁ * R * K₁ - K₀ * A₀ * R * K₀) ≤ _
  rw [hsplit]
  have hthree (X Y Z : FreeL2 d →L[ℂ] FreeL2 d) :
      hilbertSchmidtSq (X + Y + Z) ≤
        4 * (hilbertSchmidtSq X + hilbertSchmidtSq Y + hilbertSchmidtSq Z) := by
    simpa only [add_zero, hilbertSchmidtSq_zero] using hilbertSchmidtSq_add_four_le X Y Z 0
  apply (hthree _ _ _).trans
  apply mul_le_mul_right _ 4
  apply add_le_add
  · apply add_le_add
    · have he := channelProjectedRootCommutator_hilbertSchmidtSq_le Ω hfinite b
        (regularizedEdgeProfile_difference_bounds ha f) h₁
        ((continuous_regularizedEdgeProfile a f).sub (continuous_sharpEdgeProfile f)).measurable
        hm₁ (fun x => by
          rw [abs_of_nonneg (FrozenTrial.cutoffRoot_nonneg a x)]
          exact FrozenTrial.cutoffRoot_le_sqrt a x) t
      have hs := channelShellCommutator_sub Ω b (regularizedEdgeProfile_bounds ha f)
        (sharpEdgeProfile_bounds f) (continuous_regularizedEdgeProfile a f).measurable
        (continuous_sharpEdgeProfile f).measurable t
      dsimp only at he
      rw [hs] at he
      exact he
    · have he := channelProjectedCommutator_endpoint_le Ω hfinite b
        (sharpEdgeProfile_bounds f) (continuous_sharpEdgeProfile f).measurable
        (rootDifferenceSymbol a ha t) (shellProfileSymbol _ _ _ h₁ hm₁ t) ha.le t
        (rootDifferenceSymbol_left_endpoint_bound ha h₁ hm₁ (fun x => by
          rw [abs_of_nonneg (FrozenTrial.cutoffRoot_nonneg a x)]
          exact FrozenTrial.cutoffRoot_le_sqrt a x) t)
      change hilbertSchmidtSq (KD * A₀ * R * K₁) ≤ _ at he
      rw [hKD] at he
      exact he
  · have he := channelProjectedCommutator_endpoint_le Ω hfinite b
      (sharpEdgeProfile_bounds f) (continuous_sharpEdgeProfile f).measurable
      (shellProfileSymbol _ _ _ h₀ hm₀ t) (rootDifferenceSymbol a ha t) ha.le t
      (rootDifferenceSymbol_right_endpoint_bound ha h₀ hm₀ (fun x => by
        rw [abs_of_nonneg (Real.sqrt_nonneg x)]) t)
    change hilbertSchmidtSq (K₀ * A₀ * R * KD) ≤ _ at he
    rw [hKD] at he
    exact he

theorem edgeProjectedCommutatorFactor_difference_uniform_convergence
    (b : PositionChannel) (f : EdgeKind) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            (edgeProjectedCommutatorFactor Ω b (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t f -
              edgeProjectedCommutatorFactor Ω b sharpRoot_edgeBounds
                Real.continuous_sqrt.measurable t f) ≤
            ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  let K := weightedEdgeHeatConstant (edgeProfileConstant 1 f) (edgeProfileDegree f) 1 * Real.exp 1
  have hK : 0 ≤ K := mul_nonneg (weightedEdgeHeatConstant_nonneg _ _ _) (Real.exp_pos _).le
  let η := ε / 40
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ₁, hδ₁, hconv⟩ := weightedPositionKernelSq_profileDifference_uniform_convergence 1 f η hη
  refine ⟨min δ₁ (ε / (80 * (K + 1))), lt_min hδ₁ (by positivity), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have haδ₁ : a < δ₁ := (lt_min_iff.mp haδ).1
  have haε : a < ε / (80 * (K + 1)) := (lt_min_iff.mp haδ).2
  let B := relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  have hdiff : weightedPositionKernelSq Ω
      (fun x => regularizedEdgeProfile a f x - sharpEdgeProfile f x) 1 t ≤
        ENNReal.ofReal (η * B) := by
    convert hconv d hd Ω hfinite hpos t ht ht1 a ha haδ₁ using 1
    dsimp only [B, relativeHeatMass]
    congr 1
    ring
  have hsharp : weightedPositionKernelSq Ω (sharpEdgeProfile f) 1 t ≤ ENNReal.ofReal (K * B) := by
    convert weightedPositionKernelSq_heat_le Ω hfinite hpos (sharpEdgeProfile_bounds f)
      (continuous_sharpEdgeProfile f).measurable hd ht ht1 1 using 1
    dsimp only [K, B, relativeHeatMass]
    congr 1
    ring
  have hscalar : 4 * (5 * η + 10 * a * K) ≤ ε := by
    have hηeq : 40 * η = ε := by dsimp only [η]; ring
    have haeq := (lt_div_iff₀ (by positivity : 0 < 80 * (K + 1))).mp haε
    nlinarith only [hK, ha.le, hηeq, haeq]
  apply (edgeProjectedCommutatorFactor_difference_le Ω hfinite b ha t f).trans
  apply (mul_le_mul_right (add_le_add (add_le_add
    (mul_le_mul_right hdiff 5) (mul_le_mul_right hsharp (ENNReal.ofReal (5 * a))))
    (mul_le_mul_right hsharp (ENNReal.ofReal (5 * a)))) 4).trans
  rw [show (5 : ℝ≥0∞) = ENNReal.ofReal (5 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 5 * a),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  exact (show 4 * (5 * (η * B) + 5 * a * (K * B) + 5 * a * (K * B)) =
    (4 * (5 * η + 10 * a * K)) * B by ring).trans_le
      (mul_le_mul_of_nonneg_right hscalar hB)

end HighDimensionalNeumannPolya

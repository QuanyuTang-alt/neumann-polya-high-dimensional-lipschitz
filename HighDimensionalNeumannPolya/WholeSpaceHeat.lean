module

public import HighDimensionalNeumannPolya.WholeSpacePerturbation

/-!
The actual whole-space perturbations have a dimension-independent
Hilbert--Schmidt square bounded by a constant times the relative heat
mass `B`. This applies to both position channels and every admissible
root, including the sharp and regularized roots.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem hilbertSchmidtSq_add_four_le {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A B C D : H →L[ℂ] K) :
    hilbertSchmidtSq (A + B + C + D) ≤
      4 * (hilbertSchmidtSq A + hilbertSchmidtSq B + hilbertSchmidtSq C +
        hilbertSchmidtSq D) := by
  rw [show A + B + C + D = (A + B) + (C + D) by abel]
  exact (hilbertSchmidtSq_add_le _ _).trans
    ((mul_le_mul_right (add_le_add (hilbertSchmidtSq_add_le A B)
      (hilbertSchmidtSq_add_le C D)) 2).trans_eq (by ring))

variable {d : ℕ}

def relativeHeatMass (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) : ℝ :=
  domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
    normalizedHeatLoss Ω hfinite (1 / 4)

theorem relativeHeatMass_nonneg (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d) :
    0 ≤ relativeHeatMass Ω hfinite := by
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  exact mul_nonneg
    (mul_nonneg (domainVolume_pos hpos hfinite).le (weyl_pos d (by norm_num) hp).le)
    (normalizedHeatLoss_nonneg Ω hfinite _)

theorem wholeSpacePerturbation_hilbertSchmidtSq_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) :
    hilbertSchmidtSq (wholeSpacePerturbation Ω b h hk t) ≤
      4 * (ENNReal.ofReal ((edgeProfileConstant C .defect) ^ 2) *
          weightedPositionKernelSq Ω k 3 t +
        ENNReal.ofReal (C ^ 2) * weightedPositionKernelSq Ω (edgeProfile k .xroot) 1 t +
        5 * weightedPositionKernelSq Ω (edgeProfile k .square) 1 t +
        midpointPositionKernelSq Ω 2 2 t) := by
  rw [wholeSpacePerturbation_decomposition, sub_eq_add_neg]
  apply (hilbertSchmidtSq_add_four_le _ _ _ _).trans
  apply mul_le_mul_right _ 4
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · change hilbertSchmidtSq (-((edgeShellMultiplier h hk t .defect).comp
          (channelCommutator Ω b (shellProfileSymbol k C 0 h hk t)))) ≤ _
        rw [hilbertSchmidtSq_neg]
        exact channelLeftFactorCommutator_hilbertSchmidtSq_le Ω hfinite b h
          (L := 2) (h.profiles .defect) hk (by unfold edgeProfile; fun_prop) t
      · rw [hilbertSchmidtSq_neg]
        exact channelLeftFactorCommutator_hilbertSchmidtSq_le Ω hfinite b
          (h.profiles .xroot) h (by unfold edgeProfile; fun_prop) hk t
    · exact channelProjectedRootCommutator_hilbertSchmidtSq_le Ω hfinite b
        (h.profiles .square) h (by unfold edgeProfile; fun_prop) hk hroot t
  · cases b with
    | inside => exact weightedShellDoubleCommutator_le_midpoint Ω hfinite h hk hroot t
    | outside =>
      rw [channelRootDoubleCommutator, hilbertSchmidtSq_neg]
      exact weightedShellDoubleCommutator_le_midpoint Ω hfinite h hk hroot t

def wholeSpacePerturbationConstant (C : ℝ) : ℝ :=
  4 * ((edgeProfileConstant C .defect) ^ 2 * weightedEdgeHeatConstant C 0 3 * Real.exp 1 +
    C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .xroot) 1 1 * Real.exp 1 +
    5 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 * Real.exp 1 +
    midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2)

theorem wholeSpacePerturbation_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (wholeSpacePerturbation Ω b h hk t) ≤
      ENNReal.ofReal (wholeSpacePerturbationConstant C * relativeHeatMass Ω hfinite) := by
  let B := relativeHeatMass Ω hfinite
  have hB : 0 ≤ B := relativeHeatMass_nonneg Ω hfinite hpos hd
  let a₁ := (edgeProfileConstant C .defect) ^ 2 * weightedEdgeHeatConstant C 0 3 * Real.exp 1
  let a₂ := C ^ 2 * weightedEdgeHeatConstant (edgeProfileConstant C .xroot) 1 1 * Real.exp 1
  let a₃ := 5 * weightedEdgeHeatConstant (edgeProfileConstant C .square) 1 1 * Real.exp 1
  let a₄ := midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2
  have ha₁ : 0 ≤ a₁ := by
    dsimp only [a₁]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (weightedEdgeHeatConstant_nonneg _ _ _))
      (Real.exp_pos _).le
  have ha₂ : 0 ≤ a₂ := by
    dsimp only [a₂]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (weightedEdgeHeatConstant_nonneg _ _ _))
      (Real.exp_pos _).le
  have ha₃ : 0 ≤ a₃ := by
    dsimp only [a₃]
    exact mul_nonneg (mul_nonneg (by norm_num) (weightedEdgeHeatConstant_nonneg _ _ _))
      (Real.exp_pos _).le
  have ha₄ : 0 ≤ a₄ := mul_nonneg
    (mul_nonneg (midpointConstant_pos 2).le (Real.exp_pos _).le) (midpointHeatConstant_pos 2).le
  have hw {f : ℝ → ℝ} {D : ℝ} {M : ℕ}
      (hf : HasEdgeBounds f D M) (hfm : Measurable f) (N : ℕ) :
      weightedPositionKernelSq Ω f N t ≤
        ENNReal.ofReal (weightedEdgeHeatConstant D M N * Real.exp 1 * B) := by
    convert weightedPositionKernelSq_heat_le Ω hfinite hpos hf hfm hd ht ht1 N using 1
    dsimp only [B, relativeHeatMass]
    congr 1
    ring
  have h₁ : ENNReal.ofReal ((edgeProfileConstant C .defect) ^ 2) *
      weightedPositionKernelSq Ω k 3 t ≤ ENNReal.ofReal (a₁ * B) := by
    apply (mul_le_mul_right (hw h hk 3) _).trans_eq
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    dsimp only [a₁]
    ring
  have h₂ : ENNReal.ofReal (C ^ 2) *
      weightedPositionKernelSq Ω (edgeProfile k .xroot) 1 t ≤ ENNReal.ofReal (a₂ * B) := by
    apply (mul_le_mul_right (hw (h.profiles .xroot) (by unfold edgeProfile; fun_prop) 1) _).trans_eq
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    dsimp only [a₂, edgeProfileDegree]
    ring
  have h₃ : 5 * weightedPositionKernelSq Ω (edgeProfile k .square) 1 t ≤
      ENNReal.ofReal (a₃ * B) := by
    apply (mul_le_mul_right (hw (h.profiles .square) (by unfold edgeProfile; fun_prop) 1) 5).trans_eq
    rw [show (5 : ℝ≥0∞) = ENNReal.ofReal (5 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
    congr 1
    dsimp only [a₃, edgeProfileDegree]
    ring
  have h₄ : midpointPositionKernelSq Ω 2 2 t ≤ ENNReal.ofReal (a₄ * B) := by
    convert midpointPositionKernelSq_heat_le Ω hfinite hpos hd ht ht1 2
      (n := 2) (by norm_num) using 1
    dsimp only [a₄, B, relativeHeatMass]
    congr 1
    ring
  apply (wholeSpacePerturbation_hilbertSchmidtSq_le Ω hfinite b h hk hroot t).trans
  apply (mul_le_mul_right (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) 4).trans_eq
  rw [← ENNReal.ofReal_add (mul_nonneg ha₁ hB) (mul_nonneg ha₂ hB),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg ha₁ hB) (mul_nonneg ha₂ hB))
      (mul_nonneg ha₃ hB),
    ← ENNReal.ofReal_add
      (add_nonneg (add_nonneg (mul_nonneg ha₁ hB) (mul_nonneg ha₂ hB)) (mul_nonneg ha₃ hB))
      (mul_nonneg ha₄ hB),
    show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  dsimp only [wholeSpacePerturbationConstant, a₁, a₂, a₃, a₄, B]
  ring

theorem wholeSpacePerturbation_isHilbertSchmidt (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsHilbertSchmidt (wholeSpacePerturbation Ω b h hk t) :=
  (wholeSpacePerturbation_heat_le Ω hfinite hpos b h hk hroot hd ht ht1).trans_lt
    ENNReal.ofReal_lt_top

end HighDimensionalNeumannPolya

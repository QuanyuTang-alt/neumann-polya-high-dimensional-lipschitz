module

public import HighDimensionalNeumannPolya.ProjectedRegularization

/-!
The complete perturbation `D_R = Z_R - m R` converges in squared
Hilbert--Schmidt norm relative to the actual heat mass, uniformly in
the domain, dimension, shell shift and position channel.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem wholeSpacePerturbation_eq_factors (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    wholeSpacePerturbation Ω b h hk t =
      -edgeLeftCommutatorFactor Ω b h hk t .defect .root -
        edgeLeftCommutatorFactor Ω b h hk t .root .xroot +
        edgeProjectedCommutatorFactor Ω b h hk t .square +
        channelRootDoubleCommutator Ω b h hk t :=
  wholeSpacePerturbation_decomposition Ω b h hk t

theorem channelRootDoubleCommutator_difference_uniform_convergence (b : PositionChannel) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            (channelRootDoubleCommutator Ω b (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t -
              channelRootDoubleCommutator Ω b sharpRoot_edgeBounds
                Real.continuous_sqrt.measurable t) ≤
            ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := rootDoubleCommutator_difference_uniform_convergence ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have he : hilbertSchmidtSq (regularizedRootDoubleCommutator Ω a ha t -
      sharpRootDoubleCommutator Ω t) ≤ ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
    convert hconv d hd Ω hfinite hpos t ht ht1 a ha haδ using 1
    dsimp only [relativeHeatMass]
    congr 1
    ring
  cases b with
  | inside => exact he
  | outside =>
    change hilbertSchmidtSq (-regularizedRootDoubleCommutator Ω a ha t -
      -sharpRootDoubleCommutator Ω t) ≤ _
    rw [show -regularizedRootDoubleCommutator Ω a ha t - -sharpRootDoubleCommutator Ω t =
      -(regularizedRootDoubleCommutator Ω a ha t - sharpRootDoubleCommutator Ω t) by abel,
      hilbertSchmidtSq_neg]
    exact he

theorem wholeSpacePerturbation_difference_uniform_convergence (b : PositionChannel) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq
            (wholeSpacePerturbation Ω b (regularizedRoot_edgeBounds ha)
                (FrozenTrial.cutoffRoot_continuous a).measurable t -
              wholeSpacePerturbation Ω b sharpRoot_edgeBounds
                Real.continuous_sqrt.measurable t) ≤
            ENNReal.ofReal (ε * relativeHeatMass Ω hfinite) := by
  intro ε hε
  have hη : 0 < ε / 16 := by positivity
  obtain ⟨δ₁, hδ₁, hconv₁⟩ :=
    edgeLeftCommutatorFactor_difference_uniform_convergence b .defect .root (ε / 16) hη
  obtain ⟨δ₂, hδ₂, hconv₂⟩ :=
    edgeLeftCommutatorFactor_difference_uniform_convergence b .root .xroot (ε / 16) hη
  obtain ⟨δ₃, hδ₃, hconv₃⟩ :=
    edgeProjectedCommutatorFactor_difference_uniform_convergence b .square (ε / 16) hη
  obtain ⟨δ₄, hδ₄, hconv₄⟩ :=
    channelRootDoubleCommutator_difference_uniform_convergence b (ε / 16) hη
  refine ⟨min δ₁ (min δ₂ (min δ₃ δ₄)),
    lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)), ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have ha₁ := (lt_min_iff.mp haδ).1
  have ha₂ := (lt_min_iff.mp (lt_min_iff.mp haδ).2).1
  have ha₃ := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp haδ).2).2).1
  have ha₄ := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp haδ).2).2).2
  let h₁ := regularizedRoot_edgeBounds ha
  let h₀ := sharpRoot_edgeBounds
  let hm₁ := (FrozenTrial.cutoffRoot_continuous a).measurable
  let hm₀ := Real.continuous_sqrt.measurable
  let A₁ := edgeLeftCommutatorFactor Ω b h₁ hm₁ t .defect .root
  let A₀ := edgeLeftCommutatorFactor Ω b h₀ hm₀ t .defect .root
  let B₁ := edgeLeftCommutatorFactor Ω b h₁ hm₁ t .root .xroot
  let B₀ := edgeLeftCommutatorFactor Ω b h₀ hm₀ t .root .xroot
  let C₁ := edgeProjectedCommutatorFactor Ω b h₁ hm₁ t .square
  let C₀ := edgeProjectedCommutatorFactor Ω b h₀ hm₀ t .square
  let D₁ := channelRootDoubleCommutator Ω b h₁ hm₁ t
  let D₀ := channelRootDoubleCommutator Ω b h₀ hm₀ t
  let e := (ε / 16) * relativeHeatMass Ω hfinite
  have he : 0 ≤ e := mul_nonneg hη.le (relativeHeatMass_nonneg Ω hfinite hpos hd)
  have hA : hilbertSchmidtSq (A₁ - A₀) ≤ ENNReal.ofReal e :=
    hconv₁ d hd Ω hfinite hpos t ht ht1 a ha ha₁
  have hB : hilbertSchmidtSq (B₁ - B₀) ≤ ENNReal.ofReal e :=
    hconv₂ d hd Ω hfinite hpos t ht ht1 a ha ha₂
  have hC : hilbertSchmidtSq (C₁ - C₀) ≤ ENNReal.ofReal e :=
    hconv₃ d hd Ω hfinite hpos t ht ht1 a ha ha₃
  have hD : hilbertSchmidtSq (D₁ - D₀) ≤ ENNReal.ofReal e :=
    hconv₄ d hd Ω hfinite hpos t ht ht1 a ha ha₄
  rw [wholeSpacePerturbation_eq_factors, wholeSpacePerturbation_eq_factors]
  change hilbertSchmidtSq ((-A₁ - B₁ + C₁ + D₁) - (-A₀ - B₀ + C₀ + D₀)) ≤ _
  rw [show (-A₁ - B₁ + C₁ + D₁) - (-A₀ - B₀ + C₀ + D₀) =
    -(A₁ - A₀) + -(B₁ - B₀) + (C₁ - C₀) + (D₁ - D₀) by abel]
  apply (hilbertSchmidtSq_add_four_le _ _ _ _).trans
  rw [hilbertSchmidtSq_neg, hilbertSchmidtSq_neg]
  apply (mul_le_mul_right (add_le_add (add_le_add (add_le_add hA hB) hC) hD) 4).trans_eq
  rw [← ENNReal.ofReal_add he he, ← ENNReal.ofReal_add (add_nonneg he he) he,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg he he) he) he,
    show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  dsimp only [e]
  ring

end HighDimensionalNeumannPolya

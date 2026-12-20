module

public import HighDimensionalNeumannPolya.WeightedKernelNormalization
public import HighDimensionalNeumannPolya.ShellMultiplier

/-!
The actual weighted Fourier position kernels satisfy the manuscript's
relative heat bound and uniform relative regularization continuity.
The unweighted case supplies the intrinsic Hilbert--Schmidt bounds
for the actual whole-space shell-multiplier commutators.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem weightedPositionKernelSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    weightedPositionKernelSq Ω f N t ≤
      ENNReal.ofReal (weightedEdgeHeatConstant C M N * Real.exp 1 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  rw [weightedPositionKernelSq_eq_scalar Ω hfinite hpos h hf hd ht N]
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (integral_weightedEdgeIntegral_uniform_heat_le Ω hfinite hpos h hf hd ht ht1 N)
    (mul_nonneg (domainVolume_pos hpos hfinite).le (weyl_pos d (by norm_num) hp).le)).trans_eq
      (by ring)

theorem weightedPositionKernelSq_profileDifference_uniform_convergence (N : ℕ) (b : EdgeKind) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ), 0 < a → a < δ →
          weightedPositionKernelSq Ω
            (fun x => regularizedEdgeProfile a b x - sharpEdgeProfile b x) N t ≤
            ENNReal.ofReal (ε * domainVolume (Ω : Set (Point d)) *
              weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ := integral_profileDifference_uniform_relative_convergence N b ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  rw [weightedPositionKernelSq_eq_scalar Ω hfinite hpos
    (regularizedEdgeProfile_difference_bounds ha b)
    ((continuous_regularizedEdgeProfile a b).sub (continuous_sharpEdgeProfile b)).measurable
      hd ht N]
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (hconv d hd Ω hfinite hpos t ht ht1 a ha haδ)
    (mul_nonneg (domainVolume_pos hpos hfinite).le (weyl_pos d (by norm_num) hp).le)).trans_eq
      (by ring)

theorem shellCommutator_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    hilbertSchmidtSq (positionCommutator Ω (shellProfileSymbol f C M h hf t)) =
      weightedPositionKernelSq Ω f 0 t := by
  rw [positionCommutator_hilbertSchmidtSq_eq Ω hfinite, weightedPositionKernelSq]
  apply lintegral_congr
  intro ξ
  apply lintegral_congr
  intro η
  simp only [shellProfileSymbol, norm_mul, mul_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Nat.mul_zero, pow_zero, one_mul]

theorem shellCommutator_hilbertSchmidtSq_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (hf : Measurable f) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (positionCommutator Ω (shellProfileSymbol f C M h hf t)) ≤
      ENNReal.ofReal (weightedEdgeHeatConstant C M 0 * Real.exp 1 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) := by
  rw [shellCommutator_hilbertSchmidtSq_eq Ω hfinite h hf t]
  exact weightedPositionKernelSq_heat_le Ω hfinite hpos h hf hd ht ht1 0

theorem shellCommutator_sub (Ω : Opens (Point d)) {f g : ℝ → ℝ} {C D : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (k : HasEdgeBounds g D M)
    (hf : Measurable f) (hg : Measurable g) (t : ℝ) :
    positionCommutator Ω (shellProfileSymbol (fun x => f x - g x)
      (C + D) M (h.sub k) (hf.sub hg) t) =
        positionCommutator Ω (shellProfileSymbol f C M h hf t) -
          positionCommutator Ω (shellProfileSymbol g D M k hg t) := by
  change (shellProfileMultiplier (fun x => f x - g x)
      (C + D) M (h.sub k) (hf.sub hg) t).comp (positionProjection Ω) -
    (positionProjection Ω).comp (shellProfileMultiplier (fun x => f x - g x)
      (C + D) M (h.sub k) (hf.sub hg) t) = _
  rw [shellProfileMultiplier_sub h k hf hg t]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, positionCommutator,
    shellProfileMultiplier]
  abel

def sharpProfileCommutator (Ω : Opens (Point d)) (b : EdgeKind) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  positionCommutator Ω (shellProfileSymbol (sharpEdgeProfile b)
    (edgeProfileConstant 1 b) (edgeProfileDegree b) (sharpEdgeProfile_bounds b)
    (continuous_sharpEdgeProfile b).measurable t)

def regularizedProfileCommutator (Ω : Opens (Point d)) (a : ℝ) (ha : 0 < a)
    (b : EdgeKind) (t : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  positionCommutator Ω (shellProfileSymbol (regularizedEdgeProfile a b)
    (edgeProfileConstant FrozenTrial.edgeDerivativeConstant b) (edgeProfileDegree b)
    (regularizedEdgeProfile_bounds ha b) (continuous_regularizedEdgeProfile a b).measurable t)

theorem profileCommutator_difference_uniform_convergence (b : EdgeKind) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq (regularizedProfileCommutator Ω a ha b t -
            sharpProfileCommutator Ω b t) ≤
              ENNReal.ofReal (ε * domainVolume (Ω : Set (Point d)) *
                weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  intro ε hε
  obtain ⟨δ, hδ, hconv⟩ :=
    weightedPositionKernelSq_profileDifference_uniform_convergence 0 b ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have h := regularizedEdgeProfile_bounds ha b
  have k := sharpEdgeProfile_bounds b
  have hf := (continuous_regularizedEdgeProfile a b).measurable
  have hg := (continuous_sharpEdgeProfile b).measurable
  change hilbertSchmidtSq (positionCommutator Ω (shellProfileSymbol _ _ _ h hf t) -
    positionCommutator Ω (shellProfileSymbol _ _ _ k hg t)) ≤ _
  rw [← shellCommutator_sub Ω h k hf hg t,
    shellCommutator_hilbertSchmidtSq_eq Ω hfinite (h.sub k) (hf.sub hg) t]
  exact hconv d hd Ω hfinite hpos t ht ht1 a ha haδ

end HighDimensionalNeumannPolya

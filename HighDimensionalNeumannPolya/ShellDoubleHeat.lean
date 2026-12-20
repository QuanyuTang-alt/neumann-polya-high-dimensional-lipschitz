module

public import HighDimensionalNeumannPolya.ShellDoubleCommutator
public import HighDimensionalNeumannPolya.MidpointKernelHeat
public import HighDimensionalNeumannPolya.SquareRootEdge

/-!
The actual square-root localized double commutator has HS square
bounded by a constant times `V W α`. Its regularization difference has
HS square bounded by a constant times `a V W α`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem norm_realMomentumProduct_sq (a r : ℝ) (z : ℂ) :
    ‖(a : ℂ) * (r : ℂ) ^ 2 * z‖ ^ 2 = a ^ 2 * r ^ 4 * ‖z‖ ^ 2 := by
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem rootProduct_sq_le_overlap {k : ℝ → ℝ}
    (hk : ∀ x, |k x| ≤ Real.sqrt x) (hz : ∀ x, x ≤ 0 → k x = 0)
    (t : ℝ) (ξ η : Point d) :
    (k (shellX d t ξ) * k (shellX d t η)) ^ 2 ≤
      shellOverlapProfile t 2 (η - ξ) ξ := by
  by_cases hξ : 0 < shellX d t ξ
  · by_cases hη : 0 < shellX d t η
    · have hx := hk (shellX d t ξ)
      have hy := hk (shellX d t η)
      have hx2 : k (shellX d t ξ) ^ 2 ≤ shellX d t ξ := by
        nlinarith only [hx, abs_nonneg (k (shellX d t ξ)),
          Real.sqrt_nonneg (shellX d t ξ), Real.sq_sqrt hξ.le,
          sq_abs (k (shellX d t ξ))]
      have hy2 : k (shellX d t η) ^ 2 ≤ shellX d t η := by
        nlinarith only [hy, abs_nonneg (k (shellX d t η)),
          Real.sqrt_nonneg (shellX d t η), Real.sq_sqrt hη.le,
          sq_abs (k (shellX d t η))]
      have hm := mul_le_mul hx2 hy2 (sq_nonneg _) hξ.le
      have hmem : 0 < shellX d t ξ ∧ 0 < shellX d t (ξ + (η - ξ)) := by
        simpa only [add_sub_cancel] using And.intro hξ hη
      rw [shellOverlapProfile, indicator_of_mem hmem, add_sub_cancel, mul_pow]
      exact hm.trans (by
        nlinarith only [hξ, hη, sq_nonneg (shellX d t ξ), sq_nonneg (shellX d t η)])
    · rw [hz _ (le_of_not_gt hη), mul_zero, zero_pow (by decide : 2 ≠ 0)]
      exact shellOverlapProfile_nonneg t 2 (η - ξ) ξ
  · rw [hz _ (le_of_not_gt hξ), zero_mul, zero_pow (by decide : 2 ≠ 0)]
    exact shellOverlapProfile_nonneg t 2 (η - ξ) ξ

theorem cutoffRootProduct_error_sq_le {a x y : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (FrozenTrial.cutoffRoot a x * FrozenTrial.cutoffRoot a y -
      Real.sqrt x * Real.sqrt y) ^ 2 ≤ 2 * a * (x + y) := by
  let kx := FrozenTrial.cutoffRoot a x
  let ky := FrozenTrial.cutoffRoot a y
  have hkx := FrozenTrial.cutoffRoot_nonneg a x
  have hky := FrozenTrial.cutoffRoot_nonneg a y
  have hxerr := FrozenTrial.abs_cutoffRoot_sub_sqrt_le ha x
  have hyerr := FrozenTrial.abs_cutoffRoot_sub_sqrt_le ha y
  have hky_le := FrozenTrial.cutoffRoot_le_sqrt a y
  have hky2 : ky ^ 2 ≤ y := by
    nlinarith only [hky, hky_le, Real.sqrt_nonneg y, Real.sq_sqrt hy]
  have hxerr2 : (kx - Real.sqrt x) ^ 2 ≤ a := by
    nlinarith only [hxerr, abs_nonneg (kx - Real.sqrt x), Real.sqrt_nonneg a,
      Real.sq_sqrt ha.le, sq_abs (kx - Real.sqrt x)]
  have hyerr2 : (ky - Real.sqrt y) ^ 2 ≤ a := by
    nlinarith only [hyerr, abs_nonneg (ky - Real.sqrt y), Real.sqrt_nonneg a,
      Real.sq_sqrt ha.le, sq_abs (ky - Real.sqrt y)]
  have h₁ := mul_le_mul hxerr2 hky2 (sq_nonneg ky) ha.le
  have h₂ := mul_le_mul_of_nonneg_left hyerr2 hx
  have hid : kx * ky - Real.sqrt x * Real.sqrt y =
      (kx - Real.sqrt x) * ky + Real.sqrt x * (ky - Real.sqrt y) := by ring
  change (kx * ky - Real.sqrt x * Real.sqrt y) ^ 2 ≤ _
  rw [hid]
  have hsum : ((kx - Real.sqrt x) * ky + Real.sqrt x * (ky - Real.sqrt y)) ^ 2 ≤
      2 * (((kx - Real.sqrt x) * ky) ^ 2 +
        (Real.sqrt x * (ky - Real.sqrt y)) ^ 2) := by
    nlinarith only [sq_nonneg ((kx - Real.sqrt x) * ky -
      Real.sqrt x * (ky - Real.sqrt y))]
  rw [mul_pow, mul_pow, Real.sq_sqrt hx] at hsum
  exact hsum.trans (by nlinarith only [h₁, h₂])

theorem cutoffRootProduct_error_sq_le_overlap {a : ℝ} (ha : 0 < a)
    (t : ℝ) (ξ η : Point d) :
    (FrozenTrial.cutoffRoot a (shellX d t ξ) * FrozenTrial.cutoffRoot a (shellX d t η) -
      Real.sqrt (shellX d t ξ) * Real.sqrt (shellX d t η)) ^ 2 ≤
        (2 * a) * shellOverlapProfile t 1 (η - ξ) ξ := by
  by_cases hξ : 0 < shellX d t ξ
  · by_cases hη : 0 < shellX d t η
    · have hmem : 0 < shellX d t ξ ∧ 0 < shellX d t (ξ + (η - ξ)) := by
        simpa only [add_sub_cancel] using And.intro hξ hη
      rw [shellOverlapProfile, indicator_of_mem hmem, add_sub_cancel, pow_one]
      exact (cutoffRootProduct_error_sq_le ha hξ.le hη.le).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hξ, hη]) (by positivity))
    · have hy := le_of_not_gt hη
      rw [(regularizedRoot_edgeBounds ha).zero _ hy, Real.sqrt_eq_zero_of_nonpos hy,
        mul_zero, mul_zero, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (shellOverlapProfile_nonneg t 1 (η - ξ) ξ)
  · have hx := le_of_not_gt hξ
    rw [(regularizedRoot_edgeBounds ha).zero _ hx, Real.sqrt_eq_zero_of_nonpos hx,
      zero_mul, zero_mul, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (shellOverlapProfile_nonneg t 1 (η - ξ) ξ)

theorem weightedShellDoubleCommutator_le_midpoint (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (t : ℝ) :
    hilbertSchmidtSq (weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) ≤
      midpointPositionKernelSq Ω 2 2 t := by
  rw [weightedShellDoubleCommutator_hilbertSchmidtSq_eq Ω hfinite h hk t,
    midpointPositionKernelSq]
  apply lintegral_mono
  intro ξ
  apply lintegral_mono
  intro η
  apply ENNReal.ofReal_le_ofReal
  have hn : ‖(k (shellX d t ξ) : ℂ) * (momentumLength (η - ξ) ^ 2 : ℂ) *
      positionKernel Ω ξ η * (k (shellX d t η) : ℂ)‖ ^ 2 =
      (k (shellX d t ξ) * k (shellX d t η)) ^ 2 *
        momentumLength (η - ξ) ^ 4 * ‖positionKernel Ω ξ η‖ ^ 2 := by
    have he : (k (shellX d t ξ) : ℂ) * (momentumLength (η - ξ) ^ 2 : ℂ) *
        positionKernel Ω ξ η * (k (shellX d t η) : ℂ) =
        ((k (shellX d t ξ) * k (shellX d t η) : ℝ) : ℂ) *
          (momentumLength (η - ξ) : ℂ) ^ 2 * positionKernel Ω ξ η := by
      push_cast
      ring
    rw [he, norm_realMomentumProduct_sq]
  rw [hn]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rootProduct_sq_le_overlap hroot h.zero t ξ η)
      (pow_nonneg (momentumLength_nonneg _) _)) (sq_nonneg _)

theorem weightedShellDoubleCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k)
    (hroot : ∀ x, |k x| ≤ Real.sqrt x) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t) ≤
      ENNReal.ofReal (midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) :=
  (weightedShellDoubleCommutator_le_midpoint Ω hfinite h hk hroot t).trans
    (midpointPositionKernelSq_heat_le Ω hfinite hpos hd ht ht1 2 (by norm_num))

theorem weightedShellDoubleCommutator_sub_hilbertSchmidtSq_eq (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {k l : ℝ → ℝ} {C D : ℝ}
    (h : HasEdgeBounds k C 0) (g : HasEdgeBounds l D 0)
    (hk : Measurable k) (hl : Measurable l) (t : ℝ) :
    hilbertSchmidtSq (
      weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t -
      weightedShellDoubleCommutator Ω (shellProfileSymbol l D 0 g hl t) t) =
        ∫⁻ ξ : Point d, ∫⁻ η : Point d, ENNReal.ofReal
          ((k (shellX d t ξ) * k (shellX d t η) -
            l (shellX d t ξ) * l (shellX d t η)) ^ 2 *
              momentumLength (η - ξ) ^ 4 * ‖positionKernel Ω ξ η‖ ^ 2) := by
  let s := shellProfileSymbol (d := d) k C 0 h hk t
  let u := shellProfileSymbol (d := d) l D 0 g hl t
  let A := shellDoubleCommutator Ω t
  let r := shellDoubleCommutatorRow Ω hfinite t
  let K := shellDoubleCommutatorKernel Ω t
  have he := operatorSub_hilbertSchmidtSq_eq
    ((s.operator volume).comp (A.comp (s.operator volume)))
    ((u.operator volume).comp (A.comp (u.operator volume)))
    (multiplierSandwichRow s s r) (multiplierSandwichRow u u r)
    (fun ξ η => s.symbol ξ * K ξ η * s.symbol η)
    (fun ξ η => u.symbol ξ * K ξ η * u.symbol η)
    (multiplierSandwich_rows s s A r (shellDoubleCommutator_rows Ω hfinite t))
    (multiplierSandwich_rows u u A r (shellDoubleCommutator_rows Ω hfinite t))
    (multiplierSandwichRow_coeFn s s r K (shellDoubleCommutatorRow_coeFn Ω hfinite t))
    (multiplierSandwichRow_coeFn u u r K (shellDoubleCommutatorRow_coeFn Ω hfinite t))
  change hilbertSchmidtSq (
    (s.operator volume).comp (A.comp (s.operator volume)) -
      (u.operator volume).comp (A.comp (u.operator volume))) = _
  rw [he]
  apply lintegral_congr
  intro ξ
  apply lintegral_congr
  intro η
  apply congrArg ENNReal.ofReal
  by_cases hξ : 0 < shellX d t ξ
  · by_cases hη : 0 < shellX d t η
    · change ‖(k (shellX d t ξ) : ℂ) * shellDoubleCommutatorKernel Ω t ξ η *
        (k (shellX d t η) : ℂ) - (l (shellX d t ξ) : ℂ) *
          shellDoubleCommutatorKernel Ω t ξ η * (l (shellX d t η) : ℂ)‖ ^ 2 = _
      rw [shellDoubleCommutatorKernel_of_pos Ω t ξ η hξ hη]
      have hc :
          (k (shellX d t ξ) : ℂ) * ((momentumLength (η - ξ) ^ 2 : ℂ) *
            positionKernel Ω ξ η) * (k (shellX d t η) : ℂ) -
          (l (shellX d t ξ) : ℂ) * ((momentumLength (η - ξ) ^ 2 : ℂ) *
            positionKernel Ω ξ η) * (l (shellX d t η) : ℂ) =
          ((k (shellX d t ξ) * k (shellX d t η) -
            l (shellX d t ξ) * l (shellX d t η) : ℝ) : ℂ) *
            (momentumLength (η - ξ) : ℂ) ^ 2 * positionKernel Ω ξ η := by
        push_cast
        ring
      rw [hc, norm_realMomentumProduct_sq]
    · simp only [s, u, shellProfileSymbol, h.zero _ (le_of_not_gt hη),
        g.zero _ (le_of_not_gt hη), Complex.ofReal_zero, mul_zero, sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0), zero_mul]
  · simp only [s, u, shellProfileSymbol, h.zero _ (le_of_not_gt hξ),
      g.zero _ (le_of_not_gt hξ), Complex.ofReal_zero, zero_mul, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]

def sharpRootDoubleCommutator (Ω : Opens (Point d)) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  weightedShellDoubleCommutator Ω (shellProfileSymbol Real.sqrt 1 0
    sharpRoot_edgeBounds Real.continuous_sqrt.measurable t) t

def regularizedRootDoubleCommutator (Ω : Opens (Point d)) (a : ℝ) (ha : 0 < a)
    (t : ℝ) : FreeL2 d →L[ℂ] FreeL2 d :=
  weightedShellDoubleCommutator Ω
    (shellProfileSymbol (FrozenTrial.cutoffRoot a) FrozenTrial.edgeDerivativeConstant 0
      (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable t) t

theorem sharpRootDoubleCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    hilbertSchmidtSq (sharpRootDoubleCommutator Ω t) ≤
      ENNReal.ofReal (midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) :=
  weightedShellDoubleCommutator_heat_le Ω hfinite hpos sharpRoot_edgeBounds
    Real.continuous_sqrt.measurable
    (fun x => (abs_of_nonneg (Real.sqrt_nonneg x)).le) hd ht ht1

theorem regularizedRootDoubleCommutator_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {a : ℝ} (ha : 0 < a) :
    hilbertSchmidtSq (regularizedRootDoubleCommutator Ω a ha t) ≤
      ENNReal.ofReal (midpointConstant 2 * Real.exp 1 * midpointHeatConstant 2 *
        domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
          normalizedHeatLoss Ω hfinite (1 / 4)) :=
  weightedShellDoubleCommutator_heat_le Ω hfinite hpos (regularizedRoot_edgeBounds ha)
    (FrozenTrial.cutoffRoot_continuous a).measurable (fun x => by
      rw [abs_of_nonneg (FrozenTrial.cutoffRoot_nonneg a x)]
      exact FrozenTrial.cutoffRoot_le_sqrt a x) hd ht ht1

theorem rootDoubleCommutator_difference_le_midpoint (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    hilbertSchmidtSq (regularizedRootDoubleCommutator Ω a ha t -
      sharpRootDoubleCommutator Ω t) ≤
        ENNReal.ofReal (2 * a) * midpointPositionKernelSq Ω 1 2 t := by
  rw [regularizedRootDoubleCommutator, sharpRootDoubleCommutator,
    weightedShellDoubleCommutator_sub_hilbertSchmidtSq_eq Ω hfinite
      (regularizedRoot_edgeBounds ha) sharpRoot_edgeBounds
      (FrozenTrial.cutoffRoot_continuous a).measurable Real.continuous_sqrt.measurable t,
    midpointPositionKernelSq]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro η
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * a)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cutoffRootProduct_error_sq_le_overlap ha t ξ η)
      (pow_nonneg (momentumLength_nonneg _) _)) (sq_nonneg _)).trans_eq (by ring)

theorem rootDoubleCommutator_difference_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {a : ℝ} (ha : 0 < a) :
    hilbertSchmidtSq (regularizedRootDoubleCommutator Ω a ha t -
      sharpRootDoubleCommutator Ω t) ≤
        ENNReal.ofReal (2 * a * (midpointConstant 1 * Real.exp 1 * midpointHeatConstant 2) *
          domainVolume (Ω : Set (Point d)) * weyl d 1 ((d : ℝ) / 2) *
            normalizedHeatLoss Ω hfinite (1 / 4)) := by
  have h := (rootDoubleCommutator_difference_le_midpoint Ω hfinite ha t).trans
    (mul_le_mul_of_nonneg_left (midpointPositionKernelSq_heat_le Ω hfinite hpos hd ht ht1 1
      (by norm_num : 1 ≤ 2)) bot_le)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * a)] at h
  exact h.trans_eq (congrArg ENNReal.ofReal (by ring))

theorem rootDoubleCommutator_difference_uniform_convergence :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 4 ≤ d → ∀ (Ω : Opens (Point d))
        (hfinite : volume (Ω : Set (Point d)) < ∞),
        0 < volume (Ω : Set (Point d)) →
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (a : ℝ) (ha : 0 < a), a < δ →
          hilbertSchmidtSq (regularizedRootDoubleCommutator Ω a ha t -
            sharpRootDoubleCommutator Ω t) ≤
              ENNReal.ofReal (ε * domainVolume (Ω : Set (Point d)) *
                weyl d 1 ((d : ℝ) / 2) * normalizedHeatLoss Ω hfinite (1 / 4)) := by
  intro ε hε
  let K := 2 * (midpointConstant 1 * Real.exp 1 * midpointHeatConstant 2)
  have hK : 0 < K := by
    have hm := midpointConstant_pos 1
    have hh := midpointHeatConstant_pos 2
    dsimp [K]
    positivity
  refine ⟨ε / K, div_pos hε hK, ?_⟩
  intro d hd Ω hfinite hpos t ht ht1 a ha haδ
  have hc : 2 * a * (midpointConstant 1 * Real.exp 1 * midpointHeatConstant 2) ≤ ε := by
    have h := ((lt_div_iff₀ hK).mp haδ).le
    exact (show 2 * a * (midpointConstant 1 * Real.exp 1 * midpointHeatConstant 2) =
      a * K by dsimp [K]; ring).le.trans h
  have hp : (0 : ℝ) < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  apply (rootDoubleCommutator_difference_heat_le Ω hfinite hpos hd ht ht1 ha).trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (domainVolume_pos hpos hfinite).le)
      (weyl_pos d (by norm_num : (0 : ℝ) < 1) hp).le)
    (normalizedHeatLoss_nonneg Ω hfinite (1 / 4))

end HighDimensionalNeumannPolya

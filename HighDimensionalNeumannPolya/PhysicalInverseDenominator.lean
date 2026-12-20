module

public import HighDimensionalNeumannPolya.PhysicalCentralCutoff
public import HighDimensionalNeumannPolya.SourceNormalizedClassical

/-!
The actual penalized inverse denominator on all momentum space.
Its global bound and Lipschitz constant follow from the source lower
bound d_r ≥ t ≥ t₀ and the admissible modulation coordinates.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem inverse_sqrt_penalty_sub_le {δ a b m n l : ℝ}
    (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ l) :
    |(Real.sqrt (a ^ 2 + l * m))⁻¹ - (Real.sqrt (b ^ 2 + l * n))⁻¹| ≤
      |a - b| / δ ^ 2 + l * |m - n| / (2 * δ ^ 3) := by
  let A := Real.sqrt (a ^ 2 + l * m)
  let B := Real.sqrt (b ^ 2 + l * n)
  have ha0 : 0 ≤ a := hδ.le.trans ha
  have hb0 : 0 ≤ b := hδ.le.trans hb
  have hA : a ≤ A := by
    calc
      a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ A := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hl hm))
  have hB : b ≤ B := by
    calc
      b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb0).symm
      _ ≤ B := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hl hn))
  have hA0 : 0 < A := hδ.trans_le (ha.trans hA)
  have hB0 : 0 < B := hδ.trans_le (hb.trans hB)
  have hsum : 0 < A + B := add_pos hA0 hB0
  have hden : 0 < A * B * (A + B) := mul_pos (mul_pos hA0 hB0) hsum
  have hAsq : A ^ 2 = a ^ 2 + l * m := Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hl hm))
  have hBsq : B ^ 2 = b ^ 2 + l * n := Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hl hn))
  have hid : A⁻¹ - B⁻¹ =
      ((b - a) * (b + a) + l * (n - m)) / (A * B * (A + B)) := by
    apply (eq_div_iff hden.ne').mpr
    field_simp
    nlinarith only [hAsq, hBsq]
  have hAB : δ ^ 2 ≤ A * B := by
    simpa only [pow_two] using mul_le_mul (ha.trans hA) (hb.trans hB) hδ.le hA0.le
  have hba : 0 ≤ b + a := add_nonneg hb0 ha0
  have hcoef₁ : (b + a) / (A * B * (A + B)) ≤ 1 / δ ^ 2 := by
    apply (div_le_div_iff₀ hden (sq_pos_of_pos hδ)).mpr
    have h := mul_le_mul (add_le_add hB hA) hAB (sq_nonneg δ) (by positivity : 0 ≤ B + A)
    nlinarith only [h]
  have hcoef₂ : 1 / (A * B * (A + B)) ≤ 1 / (2 * δ ^ 3) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hsumδ : 2 * δ ≤ A + B := by linarith only [ha, hb, hA, hB]
    calc
      2 * δ ^ 3 = δ ^ 2 * (2 * δ) := by ring
      _ ≤ A * B * (A + B) :=
        mul_le_mul hAB hsumδ (by positivity) (mul_pos hA0 hB0).le
  change |A⁻¹ - B⁻¹| ≤ _
  rw [hid, abs_div, abs_of_pos hden]
  calc
    _ ≤ (|b - a| * (b + a) + l * |n - m|) / (A * B * (A + B)) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg hba, abs_mul, abs_of_nonneg hl])
    _ = |a - b| * ((b + a) / (A * B * (A + B))) +
        l * |m - n| * (1 / (A * B * (A + B))) := by
      rw [abs_sub_comm b a, abs_sub_comm n m]
      ring
    _ ≤ |a - b| * (1 / δ ^ 2) + l * |m - n| * (1 / (2 * δ ^ 3)) :=
      add_le_add (mul_le_mul_of_nonneg_left hcoef₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hcoef₂ (mul_nonneg hl (abs_nonneg _)))
    _ = _ := by ring

def frozenInverseSymbol (ε : ℝ≥0) (p t l : ℝ) (r ξ : Point d) : ℝ :=
  (Real.sqrt ((frozenDSymbol ε t r ξ) ^ 2 +
    l * physicalCentralCutoff p (physicalMomentum ξ)))⁻¹

theorem frozenInverseSymbol_continuous (ε : ℝ≥0) (p t l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    Continuous (frozenInverseSymbol ε p t l r) := by
  have hc := ((frozenDSymbol_continuous ε t r).pow 2).add
    ((continuous_const : Continuous fun _ : Point d => l).mul
      ((contDiff_physicalCentralCutoff p).continuous.comp
      ((continuous_const : Continuous fun _ : Point d => (2 * Real.pi : ℝ)).smul continuous_id)))
  apply hc.sqrt.inv₀
  intro ξ
  apply (Real.sqrt_pos.mpr _).ne'
  exact add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (ht.trans_le (frozenDSymbol_ge ε t r ξ hr)))
    (mul_nonneg hl (FrozenTrial.centralCutoff_nonneg _))

theorem frozenInverseSymbol_nonneg (ε : ℝ≥0) (p t l : ℝ) (r ξ : Point d) :
    0 ≤ frozenInverseSymbol ε p t l r ξ := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem frozenInverseSymbol_le (ε : ℝ≥0) (p t l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    frozenInverseSymbol ε p t l r ξ ≤ t⁻¹ := by
  have hD := frozenDSymbol_ge ε t r ξ hr
  have htD : 0 ≤ frozenDSymbol ε t r ξ := ht.le.trans hD
  unfold frozenInverseSymbol
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le ht
  exact hD.trans (by
    calc
      frozenDSymbol ε t r ξ = Real.sqrt ((frozenDSymbol ε t r ξ) ^ 2) :=
        (Real.sqrt_sq htD).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right
        (mul_nonneg hl (FrozenTrial.centralCutoff_nonneg _))))

theorem frozenDSymbol_sub_le (ε : ℝ≥0) (t : ℝ) (r ξ η : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    |frozenDSymbol ε t r ξ - frozenDSymbol ε t r η| ≤
      44 * ε * ‖physicalMomentum (ξ - η)‖ := by
  have hid : frozenDSymbol ε t r ξ - frozenDSymbol ε t r η =
      regularization ε ξ - regularization ε η + 2 * ⟪physicalMomentum (ξ - η), r⟫_ℝ := by
    rw [physicalMomentum, smul_sub, inner_sub_left]
    unfold frozenDSymbol physicalMomentum
    ring
  rw [hid]
  calc
    _ ≤ |regularization ε ξ - regularization ε η| +
        2 * |⟪physicalMomentum (ξ - η), r⟫_ℝ| := by
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    _ ≤ 40 * ε * ‖physicalMomentum (ξ - η)‖ +
        2 * (‖physicalMomentum (ξ - η)‖ * (2 * ε)) :=
      add_le_add (regularization_sub_le ε ξ η)
        (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_translation_le ε r hr) (norm_nonneg _))) (by norm_num))
    _ = _ := by ring

theorem frozenInverseSymbol_le_of_le (ε : ℝ≥0) (p t l : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    frozenInverseSymbol ε p t l r ξ ≤ δ⁻¹ :=
  (frozenInverseSymbol_le ε p t l (hδ.trans_le hδt) hl r ξ hr).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le hδ hδt)

def inverseSymbolLipschitzBound (ε : ℝ≥0) (δ : ℝ) : ℝ :=
  44 * ε / δ ^ 2 + centralCutoffLipschitzBound / δ ^ 3

theorem inverseSymbolLipschitzBound_nonneg (ε : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ inverseSymbolLipschitzBound ε δ :=
  add_nonneg (div_nonneg (by positivity) (sq_nonneg _))
    (div_nonneg centralCutoffLipschitzBound.coe_nonneg (by positivity))

theorem frozenInverseSymbol_sub_le (ε : ℝ≥0) {p t δ l : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hδt : δ ≤ t) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (r ξ η : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    |frozenInverseSymbol ε p t l r ξ - frozenInverseSymbol ε p t l r η| ≤
      inverseSymbolLipschitzBound ε δ * ‖physicalMomentum (ξ - η)‖ := by
  have hDξ := hδt.trans (frozenDSymbol_ge ε t r ξ hr)
  have hDη := hδt.trans (frozenDSymbol_ge ε t r η hr)
  have hν := physicalCentralCutoff_sub_le hp (physicalMomentum ξ) (physicalMomentum η)
  have he : physicalMomentum ξ - physicalMomentum η = physicalMomentum (ξ - η) :=
    (smul_sub _ _ _).symm
  rw [he] at hν
  have h := inverse_sqrt_penalty_sub_le
    (m := physicalCentralCutoff p (physicalMomentum ξ))
    (n := physicalCentralCutoff p (physicalMomentum η)) hδ hDξ hDη
    (FrozenTrial.centralCutoff_nonneg _) (FrozenTrial.centralCutoff_nonneg _) hl
  change |frozenInverseSymbol ε p t l r ξ - frozenInverseSymbol ε p t l r η| ≤ _ at h
  exact (h.trans (add_le_add
    (div_le_div_of_nonneg_right (frozenDSymbol_sub_le ε t r ξ η hr) (sq_nonneg δ))
    (div_le_div_of_nonneg_right
      (mul_le_mul hl2 hν (abs_nonneg _) (by positivity)) (by positivity)))).trans_eq (by
        unfold inverseSymbolLipschitzBound
        ring)

def frozenInverseBoundedSymbol (ε : ℝ≥0) (p t l : ℝ)
    (ht : 0 < t) (hl : 0 ≤ l) (r : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) : BoundedSymbol (Point d) where
  symbol ξ := (frozenInverseSymbol ε p t l r ξ : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (frozenInverseSymbol_continuous ε p t l ht hl r hr).measurable
  bound := ⟨t⁻¹, (inv_pos.mpr ht).le⟩
  norm_le ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frozenInverseSymbol_nonneg ε p t l r ξ)]
    exact frozenInverseSymbol_le ε p t l ht hl r ξ hr

theorem sourceInverseDenominatorWeight_symbol (ε : ℝ≥0) (R : ℝ≥0)
    (p t l : ℝ) (ht : 0 < t) (hl : 0 ≤ l) (r ξ : Point d)
    (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) :
    (sourceInverseDenominatorWeight ε R p t l ht hl r hr).symbol ξ =
      frozenInverseSymbol ε p t l r ξ := by
  change (Real.sqrt ((sourceDenominatorSquareWeight ε R p t l r).symbol ξ))⁻¹ = _
  rw [sourceDenominatorSquareWeight_symbol]
  rfl

end HighDimensionalNeumannPolya

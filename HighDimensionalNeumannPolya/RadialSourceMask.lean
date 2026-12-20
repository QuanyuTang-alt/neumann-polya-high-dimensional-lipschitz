module

public import HighDimensionalNeumannPolya.DiagonalAnalyticFamilies
public import HighDimensionalNeumannPolya.OriginalScalarBoundary

/-!
A smooth radial mask is one on the support of the manuscript's root
cutoff. It fixes both original numerators, including the spatial-cutoff
numerator. No derivative estimate depending on dimension is used here.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def physicalRadialSourceMask (ε : ℝ≥0) (a t : ℝ) (y : Point d) : ℝ :=
  Real.smoothTransition (2 * physicalXSymbol ε ((d : ℝ) / 2) t y / a)

theorem physicalRadialSourceMask_contDiff (ε : ℝ≥0) (a t : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (physicalRadialSourceMask (d := d) ε a t) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_physicalXSymbol ε _ t)).div_const a)

theorem physicalRadialSourceMask_bounds (ε : ℝ≥0) (a t : ℝ) (y : Point d) :
    0 ≤ physicalRadialSourceMask ε a t y ∧ physicalRadialSourceMask ε a t y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem physicalRadialSourceMask_zero (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a)
    (y : Point d) (hy : physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0) :
    physicalRadialSourceMask ε a t y = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy) ha.le)

theorem physicalRadialSourceMask_one (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a)
    (y : Point d) (hy : a / 2 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y) :
    physicalRadialSourceMask ε a t y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ ha).mpr
  linarith

theorem physicalRadialSourceMask_mul_root (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a)
    (y : Point d) :
    physicalRadialSourceMask ε a t y * physicalRootSymbol ε a t y =
      physicalRootSymbol ε a t y := by
  by_cases hy : a / 2 ≤ physicalXSymbol ε ((d : ℝ) / 2) t y
  · rw [physicalRadialSourceMask_one ε ha y hy, one_mul]
  · have hk : physicalRootSymbol ε a t y = 0 :=
      FrozenTrial.cutoffRoot_zero ha (le_of_not_ge hy)
    rw [hk, mul_zero]

def radialSourceMaskSymbol (ε : ℝ≥0) (a t : ℝ) : BoundedSymbol (Point d) :=
  angularBoundedSymbol (physicalRadialSourceMask ε a t)
    (physicalRadialSourceMask_contDiff ε a t) (fun y => by
      rw [abs_of_nonneg (physicalRadialSourceMask_bounds ε a t y).1]
      exact (physicalRadialSourceMask_bounds ε a t y).2)

theorem radialSourceMaskSymbol_selfAdjoint (ε : ℝ≥0) (a t : ℝ) :
    IsSelfAdjoint ((radialSourceMaskSymbol (d := d) ε a t).operator volume) :=
  BoundedSymbol.operator_selfAdjoint _ volume (fun _ => Complex.conj_ofReal _)

theorem radialSourceMaskSymbol_mul_originalProduct (ε : ℝ≥0) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (m n : ℕ) :
    (radialSourceMaskSymbol ε a t).operator volume *
      (originalSignedProductSymbol (d := d) ε ha ht m n).operator volume =
        (originalSignedProductSymbol ε ha ht m n).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change (radialSourceMaskSymbol ε a t).symbol ξ *
    (originalSignedProductSymbol ε ha ht m n).symbol ξ =
      (originalSignedProductSymbol ε ha ht m n).symbol ξ
  rw [originalSignedProductSymbol_symbol]
  change (physicalRadialSourceMask ε a t (physicalMomentum ξ) : ℂ) *
    (frozenXSymbol ε ((d : ℝ) / 2) t ξ ^ m *
      frozenRootSymbol ε a t ξ ^ (n + 1) : ℝ) = _
  rw [← physicalRootSymbol_physicalMomentum]
  by_cases hy : a / 2 ≤ physicalXSymbol ε ((d : ℝ) / 2) t (physicalMomentum ξ)
  · rw [physicalRadialSourceMask_one ε ha _ hy, Complex.ofReal_one, one_mul]
  · have hk : physicalRootSymbol ε a t (physicalMomentum ξ) = 0 :=
      FrozenTrial.cutoffRoot_zero ha (le_of_not_ge hy)
    simp only [hk, zero_pow (Nat.succ_ne_zero n), mul_zero,
      Complex.ofReal_zero]

section Algebra

variable {A ι : Type*} [Ring A]

theorem sourceMask_mul_sandwich (E U K : A) (hU : E * U = U) :
    E * (U * K * U) = U * K * U := by
  rw [← mul_assoc, ← mul_assoc, hU]

theorem sourceMask_mul_threeWeight (E P U V K L : A)
    (hU : E * U = U) (hV : E * V = V) (hL : E * L = L) :
    E * (V * P * U + U * P * V - U * P * K * P * U + L) =
      V * P * U + U * P * V - U * P * K * P * U + L := by
  simp only [mul_add, mul_sub, ← mul_assoc, hU, hV, hL]

theorem sourceMask_mul_finiteDiagonal (E Z : A) (s : Finset ι) (v : ι → A)
    (hZ : E * Z = Z) (hv : ∀ n ∈ s, E * v n = v n * E) :
    E * finiteDiagonalConjugation s v Z = finiteDiagonalConjugation s v Z := by
  simp only [finiteDiagonalConjugation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← mul_assoc, ← mul_assoc, hv n hn, mul_assoc (v n) E Z, hZ]

end Algebra

theorem sourceMask_right_of_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {E Z : H →L[ℂ] H} (hE : IsSelfAdjoint E) (hZ : IsSelfAdjoint Z)
    (hleft : E * Z = Z) : Z * E = Z := by
  simpa only [star_mul, hE.star_eq, hZ.star_eq] using congrArg star hleft

theorem radialSourceMaskSymbol_mul_originalNumerator
    (Ω : Opens (Point d)) (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (radialSourceMaskSymbol ε a t).operator volume *
      originalSignedNumerator Ω ε ha ht = originalSignedNumerator Ω ε ha ht :=
  sourceMask_mul_threeWeight _ _ _ _ _ _
    (radialSourceMaskSymbol_mul_originalProduct ε ha ht 0 0)
    (radialSourceMaskSymbol_mul_originalProduct ε ha ht 1 0)
    (sourceMask_mul_sandwich _ _ _
      (radialSourceMaskSymbol_mul_originalProduct ε ha ht 0 0))

theorem originalNumerator_mul_radialSourceMaskSymbol
    (Ω : Opens (Point d)) (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    originalSignedNumerator Ω ε ha ht *
      (radialSourceMaskSymbol ε a t).operator volume = originalSignedNumerator Ω ε ha ht :=
  sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t)
    (originalSignedNumerator_selfAdjoint Ω ε ha ht)
    (radialSourceMaskSymbol_mul_originalNumerator Ω ε ha ht)

theorem radialSourceMaskSymbol_mul_cutoffNumerator
    {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (radialSourceMaskSymbol ε a t).operator volume *
      originalCutoffNumerator hf hL ε ha ht = originalCutoffNumerator hf hL ε ha ht := by
  apply sourceMask_mul_threeWeight
  · exact radialSourceMaskSymbol_mul_originalProduct ε ha ht 0 0
  · exact radialSourceMaskSymbol_mul_originalProduct ε ha ht 1 0
  · rw [mul_add, mul_smul_comm]
    congr 1
    · exact sourceMask_mul_sandwich _ _ _
        (radialSourceMaskSymbol_mul_originalProduct ε ha ht 0 0)
    · exact congrArg (fun Z => (2 : ℂ) • Z) (sourceMask_mul_sandwich _ _ _
        (radialSourceMaskSymbol_mul_originalProduct ε ha ht 0 0))

theorem cutoffNumerator_mul_radialSourceMaskSymbol
    {Ω : Opens (Point d)} {L α : ℝ} {f : Point d → ℝ}
    (hf : SpatialCutoffAdmissible Ω L α f) (hL : 0 ≤ L)
    (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    originalCutoffNumerator hf hL ε ha ht *
      (radialSourceMaskSymbol ε a t).operator volume = originalCutoffNumerator hf hL ε ha ht :=
  sourceMask_right_of_left (radialSourceMaskSymbol_selfAdjoint ε a t)
    (originalCutoffNumerator_selfAdjoint hf hL ε ha ht)
    (radialSourceMaskSymbol_mul_cutoffNumerator hf hL ε ha ht)

def sourceMaskedAngularWeight (ε : ℝ≥0) (a t : ℝ) (b : Point d → ℝ)
    (y : Point d) : ℝ :=
  physicalRadialSourceMask ε a t y * b y

theorem sourceMaskedAngularWeight_contDiff (ε : ℝ≥0) (a t : ℝ)
    {b : Point d → ℝ} {n : ℕ∞} (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (sourceMaskedAngularWeight ε a t b) :=
  (physicalRadialSourceMask_contDiff ε a t).mul hb

theorem sourceMaskedAngularWeight_abs_le (ε : ℝ≥0) (a t : ℝ)
    {b : Point d → ℝ} (hb : ∀ y, |b y| ≤ 1) (y : Point d) :
    |sourceMaskedAngularWeight ε a t b y| ≤ 1 := by
  rw [sourceMaskedAngularWeight, abs_mul,
    abs_of_nonneg (physicalRadialSourceMask_bounds ε a t y).1]
  exact (mul_le_mul (physicalRadialSourceMask_bounds ε a t y).2 (hb y)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem sourceMaskedAngularWeight_source (ε : ℝ≥0) {a t : ℝ} (ha : 0 < a)
    (b : Point d → ℝ) (y : Point d) (hy : physicalXSymbol ε ((d : ℝ) / 2) t y ≤ 0) :
    sourceMaskedAngularWeight ε a t b y = 0 := by
  rw [sourceMaskedAngularWeight, physicalRadialSourceMask_zero ε ha y hy, zero_mul]

theorem sourceMaskedAngularWeight_ne_zero {ε : ℝ≥0} {a t : ℝ}
    {b : Point d → ℝ} {y : Point d}
    (hy : sourceMaskedAngularWeight ε a t b y ≠ 0) : b y ≠ 0 :=
  (mul_ne_zero_iff.mp hy).2

theorem sourceMaskedAngularWeight_band (ε : ℝ≥0) (a t : ℝ)
    {b : Point d → ℝ} {s : Finset (Fin d)} (hb : PhysicalBandSupported s b) :
    PhysicalBandSupported s (sourceMaskedAngularWeight ε a t b) := by
  intro y hy
  rw [sourceMaskedAngularWeight, hb y hy, mul_zero]

end HighDimensionalNeumannPolya

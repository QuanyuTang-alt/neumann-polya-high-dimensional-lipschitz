module

public import HighDimensionalNeumannPolya.PrimaryAngularCutoffs
public import HighDimensionalNeumannPolya.LiteralSignedSourceFactors

/-!
Actual high outputs, auxiliary inputs and low prefixes of the smooth
primary splitting. Their derivative bounds grow linearly with the
number of processed signed coordinates, independently of dimension.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

abbrev PrimaryAngularStep (d : ℕ) := Fin d × Bool

def signedPrimaryCoordinate (q : PrimaryAngularStep d) (y : Point d) : ℝ :=
  if q.2 then y q.1 else -y q.1

theorem signedPrimaryCoordinate_contDiff (q : PrimaryAngularStep d) {n : ℕ∞} :
    ContDiff ℝ n (signedPrimaryCoordinate q) := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) q.1 : Point d →L[ℝ] ℝ).contDiff (n := n)
  change ContDiff ℝ n (fun y : Point d => if q.2 then y q.1 else -y q.1)
  by_cases hq : q.2
  · simpa [hq, EuclideanSpace.coe_proj] using h
  · simpa [hq, EuclideanSpace.coe_proj] using h.neg

theorem signedPrimaryCoordinate_lipschitz (q : PrimaryAngularStep d) :
    LipschitzWith 1 (signedPrimaryCoordinate q) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  have h := PiLp.norm_apply_le (x - y) q.1
  change ‖(if q.2 then x q.1 else -x q.1) -
    (if q.2 then y q.1 else -y q.1)‖ ≤ (1 : ℝ) * ‖x - y‖
  by_cases hq : q.2
  · simpa only [hq, ↓reduceIte, one_mul, PiLp.sub_apply] using h
  · simp only [hq, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [show -x q.1 - -y q.1 = -(x q.1 - y q.1) by ring, norm_neg]
    simpa only [PiLp.sub_apply] using h

theorem unitBoundedProduct_lipschitz {E : Type*} [NormedAddCommGroup E]
    {f g : E → ℝ} {K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hfv : ∀ y, ‖f y‖ ≤ 1) (hgv : ∀ y, ‖g y‖ ≤ 1) :
    LipschitzWith (K + L) (fun y => f y * g y) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  have he : f x * g x - f y * g y =
      f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  have h₁ := mul_le_mul (hfv x) (hg.norm_sub_le x y)
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h₂ := mul_le_mul (hf.norm_sub_le x y) (hgv y) (norm_nonneg _)
    (mul_nonneg K.coe_nonneg (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by simp only [NNReal.coe_add]; ring)

def primaryLowPrefix : List (PrimaryAngularStep d) → Point d → ℝ
  | [], _ => 1
  | q :: qs, y => primaryAngularFall (signedPrimaryCoordinate q y) * primaryLowPrefix qs y

def primaryHighWeight (qs : List (PrimaryAngularStep d)) (q : PrimaryAngularStep d)
    (y : Point d) : ℝ :=
  primaryLowPrefix qs y * primaryAngularRise (signedPrimaryCoordinate q y)

def primaryAuxiliaryWeight (qs : List (PrimaryAngularStep d)) (q : PrimaryAngularStep d)
    (y : Point d) : ℝ :=
  primaryHighWeight qs q y * primaryAngularFall (signedPrimaryCoordinate q y)

theorem primaryLowPrefix_contDiff (qs : List (PrimaryAngularStep d)) {n : ℕ∞} :
    ContDiff ℝ n (primaryLowPrefix qs) := by
  induction qs with
  | nil => exact contDiff_const
  | cons q qs ih => exact (primaryAngularFall_contDiff.comp
      (signedPrimaryCoordinate_contDiff q)).mul ih

theorem primaryHighWeight_contDiff (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) {n : ℕ∞} :
    ContDiff ℝ n (primaryHighWeight qs q) :=
  (primaryLowPrefix_contDiff qs).mul
    (primaryAngularRise_contDiff.comp (signedPrimaryCoordinate_contDiff q))

theorem primaryAuxiliaryWeight_contDiff (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) {n : ℕ∞} :
    ContDiff ℝ n (primaryAuxiliaryWeight qs q) :=
  (primaryHighWeight_contDiff qs q).mul
    (primaryAngularFall_contDiff.comp (signedPrimaryCoordinate_contDiff q))

theorem primaryLowPrefix_bounds (qs : List (PrimaryAngularStep d)) (y : Point d) :
    0 ≤ primaryLowPrefix qs y ∧ primaryLowPrefix qs y ≤ 1 := by
  induction qs with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons q qs ih =>
    exact ⟨mul_nonneg (primaryAngularFall_nonneg _) ih.1,
      (mul_le_mul (primaryAngularFall_le_one _) ih.2 ih.1 zero_le_one).trans_eq (by ring)⟩

theorem primaryHighWeight_bounds (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d) :
    0 ≤ primaryHighWeight qs q y ∧ primaryHighWeight qs q y ≤ 1 :=
  ⟨mul_nonneg (primaryLowPrefix_bounds qs y).1 (primaryAngularRise_nonneg _),
    (mul_le_mul (primaryLowPrefix_bounds qs y).2 (primaryAngularRise_le_one _)
      (primaryAngularRise_nonneg _) zero_le_one).trans_eq (by ring)⟩

theorem primaryAuxiliaryWeight_bounds (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d) :
    0 ≤ primaryAuxiliaryWeight qs q y ∧ primaryAuxiliaryWeight qs q y ≤ 1 :=
  ⟨mul_nonneg (primaryHighWeight_bounds qs q y).1 (primaryAngularFall_nonneg _),
    (mul_le_mul (primaryHighWeight_bounds qs q y).2 (primaryAngularFall_le_one _)
      (primaryAngularFall_nonneg _) zero_le_one).trans_eq (by ring)⟩

theorem primaryLowPrefix_norm_le (qs : List (PrimaryAngularStep d)) (y : Point d) :
    ‖primaryLowPrefix qs y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (primaryLowPrefix_bounds qs y).1]
  exact (primaryLowPrefix_bounds qs y).2

theorem primaryHighWeight_norm_le (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d) :
    ‖primaryHighWeight qs q y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (primaryHighWeight_bounds qs q y).1]
  exact (primaryHighWeight_bounds qs q y).2

theorem primaryAuxiliaryWeight_norm_le (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d) :
    ‖primaryAuxiliaryWeight qs q y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (primaryAuxiliaryWeight_bounds qs q y).1]
  exact (primaryAuxiliaryWeight_bounds qs q y).2

theorem primaryLowPrefix_lipschitz (qs : List (PrimaryAngularStep d)) :
    LipschitzWith ((qs.length : ℝ≥0) * primaryAngularDerivativeBound) (primaryLowPrefix qs) := by
  induction qs with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    rw [show primaryLowPrefix ([] : List (PrimaryAngularStep d)) =
      (fun _ : Point d => (1 : ℝ)) by funext y; rfl]
    exact LipschitzWith.const (1 : ℝ)
  | cons q qs ih =>
    have hq : LipschitzWith primaryAngularDerivativeBound
        (fun y : Point d => primaryAngularFall (signedPrimaryCoordinate q y)) := by
      simpa only [mul_one, Function.comp_def] using
        primaryAngularFall_lipschitz.comp (signedPrimaryCoordinate_lipschitz q)
    have h := unitBoundedProduct_lipschitz hq ih
      (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (primaryAngularFall_nonneg _)]
                   exact primaryAngularFall_le_one _)
      (primaryLowPrefix_norm_le qs)
    change LipschitzWith _ (fun y : Point d =>
      primaryAngularFall (signedPrimaryCoordinate q y) * primaryLowPrefix qs y)
    convert h using 1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem primaryHighWeight_lipschitz (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) :
    LipschitzWith (((qs.length : ℝ≥0) + 1) * primaryAngularDerivativeBound)
      (primaryHighWeight qs q) := by
  have hq : LipschitzWith primaryAngularDerivativeBound
      (fun y : Point d => primaryAngularRise (signedPrimaryCoordinate q y)) := by
    simpa only [mul_one, Function.comp_def] using
      primaryAngularRise_lipschitz.comp (signedPrimaryCoordinate_lipschitz q)
  have h := unitBoundedProduct_lipschitz (primaryLowPrefix_lipschitz qs) hq
    (primaryLowPrefix_norm_le qs)
    (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (primaryAngularRise_nonneg _)]
                 exact primaryAngularRise_le_one _)
  change LipschitzWith _ (fun y : Point d =>
    primaryLowPrefix qs y * primaryAngularRise (signedPrimaryCoordinate q y))
  convert h using 1
  ring

theorem primaryAuxiliaryWeight_lipschitz (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) :
    LipschitzWith (((qs.length : ℝ≥0) + 2) * primaryAngularDerivativeBound)
      (primaryAuxiliaryWeight qs q) := by
  have hq : LipschitzWith primaryAngularDerivativeBound
      (fun y : Point d => primaryAngularFall (signedPrimaryCoordinate q y)) := by
    simpa only [mul_one, Function.comp_def] using
      primaryAngularFall_lipschitz.comp (signedPrimaryCoordinate_lipschitz q)
  have h := unitBoundedProduct_lipschitz (primaryHighWeight_lipschitz qs q) hq
    (primaryHighWeight_norm_le qs q)
    (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (primaryAngularFall_nonneg _)]
                 exact primaryAngularFall_le_one _)
  change LipschitzWith _ (fun y : Point d =>
    primaryHighWeight qs q y * primaryAngularFall (signedPrimaryCoordinate q y))
  convert h using 1
  ring

theorem primaryLowPrefix_fderiv_le (qs : List (PrimaryAngularStep d)) (y : Point d) :
    ‖fderiv ℝ (primaryLowPrefix qs) y‖ ≤
      (qs.length : ℝ) * (primaryAngularDerivativeBound : ℝ) :=
  norm_fderiv_le_of_lipschitz ℝ (primaryLowPrefix_lipschitz qs)

theorem primaryHighWeight_fderiv_le (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d) :
    ‖fderiv ℝ (primaryHighWeight qs q) y‖ ≤
      ((qs.length : ℝ) + 1) * (primaryAngularDerivativeBound : ℝ) :=
  norm_fderiv_le_of_lipschitz ℝ (primaryHighWeight_lipschitz qs q)

theorem primaryAuxiliaryWeight_fderiv_le (qs : List (PrimaryAngularStep d))
    (q : PrimaryAngularStep d) (y : Point d) :
    ‖fderiv ℝ (primaryAuxiliaryWeight qs q) y‖ ≤
      ((qs.length : ℝ) + 2) * (primaryAngularDerivativeBound : ℝ) :=
  norm_fderiv_le_of_lipschitz ℝ (primaryAuxiliaryWeight_lipschitz qs q)

end HighDimensionalNeumannPolya

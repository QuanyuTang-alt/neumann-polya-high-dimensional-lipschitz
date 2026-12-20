module

public import HighDimensionalNeumannPolya.PrimarySplittingRows

/-!
Literal one-variable factors occurring in the rows of the smooth
primary matrix. The sign in the lower-left entry is retained.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

inductive PrimaryRotationKind
  | cosine
  | sine
  | negativeSine
  deriving DecidableEq

def primaryRotationProfile : PrimaryRotationKind → ℝ → ℝ
  | .cosine, u => Real.cos (primaryAngularAngle u)
  | .sine, u => Real.sin (primaryAngularAngle u)
  | .negativeSine, u => -Real.sin (primaryAngularAngle u)

theorem primaryRotationProfile_contDiff (k : PrimaryRotationKind) {n : ℕ∞} :
    ContDiff ℝ n (primaryRotationProfile k) := by
  cases k
  · exact primaryAngularAngle_contDiff.cos
  · exact primaryAngularAngle_contDiff.sin
  · exact primaryAngularAngle_contDiff.sin.neg

theorem primaryRotationProfile_norm_le (k : PrimaryRotationKind) (u : ℝ) :
    ‖primaryRotationProfile k u‖ ≤ 1 := by
  cases k
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _
  · simpa only [primaryRotationProfile, norm_neg, Real.norm_eq_abs] using
      Real.abs_sin_le_one (primaryAngularAngle u)

def primaryRotationDerivativeBound : ℝ≥0 :=
  ⟨12 * Real.pi * FrozenTrial.transitionDerivativeBound,
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      FrozenTrial.transitionDerivativeBound_pos.le⟩

theorem primaryRotationProfile_deriv_le (k : PrimaryRotationKind) (u : ℝ) :
    ‖deriv (primaryRotationProfile k) u‖ ≤ primaryRotationDerivativeBound := by
  have h := ((primaryAngularAngle_contDiff (n := 1)).differentiable
    (by norm_num) u).hasDerivAt
  cases k
  · rw [show deriv (primaryRotationProfile .cosine) u =
        -Real.sin (primaryAngularAngle u) * deriv primaryAngularAngle u from h.cos.deriv,
      norm_mul, norm_neg]
    exact (mul_le_mul (Real.abs_sin_le_one _) (primaryAngularAngle_deriv_le u)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [show deriv (primaryRotationProfile .sine) u =
        Real.cos (primaryAngularAngle u) * deriv primaryAngularAngle u from h.sin.deriv,
      norm_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (primaryAngularAngle_deriv_le u)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [show deriv (primaryRotationProfile .negativeSine) u =
        -(Real.cos (primaryAngularAngle u) * deriv primaryAngularAngle u) from h.sin.neg.deriv,
      norm_neg, norm_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (primaryAngularAngle_deriv_le u)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem primaryRotationProfile_lipschitz (k : PrimaryRotationKind) :
    LipschitzWith primaryRotationDerivativeBound (primaryRotationProfile k) :=
  lipschitzWith_of_nnNorm_deriv_le
    ((primaryRotationProfile_contDiff k (n := 1)).differentiable (by norm_num))
    (primaryRotationProfile_deriv_le k)

abbrev PrimaryRotationFactor (d : ℕ) := PrimaryAngularStep d × PrimaryRotationKind

def primaryRotationFactorValue {d : ℕ} (f : PrimaryRotationFactor d) (y : Point d) : ℝ :=
  primaryRotationProfile f.2 (signedPrimaryCoordinate f.1 y)

theorem primaryRotationFactorValue_contDiff {d : ℕ} (f : PrimaryRotationFactor d) {n : ℕ∞} :
    ContDiff ℝ n (primaryRotationFactorValue f) :=
  (primaryRotationProfile_contDiff f.2).comp (signedPrimaryCoordinate_contDiff f.1)

theorem primaryRotationFactorValue_norm_le {d : ℕ} (f : PrimaryRotationFactor d)
    (y : Point d) : ‖primaryRotationFactorValue f y‖ ≤ 1 :=
  primaryRotationProfile_norm_le f.2 _

theorem primaryRotationFactorValue_lipschitz {d : ℕ} (f : PrimaryRotationFactor d) :
    LipschitzWith primaryRotationDerivativeBound (primaryRotationFactorValue f) := by
  change LipschitzWith _ (fun y : Point d =>
    primaryRotationProfile f.2 (signedPrimaryCoordinate f.1 y))
  simpa only [mul_one, Function.comp_def] using
    (primaryRotationProfile_lipschitz f.2).comp (signedPrimaryCoordinate_lipschitz f.1)

def primaryRotationProduct {d : ℕ} (fs : List (PrimaryRotationFactor d)) (y : Point d) : ℝ :=
  (fs.map (fun f => primaryRotationFactorValue f y)).prod

theorem primaryRotationProduct_nil {d : ℕ} (y : Point d) :
    primaryRotationProduct ([] : List (PrimaryRotationFactor d)) y = 1 := rfl

theorem primaryRotationProduct_cons {d : ℕ} (f : PrimaryRotationFactor d)
    (fs : List (PrimaryRotationFactor d)) (y : Point d) :
    primaryRotationProduct (f :: fs) y =
      primaryRotationFactorValue f y * primaryRotationProduct fs y := rfl

theorem primaryRotationProduct_norm_le {d : ℕ} (fs : List (PrimaryRotationFactor d))
    (y : Point d) : ‖primaryRotationProduct fs y‖ ≤ 1 := by
  induction fs with
  | nil => change ‖(1 : ℝ)‖ ≤ 1; norm_num
  | cons f fs ih =>
    rw [primaryRotationProduct_cons, norm_mul]
    exact (mul_le_mul (primaryRotationFactorValue_norm_le f y) ih
      (norm_nonneg _) zero_le_one).trans_eq (by ring)

theorem primaryRotationProduct_contDiff {d : ℕ} (fs : List (PrimaryRotationFactor d))
    {n : ℕ∞} : ContDiff ℝ n (primaryRotationProduct fs) := by
  induction fs with
  | nil => exact contDiff_const
  | cons f fs ih => exact (primaryRotationFactorValue_contDiff f).mul ih

theorem primaryRotationProduct_lipschitz {d : ℕ} (fs : List (PrimaryRotationFactor d)) :
    LipschitzWith ((fs.length : ℝ≥0) * primaryRotationDerivativeBound)
      (primaryRotationProduct fs) := by
  induction fs with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    rw [show primaryRotationProduct ([] : List (PrimaryRotationFactor d)) =
      (fun _ : Point d => (1 : ℝ)) from funext (fun _ => rfl)]
    exact LipschitzWith.const (1 : ℝ)
  | cons f fs ih =>
    have h := unitBoundedProduct_lipschitz (primaryRotationFactorValue_lipschitz f) ih
      (primaryRotationFactorValue_norm_le f) (primaryRotationProduct_norm_le fs)
    change LipschitzWith _ (fun y => primaryRotationFactorValue f y * primaryRotationProduct fs y)
    convert h using 1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

end HighDimensionalNeumannPolya

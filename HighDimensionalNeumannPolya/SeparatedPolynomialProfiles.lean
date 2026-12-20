module

public import HighDimensionalNeumannPolya.SourceFiniteAngularMixing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
Finite separation of a five-variable polynomial after the original
compact envelopes are inserted. Every term is an actual compact smooth
radial profile, a bounded smooth Lipschitz angular profile and a bounded
smooth scalar parameter coefficient. All profiles are dimension free.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal Polynomial ContDiff

namespace HighDimensionalNeumannPolya

structure CompactSmoothPairProfile where
  profile : (ℝ × ℝ) → ℝ
  smooth : ContDiff ℝ ∞ profile
  compact : HasCompactSupport profile

namespace CompactSmoothPairProfile

def bound (a : CompactSmoothPairProfile) : ℝ≥0 :=
  ⟨max (a.smooth.continuous.bounded_above_of_compact_support a.compact).choose 0,
    le_max_right _ _⟩

theorem norm_le_bound (a : CompactSmoothPairProfile) (x : ℝ × ℝ) :
    ‖a.profile x‖ ≤ a.bound :=
  ((a.smooth.continuous.bounded_above_of_compact_support a.compact).choose_spec x).trans
    (le_max_left _ _)

def bounded (a : CompactSmoothPairProfile) : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  ⟨⟨a.profile, a.smooth.continuous⟩, ⟨2 * a.bound, fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (a.norm_le_bound x)
      (a.norm_le_bound y)).trans_eq (by ring))⟩⟩

def derivativeBound (a : CompactSmoothPairProfile) : ℝ≥0 :=
  ⟨max ((a.smooth.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (a.compact.fderiv (𝕜 := ℝ))).choose 0, le_max_right _ _⟩

theorem norm_fderiv_le_bound (a : CompactSmoothPairProfile) (x : ℝ × ℝ) :
    ‖fderiv ℝ a.profile x‖ ≤ a.derivativeBound :=
  (((a.smooth.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (a.compact.fderiv (𝕜 := ℝ))).choose_spec x).trans (le_max_left _ _)

theorem lipschitz (a : CompactSmoothPairProfile) :
    LipschitzWith a.derivativeBound a.profile :=
  lipschitzWith_of_nnNorm_fderiv_le (a.smooth.differentiable (by norm_num))
    a.norm_fderiv_le_bound

def mulPowers (a : CompactSmoothPairProfile) (m n : ℕ) : CompactSmoothPairProfile where
  profile x := a.profile x * x.1 ^ m * x.2 ^ n
  smooth := (a.smooth.mul (contDiff_fst.pow m)).mul (contDiff_snd.pow n)
  compact := a.compact.mul_right.mul_right

def scale (a : CompactSmoothPairProfile) (c : ℝ) : CompactSmoothPairProfile where
  profile x := c * a.profile x
  smooth := contDiff_const.mul a.smooth
  compact := a.compact.mul_left

end CompactSmoothPairProfile

def CompactRadialProfile.mulPower (u : CompactRadialProfile) (n : ℕ) :
    CompactRadialProfile where
  profile s := u.profile s * s ^ n
  smooth := u.smooth.mul (contDiff_id.pow n)
  compact := u.compact.mul_right

structure SeparatedScalarProfile where
  radial : CompactRadialProfile
  angular : CompactSmoothPairProfile
  parameter : CompactSmoothPairProfile

def SeparatedScalarProfile.weight (a : SeparatedScalarProfile) : SmoothAngularRadialWeight where
  radial := a.radial
  angular := a.angular.bounded
  smooth := a.angular.smooth.of_le (by norm_num)
  lipschitzConstant := a.angular.derivativeBound
  lipschitz := a.angular.lipschitz

def SeparatedScalarProfile.value (a : SeparatedScalarProfile) (z : Fin 5 → ℝ) : ℝ :=
  a.radial.profile (z 0) * a.angular.profile (z 1, z 2) *
    a.parameter.profile (z 3, z 4)

def separatedMonomialProfile (u : CompactRadialProfile)
    (a θ : CompactSmoothPairProfile) (k : Fin 5 →₀ ℕ) (c : ℝ) : SeparatedScalarProfile :=
  ⟨u.mulPower (k 0), a.mulPowers (k 1) (k 2), (θ.mulPowers (k 3) (k 4)).scale c⟩

def separatedPolynomialProfiles (p : MvPolynomial (Fin 5) ℝ)
    (u : CompactRadialProfile) (a θ : CompactSmoothPairProfile) :
    List SeparatedScalarProfile :=
  p.support.toList.map (fun k => separatedMonomialProfile u a θ k (p.coeff k))

theorem separatedMonomialProfile_value (u : CompactRadialProfile)
    (a θ : CompactSmoothPairProfile) (k : Fin 5 →₀ ℕ) (c : ℝ) (z : Fin 5 → ℝ) :
    (separatedMonomialProfile u a θ k c).value z =
      u.profile (z 0) * a.profile (z 1, z 2) * θ.profile (z 3, z 4) *
        (c * ∏ i : Fin 5, z i ^ k i) := by
  have hprod : (∏ i : Fin 5, z i ^ k i) =
      z 0 ^ k 0 * (z 1 ^ k 1 * (z 2 ^ k 2 * (z 3 ^ k 3 * z 4 ^ k 4))) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  rw [hprod]
  unfold separatedMonomialProfile SeparatedScalarProfile.value
    CompactRadialProfile.mulPower CompactSmoothPairProfile.mulPowers CompactSmoothPairProfile.scale
  ring

theorem separatedPolynomialProfiles_sum (p : MvPolynomial (Fin 5) ℝ)
    (u : CompactRadialProfile) (a θ : CompactSmoothPairProfile) (z : Fin 5 → ℝ) :
    ((separatedPolynomialProfiles p u a θ).map (fun v => v.value z)).sum =
      u.profile (z 0) * a.profile (z 1, z 2) * θ.profile (z 3, z 4) *
        MvPolynomial.eval z p := by
  unfold separatedPolynomialProfiles
  rw [List.map_map]
  dsimp only [Function.comp_def]
  simp_rw [separatedMonomialProfile_value]
  rw [Finset.sum_map_toList]
  rw [MvPolynomial.eval_eq', Finset.mul_sum]

def retainedXPolynomial : MvPolynomial (Fin 5) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 3

def retainedDenominatorPolynomial : MvPolynomial (Fin 5) ℝ :=
  MvPolynomial.X 3 + MvPolynomial.X 1 +
    2 * MvPolynomial.X 2 + MvPolynomial.X 4

def retainedSeparatedPolynomial (q r : ℝ[X]) : MvPolynomial (Fin 5) ℝ :=
  Polynomial.aeval retainedXPolynomial q * Polynomial.aeval retainedDenominatorPolynomial r

theorem retainedSeparatedPolynomial_eval (q r : ℝ[X]) (z : Fin 5 → ℝ) :
    MvPolynomial.eval z (retainedSeparatedPolynomial q r) =
      q.eval (z 0 + z 1 + z 3) * r.eval (z 3 + z 1 + 2 * z 2 + z 4) := by
  change MvPolynomial.aeval z (retainedSeparatedPolynomial q r) = _
  rw [retainedSeparatedPolynomial, map_mul,
    ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval z),
    ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval z)]
  simp only [retainedXPolynomial, retainedDenominatorPolynomial,
    map_add, map_mul, map_ofNat, MvPolynomial.aeval_X]
  rfl

theorem separatedPolynomialProfiles_retained_sum (q r : ℝ[X])
    (u : CompactRadialProfile) (a θ : CompactSmoothPairProfile) (z : Fin 5 → ℝ) :
    ((separatedPolynomialProfiles (retainedSeparatedPolynomial q r) u a θ).map
      (fun v => v.value z)).sum =
      u.profile (z 0) * a.profile (z 1, z 2) * θ.profile (z 3, z 4) *
        (q.eval (z 0 + z 1 + z 3) * r.eval (z 3 + z 1 + 2 * z 2 + z 4)) := by
  rw [separatedPolynomialProfiles_sum, retainedSeparatedPolynomial_eval]

end HighDimensionalNeumannPolya

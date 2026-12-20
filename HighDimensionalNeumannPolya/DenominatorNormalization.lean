module

public import HighDimensionalNeumannPolya.TraceClass
public import HighDimensionalNeumannPolya.PositiveSpectralSubspace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
Normalization by the actual inverse square root of a strictly positive
denominator square. The strict positive index bound remains valid when
the original index is infinite.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem scalar_operator_strictlyPositive {t : ℝ} (ht : 0 < t) :
    IsStrictlyPositive ((t : ℂ) • (1 : H →L[ℂ] H)) := by
  have he : algebraMap ℝ (H →L[ℂ] H) t = (t : ℂ) • 1 := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    exact (algebraMap_smul ℂ t u).symm
  exact he ▸ (isStrictlyPositive_algebraMap (A := H →L[ℂ] H) ht)

theorem operator_strictlyPositive_of_lower_bound (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) {t : ℝ} (ht : 0 < t)
    (hlo : ∀ u, t * ‖u‖ ^ 2 ≤ (⟪u, B u⟫_ℂ).re) : IsStrictlyPositive B := by
  let L : H →L[ℂ] H := (t : ℂ) • 1
  have hL : IsStrictlyPositive L := scalar_operator_strictlyPositive ht
  have hle : L ≤ B := by
    rw [ContinuousLinearMap.le_def]
    have hDiff := hB.sub (IsSelfAdjoint.of_nonneg hL.nonneg)
    refine ⟨hDiff.isSymmetric, fun u => ?_⟩
    change 0 ≤ (⟪(B - L) u, u⟫_ℂ).re
    have he : ⟪(B - L) u, u⟫_ℂ = ⟪u, (B - L) u⟫_ℂ := hDiff.isSymmetric u u
    rw [he, sub_apply, inner_sub_right, Complex.sub_re]
    change 0 ≤ (⟪u, B u⟫_ℂ).re - (⟪u, (t : ℂ) • u⟫_ℂ).re
    rw [inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change 0 ≤ (⟪u, B u⟫_ℂ).re - t * RCLike.re (inner ℂ u u)
    rw [inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (hlo u)
  exact hL.of_le hle

def inverseDenominatorSqrt (B : H →L[ℂ] H) : H →L[ℂ] H := CFC.rpow B (-(1 / 2) : ℝ)

def normalizedNumerator (Z B : H →L[ℂ] H) : H →L[ℂ] H :=
  inverseDenominatorSqrt B * Z * inverseDenominatorSqrt B

theorem inverseDenominatorSqrt_selfAdjoint (B : H →L[ℂ] H) :
    IsSelfAdjoint (inverseDenominatorSqrt B) :=
  IsSelfAdjoint.of_nonneg CFC.rpow_nonneg

theorem inverseDenominatorSqrt_isUnit (B : H →L[ℂ] H) (hB : IsStrictlyPositive B) :
    IsUnit (inverseDenominatorSqrt B) := hB.isUnit.cfcRpow _ hB.nonneg

theorem inverseDenominatorSqrt_conjugate (B : H →L[ℂ] H) (hB : IsStrictlyPositive B) :
    inverseDenominatorSqrt B * B * inverseDenominatorSqrt B = 1 :=
  CFC.conjugate_rpow_neg_one_half B hB

theorem sqrt_mul_inverseDenominatorSqrt (B : H →L[ℂ] H) (hB : IsStrictlyPositive B) :
    CFC.sqrt B * inverseDenominatorSqrt B = 1 := by
  rw [CFC.sqrt_eq_rpow, inverseDenominatorSqrt]
  exact CFC.rpow_mul_rpow_neg (1 / 2) hB

theorem inverseDenominatorSqrt_mul_sqrt (B : H →L[ℂ] H) (hB : IsStrictlyPositive B) :
    inverseDenominatorSqrt B * CFC.sqrt B = 1 := by
  rw [CFC.sqrt_eq_rpow, inverseDenominatorSqrt]
  exact CFC.rpow_neg_mul_rpow (1 / 2) hB

theorem inverseDenominatorSqrt_eq_of_positive_square_root_inverse
    (B S W : H →L[ℂ] H) (hB : IsStrictlyPositive B) (hS : 0 ≤ S)
    (hSS : S * S = B) (hWS : W * S = 1) :
    inverseDenominatorSqrt B = W := by
  have hsqrt : CFC.sqrt B = S := CFC.sqrt_unique hSS hS
  calc
    inverseDenominatorSqrt B = (W * S) * inverseDenominatorSqrt B := by
      rw [hWS, one_mul]
    _ = W := by
      rw [mul_assoc, ← hsqrt, sqrt_mul_inverseDenominatorSqrt B hB, mul_one]

theorem normalizedNumerator_sub_one (Z B : H →L[ℂ] H) (hB : IsStrictlyPositive B) :
    normalizedNumerator Z B - 1 =
      inverseDenominatorSqrt B * (Z - B) * inverseDenominatorSqrt B := by
  let W := inverseDenominatorSqrt B
  have he : W * (Z - B) * W = W * Z * W - W * B * W :=
    (congrArg (fun T : H →L[ℂ] H => T * W) (mul_sub W Z B)).trans
      (sub_mul (W * Z) (W * B) W)
  exact ((congrArg (fun T : H →L[ℂ] H => W * Z * W - T)
    (inverseDenominatorSqrt_conjugate B hB)).symm.trans he.symm)

theorem normalizedNumerator_selfAdjoint {Z : H →L[ℂ] H} (hZ : IsSelfAdjoint Z)
    (B : H →L[ℂ] H) : IsSelfAdjoint (normalizedNumerator Z B) := by
  rw [isSelfAdjoint_iff, normalizedNumerator, star_mul, star_mul,
    (inverseDenominatorSqrt_selfAdjoint B).star_eq, hZ.star_eq]
  exact mul_assoc _ _ _

theorem normalizedNumerator_sub_one_selfAdjoint {Z : H →L[ℂ] H} (hZ : IsSelfAdjoint Z)
    (B : H →L[ℂ] H) : IsSelfAdjoint (normalizedNumerator Z B - 1) :=
  (normalizedNumerator_selfAdjoint hZ B).sub (IsSelfAdjoint.one (H →L[ℂ] H))

theorem normalizedNumerator_isTraceClass {Z : H →L[ℂ] H} (hZ : IsTraceClass Z)
    (B : H →L[ℂ] H) : IsTraceClass (normalizedNumerator Z B) :=
  (hZ.comp_left (inverseDenominatorSqrt B)).comp_right (inverseDenominatorSqrt B)

theorem selfAdjoint_congruence_inner (W S : H →L[ℂ] H) (hW : IsSelfAdjoint W) (u : H) :
    ⟪u, (W * S * W) u⟫_ℂ = ⟪W u, S (W u)⟫_ℂ :=
  (hW.isSymmetric u (S (W u))).symm

theorem operatorPositiveIndex_congruence_le (W S : H →L[ℂ] H) (hW : IsSelfAdjoint W) :
    operatorPositiveIndex (W * S * W) ≤ operatorPositiveIndex S := by
  apply sSup_le
  rintro n ⟨U, hfin, rfl, hU⟩
  let : FiniteDimensional ℂ U := hfin
  have hinj : Function.Injective (W.toLinearMap.domRestrict U) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hun
    have hp := hU u hun
    rw [selfAdjoint_congruence_inner W S hW] at hp
    change W (u : H) = 0 at hu
    simp only [hu, inner_zero_left, Complex.zero_re] at hp
    exact lt_irrefl 0 hp
  let V := U.map W.toLinearMap
  let f : U →ₗ[ℂ] V := W.toLinearMap.submoduleMap U
  have hfi : Function.Injective f := by
    intro u v huv
    apply hinj
    exact congrArg (fun w : V => (w : H)) huv
  have hfs : Function.Surjective f := LinearMap.submoduleMap_surjective _ _
  let e : U ≃ₗ[ℂ] V := LinearEquiv.ofBijective f ⟨hfi, hfs⟩
  have hVfin : FiniteDimensional ℂ V := FiniteDimensional.of_surjective f hfs
  have hdim : Module.finrank ℂ U = Module.finrank ℂ V := e.finrank_eq
  have hV : IsOperatorPositiveSubspace S V := by
    intro v hv
    obtain ⟨u, hu⟩ := hfs v
    have hun : u ≠ 0 := by
      intro hz
      apply hv
      rw [← hu, hz, map_zero]
    have hp := hU u hun
    rw [selfAdjoint_congruence_inner W S hW] at hp
    have hval : W (u : H) = (v : H) := congrArg (fun w : V => (w : H)) hu
    rwa [hval] at hp
  apply le_sSup
  exact ⟨V, hVfin, by rw [hdim], hV⟩

theorem normalizedNumerator_index_le (Z B : H →L[ℂ] H) (hB : IsStrictlyPositive B) :
    operatorPositiveIndex (normalizedNumerator Z B - 1) ≤ operatorPositiveIndex (Z - B) := by
  rw [normalizedNumerator_sub_one Z B hB]
  exact operatorPositiveIndex_congruence_le _ _ (inverseDenominatorSqrt_selfAdjoint B)

theorem normalizedNumerator_index_eq (Z B : H →L[ℂ] H) (hB : IsStrictlyPositive B) :
    operatorPositiveIndex (normalizedNumerator Z B - 1) = operatorPositiveIndex (Z - B) := by
  apply le_antisymm (normalizedNumerator_index_le Z B hB)
  let V := CFC.sqrt B
  let W := inverseDenominatorSqrt B
  let S := Z - B
  have hcancel : V * (W * S * W) * V = S := by
    calc
      _ = (V * W) * S * (W * V) := by simp only [mul_assoc]
      _ = S := by
        rw [sqrt_mul_inverseDenominatorSqrt B hB, inverseDenominatorSqrt_mul_sqrt B hB,
          one_mul, mul_one]
  have he : V * (normalizedNumerator Z B - 1) * V = Z - B :=
    (congrArg (fun T : H →L[ℂ] H => V * T * V)
      (normalizedNumerator_sub_one Z B hB)).trans hcancel
  exact (congrArg operatorPositiveIndex he).symm.le.trans
    (operatorPositiveIndex_congruence_le V (normalizedNumerator Z B - 1)
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)))

end HighDimensionalNeumannPolya

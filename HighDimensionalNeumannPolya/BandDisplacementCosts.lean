module

public import HighDimensionalNeumannPolya.TrialBandMass
public import HighDimensionalNeumannPolya.BandAxisMass
public import HighDimensionalNeumannPolya.GridFilteredBracket

/-! Both types of coordinate differences are controlled by the Gaussian
moments already estimated over the frame law. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def angleValue (p : PrimaryRotationFactor d) (ξ : Point d) :=
  primaryRotationFactorValue p (physicalMomentum ξ)

def lineWeight (ε : ℝ≥0) (a t : ℝ) (i : SignedSlot d) (p : PrimaryRotationFactor d)
    (ξ η : Point d) :=
  (angleValue p ξ-angleValue p η)^2 * (slotRoot ε a t i ξ^2 * (frozenRootSymbol ε a t η^2)^2)

theorem continuous_angleValue (p : PrimaryRotationFactor d) : Continuous (angleValue p) :=
  (primaryRotationFactorValue_lipschitz p).continuous.comp
    (show Continuous (physicalMomentum (d:=d)) by unfold physicalMomentum; fun_prop)

theorem continuous_lineWeight (ε : ℝ≥0) (a t : ℝ) (i : SignedSlot d) (p : PrimaryRotationFactor d) :
    Continuous (Function.uncurry (lineWeight ε a t i p)) :=
  ((((continuous_angleValue p).comp continuous_fst).sub
    ((continuous_angleValue p).comp continuous_snd)).pow 2).mul
      ((((slotRoot_continuous ε a t i).comp continuous_fst).pow 2).mul
        ((((trialRoot_continuous ε a t).comp continuous_snd).pow 2).pow 2))

theorem line_difference (p : PrimaryRotationFactor d) (v ξ : Point d) :
    (angleValue p ξ - angleValue p (ξ+v))^2 ≤
      (primaryRotationDerivativeBound:ℝ)^2 * |physicalMomentum v p.1.1|^2 := by
  have h : |angleValue p ξ - angleValue p (ξ+v)| ≤
      (primaryRotationDerivativeBound:ℝ) *
        |physicalMomentum ξ p.1.1 - physicalMomentum (ξ+v) p.1.1| :=
    (signedRotationProfile_angular p.1.2 p.2).lip _ _
  rw [physicalMomentum_add,PiLp.add_apply,show ∀ x y : ℝ, x-(x+y) = -y by intros; ring,abs_neg] at h
  rw [← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

namespace BandVolumes
variable {ε : ℝ≥0} {T t : ℝ} {e : Point d} (h : BandVolumes ε T t e)
include h

theorem line_integral (a : ℝ) (i : SignedSlot d) (p : PrimaryRotationFactor d) (v : Point d) :
    (∫ ξ in frozenSupportIntersection ε t v, lineWeight ε a t i p ξ (ξ+v)) ≤
      ((primaryRotationDerivativeBound:ℝ)^2 * angularMass ε T * slotDecay (1/64) i * unitWeyl d) *
        axisMoment (bandRate ε) 1 p.1.1 v := by
  let A := frozenSupportIntersection ε t v
  let M := (primaryRotationDerivativeBound:ℝ)^2 * |physicalMomentum v p.1.1|^2
  let f := fun ξ => slotRoot ε a t i ξ^2 * (frozenRootSymbol ε a t (ξ+v)^2)^2
  have hi : IntegrableOn f A :=
    (((slotRoot_continuous ε a t i).pow 2).mul
      ((((trialRoot_continuous ε a t).comp (continuous_id.add continuous_const)).pow 2).pow 2)
        ).continuousOn.integrableOn_compact (intersection_compact _ _ _)
  have hh : IntegrableOn (fun ξ => lineWeight ε a t i p ξ (ξ+v)) A :=
    ((continuous_lineWeight ε a t i p).comp
      (continuous_id.prodMk (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
        (intersection_compact _ _ _)
  have ht := integral_mono hh (hi.const_mul M) (fun ξ =>
    mul_le_mul_of_nonneg_right (line_difference p v ξ)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [integral_const_mul] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (h.endpoint_overlap a i v)
    (show 0 ≤ M by unfold M; positivity)).trans_eq ?_)
  unfold M axisMoment bandDecay
  ring

theorem coordinate_integral (n : ℕ) (k : Fin d) (v : Point d) :
    (∫ ξ in frozenSupportIntersection ε t v, coordinateCost k n ξ (ξ+v)) ≤
      (frozenOverlapMassBound ε 6 T * unitWeyl d) * axisMoment (bandRate ε) n k v := by
  simp_rw [coordinateCost_shift]
  rw [setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h.intersection_volume v) (pow_nonneg (abs_nonneg _) _)
    ).trans_eq (by unfold axisMoment bandDecay; ring)

end BandVolumes
end HighDimensionalNeumannPolya

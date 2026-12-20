module

public import HighDimensionalNeumannPolya.FrameCountMeasurable
public import HighDimensionalNeumannPolya.SharpVarianceScale

/-! Relative counts for the constant cutoff. The integrable bound
for the threshold integral here only needs to hold at each fixed
frame and domain. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
namespace NormalizedDomain
variable (X : NormalizedDomain) {a u v : ℝ} (ε : ℝ≥0) (ha : 0 < a) (ht : 0 < t)
  (p : OrdinaryFrozenParameters X.d ε) (U : OrthogonalFrame X.d)

theorem unity_op :
    (originalRow X.d).op (AngularCountRow.trial (X.unity.rotate U) ε ha ht).operator =
      originalSignedNumerator (X.frameDomain U) ε ha ht := by
  rw [originalRow,AngularCountRow.input_central,(X.unity.rotate U).unit_trial rfl rfl]
  rfl

theorem sample_average (hε : 0 < (ε:ℝ)) {s : ℝ} (hs : 1/2 ≤ s) :
    Averages (admissibleLaw X.d ε) (fun p => X.sample ε ha ht p U s)
      ((X.unity.rotate U).relativeCount ε ha ht s) := by
  have hd : 1 ≤ (X.d:ℝ)/2 := by
    have h : 2 ≤ (X.d:ℝ) := by exact_mod_cast X.hd
    linarith
  have hl : 0 < s := by linarith
  let C := X.unity.rotate U
  have h₁ := (originalRow X.d).count_integrable C ha ht hd hε hl
  have h₂ := (originalRow X.d).classical_integrable hε ha t hl.le
  have he : domainVolume (C.Ω : Set (Point X.d)) = X.Ω.vol :=
    orthogonalDomain_domainVolume (frameIsometry U).symm X.Ω.domain
  have hv : Averages (admissibleLaw X.d ε)
      (fun p => rowCount ht ((originalRow X.d).op (AngularCountRow.trial C ε ha ht).operator) s p -
        domainVolume (C.Ω : Set (Point X.d)) * (originalRow X.d).classicalCount p a t s)
      (C.relativeCount ε ha ht s) :=
    (Averages.mk h₁ rfl).sub ((Averages.mk h₂ rfl).const_mul _)
  apply hv.congr
  filter_upwards with p
  rw [he,sample,frameOperator_eq,rowCount,X.unity_op]

def countCap :=
  upperCount (originalSignedNumerator (X.frameDomain U) ε ha ht) (1/2*t^2) +
    X.Ω.vol * volume.real (trialBand (d:=X.d) ε t)

theorem sample_le {s : ℝ} (hs : 1/2 ≤ s) :
    ‖X.sample ε ha ht p U s‖ ≤ X.countCap ε ha ht U := by
  have hs' : 0 < s := by linarith
  let T := originalSignedNumerator (X.frameDomain U) ε ha ht
  have hc := originalSignedNumerator_isTraceClass (X.frameDomain U)
    (X.frameDomain_finite U) ε ha ht
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (upperCount_nonneg _ _),X.frameOperator_eq]
    refine (upperCount_sandwich hc (p.inverse_self ht) ht (p.inverse_norm ht) hs').trans ?_
    apply upperCount_shift_le hc (by positivity)
    rw [sub_self,norm_zero]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  rw [norm_mul,Real.norm_of_nonneg X.Ω.vol_pos.le]
  exact mul_le_mul_of_nonneg_left
    (((originalRow X.d).test_integrable p ha t hs'.le).2) X.Ω.vol_pos.le

def smoothed (u v : ℝ) (p : OrdinaryFrozenParameters X.d ε) (U : OrthogonalFrame X.d) :=
  (originalSquareSmoothFrameRelativeTrace X.Ω.domain ε ha ht p.2.property.1
    p.1.val p.1.property (intervalStep u v) U).re

theorem smoothed_eq (hu : 1/2 ≤ u) (huv : u < v) :
    X.smoothed ε ha ht u v p U =
      ∫ s, X.sample ε ha ht p U (max (1/2) s) ∂intervalLaw u v := by
  refine (X.frameDistribution_interval ε ha ht p U hu huv).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [intervalLaw_supported huv] with s hs
  rw [max_eq_right (hu.trans hs.1),X.sample_eq _ _ _ _ _ (hu.trans hs.1)]

end NormalizedDomain
end HighDimensionalNeumannPolya

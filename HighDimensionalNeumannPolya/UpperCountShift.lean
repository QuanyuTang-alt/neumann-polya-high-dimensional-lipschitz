module

public import HighDimensionalNeumannPolya.StrictTraceIndex
public import HighDimensionalNeumannPolya.PositiveIndexPullback
public import HighDimensionalNeumannPolya.NuclearPositiveIndex
public import HighDimensionalNeumannPolya.WholeNumeratorIndex

/-! Strict upper counting under an operator-norm perturbation.
A one-sided threshold shift protects the strict convention at atoms. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
namespace HighDimensionalNeumannPolya
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T S : H →L[ℂ] H} {l s : ℝ}

def upperCount (T : H →L[ℂ] H) (l : ℝ) : ℝ :=
  (operatorPositiveIndex (T - (l:ℂ) • 1)).toNat

theorem upperCount_nonneg (T : H →L[ℂ] H) (l : ℝ) : 0 ≤ upperCount T l :=
  Nat.cast_nonneg _

theorem shift_inner (T : H →L[ℂ] H) (l : ℝ) (x : H) :
    (⟪x,(T - (l:ℂ) • 1) x⟫_ℂ).re = (⟪x,T x⟫_ℂ).re - l * ‖x‖^2 :=
  scalarShift_inner T l x

theorem index_shift_le (h : ‖T-S‖ ≤ l-s) :
    operatorPositiveIndex (T - (l:ℂ) • 1) ≤ operatorPositiveIndex (S - (s:ℂ) • 1) := by
  apply operatorPositiveIndex_le_of_pullback _ _ (LinearMap.id : H →ₗ[ℂ] H)
  intro x
  rw [shift_inner,LinearMap.id_apply,shift_inner]
  have hi : (⟪x,(T-S) x⟫_ℂ).re ≤ ‖x‖ * ((l-s) * ‖x‖) :=
    (re_inner_le_norm (𝕜:=ℂ) x _).trans (mul_le_mul_of_nonneg_left
      (((T-S).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  rw [sub_apply,inner_sub_right,Complex.sub_re] at hi
  nlinarith only [hi]

variable [CompleteSpace H]

theorem upperCount_eq (ht : IsSelfAdjoint T) (l : ℝ) :
    upperCount T l = (Module.finrank ℂ (positiveSpectralSubspace (T - (l:ℂ) • 1)) : ℝ) := by
  rw [upperCount,operatorPositiveIndex_eq_spectral_dimension _
    (ht.sub (by simp [isSelfAdjoint_iff]))]
  rfl

theorem upperCount_shift_le (hc : IsTraceClass S) (hs : 0 < s) (h : ‖T-S‖ ≤ l-s) :
    upperCount T l ≤ upperCount S s :=
  Nat.cast_le.mpr (ENat.toNat_le_toNat (index_shift_le h) (hc.operatorPositiveIndex_lt_top hs).ne)

theorem upperCount_right (ht : IsSelfAdjoint T) (hc : IsTraceClass T)
    (hl : 0 < l) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 l)) (hvl : ∀ n, l ≤ v n) :
    ∀ᶠ n in atTop, upperCount T (v n) = upperCount T l := by
  classical
  let e := hc.eigenbasis ht
  let w := (e.finite_above hc hl).toFinset
  let u := w.filter (fun i => l < e.val i)
  have hu (i : e.ι) : i ∈ u ↔ l < e.val i := by
    rw [Finset.mem_filter]
    exact ⟨And.right,fun hi => ⟨(e.finite_above hc hl).mem_toFinset.mpr hi.le,hi⟩⟩
  have he : ∀ᶠ n in atTop, ∀ i ∈ u, v n < e.val i :=
    (eventually_all_finset u).mpr fun i hi => hv.eventually (gt_mem_nhds ((hu i).mp hi))
  filter_upwards [he] with n hn
  have hn' (i : e.ι) : i ∈ u ↔ v n < e.val i :=
    ⟨hn i,fun h => (hu i).mpr ((hvl n).trans_lt h)⟩
  rw [upperCount,upperCount,e.strict_card_index ht u hn',e.strict_card_index ht u hu]

end HighDimensionalNeumannPolya

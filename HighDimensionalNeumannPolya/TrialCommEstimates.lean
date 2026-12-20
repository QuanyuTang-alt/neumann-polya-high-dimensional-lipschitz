module

public import HighDimensionalNeumannPolya.TrialSlotCommPower
public import HighDimensionalNeumannPolya.TrialBandMass
public import HighDimensionalNeumannPolya.SourceCommTransfer
public import HighDimensionalNeumannPolya.BandRootLoss

/-! Bounds for the loss at the edge of the band and the final
Hilbert--Schmidt factor with a cutoff. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
namespace BandVolumes
variable {ε : ℝ≥0} {T t : ℝ} {e : Point d} (h : BandVolumes ε T t e)
open GridSource

def boundaryConstant (ε : ℝ≥0) (T L K : ℝ) :=
  2*K + 9*((1+T)*frozenOverlapMassBound ε 6 T)*sourceConstant L
def finalConstant (ε : ℝ≥0) (T L K : ℝ) :=
  2*K + 8*angularMass ε T*sourceConstant L

variable {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (C : GridSource d)
include h ha hK

theorem boundary_estimate (hb : commPower (positionIndicator C.Ω) (frozenRootSymbol ε a t) ≤
    ENNReal.ofReal (K*(C.S*unitWeyl d))) :
    C.bandLoss ε a t ≤ boundaryConstant ε T C.L K * (C.S*unitWeyl d) := by
  have hc := trialRoot_continuous (d:=d) ε a t
  obtain ⟨hf,he⟩ := band_support_integral hc (fun _ hx => trialBand_root_zero ε ha t hx)
  have hs := C.S_nonneg
  have hw := unitWeyl_pos h.dim
  have hh := C.commMass_transfer hc hf (by positivity) hb
  have hm := he.le.trans (h.root_mass a)
  have ht := C.price_nonneg
  refine (C.bandLoss_le ε ha t).trans ((add_le_add (mul_le_mul_of_nonneg_right hm ht)
    (hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)) ht))
        (by norm_num)))).trans_eq ?_)
  unfold boundaryConstant price
  ring

theorem final_estimate (i : SignedSlot d) (hb : commPower (positionIndicator C.Ω) (slotRoot ε a t i) ≤
    ENNReal.ofReal (K*slotDecay (1/64) i*(C.S*unitWeyl d))) :
    bandIntegral ε t (commRow C.p (slotRoot ε a t i)) ≤
      finalConstant ε T C.L K * slotDecay (1/64) i * (C.S*unitWeyl d) := by
  have hc := slotRoot_continuous ε a t i
  have hx (ξ : Point d) (hy : ξ ∉ trialBand ε t) : slotRoot ε a t i ξ = 0 :=
    by rw [slotRoot,trialBand_root_zero ε ha t hy,mul_zero]
  obtain ⟨hf,he⟩ := band_support_integral hc hx
  have hs := C.S_nonneg
  have hw := unitWeyl_pos h.dim
  have hu := slotDecay_pos (1/64) i
  have hh := C.commMass_transfer hc hf (by positivity) hb
  have hm := he.le.trans (h.endpoint_root a i)
  have ht := C.price_nonneg
  refine ((bandIntegral_le_commMass ε t (C.commRow_p hc hf)).trans hh).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)) ht))
        (by norm_num)).trans_eq ?_)
  unfold finalConstant price
  ring

end BandVolumes
end HighDimensionalNeumannPolya

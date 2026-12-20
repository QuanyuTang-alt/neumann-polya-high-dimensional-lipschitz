module

public import HighDimensionalNeumannPolya.CompactParameterDerivative

/-!
Principal logarithms of compactly supported rational families. The numerator
is independent of the active complex parameter. A tube neighborhood of the
compact frequency set simultaneously excludes denominator zeros and the
logarithmic cut.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem compactRational_hasDerivAt_traceLog
    {N : Point d → ℂ} {q q' : ℂ × Point d → ℂ} {K : Set (Point d)} {z : ℂ}
    (hN : Continuous N) (hq : Continuous q) (hq' : Continuous q')
    (hK : IsCompact K) (hsupp : ∀ ξ, ξ ∉ K → N ξ = 0)
    (hdiff : ∀ w ξ, HasDerivAt (fun v => q (v, ξ)) (q' (w, ξ)) w)
    (hqz : ∀ ξ ∈ K, q (z, ξ) ≠ 0)
    (hslit : ∀ ξ ∈ K, 1 - N ξ / q (z, ξ) ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ => ∫ ξ, Complex.log (1 - N ξ / q (w, ξ)))
      (∫ ξ, (N ξ * q' (z, ξ) / q (z, ξ) ^ 2) / (1 - N ξ / q (z, ξ))) z := by
  let s : Set (ℂ × Point d) := {p | q p ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage hq
  have hNjoint : Continuous (fun p : ℂ × Point d => N p.2) :=
    hN.comp continuous_snd
  have hc : ContinuousOn (fun p : ℂ × Point d => 1 - N p.2 / q p) s :=
    continuousOn_const.sub (hNjoint.continuousOn.div hq.continuousOn (fun _ hp => hp))
  let n := s ∩ (fun p : ℂ × Point d => 1 - N p.2 / q p) ⁻¹' Complex.slitPlane
  have hn : IsOpen n := hc.isOpen_inter_preimage hs Complex.isOpen_slitPlane
  have hp : ({z} : Set ℂ) ×ˢ K ⊆ n := by
    rintro ⟨w, ξ⟩ ⟨hw, hξ⟩
    rw [mem_singleton_iff] at hw
    change w = z at hw
    subst w
    exact ⟨hqz ξ hξ, hslit ξ hξ⟩
  obtain ⟨u, v, huopen, _, hzu, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hn hp
  have hz : z ∈ u := hzu (mem_singleton z)
  have hunit : ∀ p ∈ u ×ˢ K, q p ≠ 0 := by
    intro p hp
    exact (huv (show p ∈ u ×ˢ v from ⟨hp.1, hKv hp.2⟩)).1
  have hvar : ContinuousOn (fun p : ℂ × Point d => N p.2 / q p) (u ×ˢ K) :=
    hNjoint.continuousOn.div hq.continuousOn hunit
  have hder : ContinuousOn (fun p : ℂ × Point d => -(N p.2 * q' p / q p ^ 2))
      (u ×ˢ K) :=
    ((hNjoint.mul hq').continuousOn.div (hq.pow 2).continuousOn
      (fun p hp => pow_ne_zero _ (hunit p hp))).neg
  have h := compactParameter_hasDerivAt_principalLog_integral
    (huopen.mem_nhds hz) hK hvar hder (fun w hw ξ hξ => by
      convert (hasDerivAt_const w (N ξ)).div (hdiff w ξ)
        (hunit (w, ξ) ⟨hw, hξ⟩) using 1;
        simp only [zero_mul, zero_sub, neg_div])
    (fun w hw ξ hξ => (huv (show (w, ξ) ∈ u ×ˢ v from ⟨hw, hKv hξ⟩)).2)
    (fun _ ξ hξ => by rw [hsupp ξ hξ, zero_div])
    (fun ξ hξ => by rw [hsupp ξ hξ, zero_mul, zero_div, neg_zero])
  simpa only [neg_neg] using h

end HighDimensionalNeumannPolya

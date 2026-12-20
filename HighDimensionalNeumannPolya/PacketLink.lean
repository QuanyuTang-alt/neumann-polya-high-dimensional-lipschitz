module

public import HighDimensionalNeumannPolya.FreeFrequencyPacket
public import HighDimensionalNeumannPolya.FreeSliceSymbol
public import HighDimensionalNeumannPolya.MomentumCellAverage

/-! Entrywise representation of free compressions, their measurability,
and their identification with finite resolvents off a null set. -/

@[expose] public noncomputable section
open Module MeasureTheory Filter
open scoped InnerProductSpace
namespace HighDimensionalNeumannPolya

variable {d n : ℕ} {ι ι' K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

namespace FreePacket
variable (D : FreePacket d ι K) (E : FreePacket d ι' J) (s : ParameterSlice d n)

def compressed (S : Finset ι) (x : ParameterSpace n) : K →L[ℂ] K :=
  ∑ i ∈ S, (s.freeSymbol (D.p i) (D.y i) x)⁻¹ • InnerProductSpace.rankOne ℂ (D.F i) (D.F i)

def link (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') (x : ParameterSpace n) :=
  (D.compressed s S x).comp (U.comp (E.compressed s T x))

omit [CompleteSpace K] in
theorem compressed_measurable [FiniteDimensional ℂ K] (S : Finset ι) : Measurable (D.compressed s S) := by
  unfold compressed
  refine Finset.measurable_fun_sum S fun i _ => ?_
  exact ((s.freeSymbol_continuous _ _).measurable.inv).smul measurable_const

theorem compressed_ae [Nontrivial (ParameterSpace n)] (S : Finset ι) :
    (fun x => compressedResolvent (s.matrix (D.block S) x) (D.columns S)) =ᵐ[volume]
      D.compressed s S := by
  have hh : ∀ᵐ x : ParameterSpace n, ∀ i : S,
      s.freeSymbol (D.p i) (D.y i) x ≠ 0 :=
    ae_all_iff.mpr fun i => s.freeSymbol_ae_ne _ _
  filter_upwards [hh] with x hx
  have he : s.matrix (D.block S) x = finiteBasisDiagonal (D.block S).b
      (fun i : S => s.freeSymbol (D.p i) (D.y i) x) := by
    unfold ParameterSlice.matrix physicalMatrixFamily
    rw [show (D.block S).A = 0 from rfl, sub_zero]
    rfl
  rw [he]
  exact D.packet_resolvent_sum S (fun i => s.freeSymbol (D.p i) (D.y i) x)
    (fun i hi => hx ⟨i,hi⟩)

omit [CompleteSpace K] [CompleteSpace J] in
theorem link_expansion (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') (x : ParameterSpace n) :
    D.link E s U S T x =
      ∑ i ∈ S, ∑ j ∈ T,
        ((s.freeSymbol (D.p i) (D.y i) x)⁻¹ * (s.freeSymbol (E.p j) (E.y j) x)⁻¹ *
          ⟪D.F i, U (E.F j)⟫_ℂ) • InnerProductSpace.rankOne ℂ (D.F i) (E.F j) := by
  ext z
  simp only [link, compressed, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

omit [CompleteSpace K] [CompleteSpace J] in
theorem link_measurable (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') :
    Measurable (D.link E s U S T) :=
  measurable_link (D.compressed_measurable s S) (E.compressed_measurable s T) U

theorem weighted_integrable {ρ : ParameterSpace n → ℝ} (hi : Integrable ρ)
    (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') :
    Integrable (fun x => ρ x * capNorm (D.link E s U S T x)) :=
  integrable_capNorm hi (D.link_measurable E s U S T)

theorem law_integrable (U : J →L[ℂ] K) (S : Finset ι) (T : Finset ι') :
    Integrable (fun x => capNorm (D.link E s U S T x)) s.law := by
  let := s.law_probability
  exact (integrable_const (μ := s.law) (finrank ℂ K : ℝ)).mono'
    (capNorm_continuous.measurable.comp (D.link_measurable E s U S T)).aestronglyMeasurable
    (Eventually.of_forall fun _ => by rw [Real.norm_of_nonneg (capNorm_nonneg _)]; exact capNorm_le_dim _)

end FreePacket
end HighDimensionalNeumannPolya

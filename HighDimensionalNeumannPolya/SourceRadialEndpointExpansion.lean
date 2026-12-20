module

public import HighDimensionalNeumannPolya.RadialEndpointDotIdentity
public import HighDimensionalNeumannPolya.SourceRadialShiftDifferentiation
public import HighDimensionalNeumannPolya.WordDescriptorVariations
public import HighDimensionalNeumannPolya.FiniteTraceSums

/-!
The endpoint dot identity assembled at every derivative position of a
literal source word. All radial and displacement corrections are
explicit operators; no estimate on these corrections is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def sourceRadialEndpointMiddle (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  a.kind.operator Ω τ hτ * sourceRadialWordOperator Ω v τ hτ s.before

def sourceRadialEndpointTail (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (s : FirstWordDescriptor SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  s.edge.kind.operator Ω τ hτ * sourceRadialWordOperator Ω v τ hτ s.after

def sourceRadialEndpointShift (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  (a.weight.symbol v).operator volume * sourceRadialEndpointMiddle Ω v τ hτ a s *
    (s.edge.weight.derivative.symbol v).operator volume *
      sourceRadialEndpointTail Ω v τ hτ s

def sourceRadialEndpointDot (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  radialEndpointDotOperator a.weight s.edge.weight.derivative v
    (sourceRadialEndpointMiddle Ω v τ hτ a s) *
      sourceRadialEndpointTail Ω v τ hτ s

def sourceRadialEndpointCorrection (Ω : Opens (Point d)) (v t : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  ((a.weight.timesArgument.symbol v).operator volume *
      sourceRadialEndpointMiddle Ω v τ hτ a s *
        (s.edge.weight.derivative.symbol v).operator volume +
    (a.weight.symbol v).operator volume *
      sourceRadialEndpointMiddle Ω v τ hτ a s *
        (s.edge.weight.derivative.timesArgument.symbol v).operator volume +
    radialEndpointDisplacementOperator a.weight s.edge.weight.derivative v t
      (sourceRadialEndpointMiddle Ω v τ hτ a s)) *
        sourceRadialEndpointTail Ω v τ hτ s

def sourceRadialFirstShift (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  a.derivative.operator Ω v τ hτ * sourceRadialWordOperator Ω v τ hτ as

def sourceRadialFirstCorrection (Ω : Opens (Point d)) (v : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  (2 : ℂ) • ((a.weight.derivative.timesArgument.symbol v).operator volume *
    a.kind.operator Ω τ hτ * sourceRadialWordOperator Ω v τ hτ as)

def sourceRadialTransportCorrection (Ω : Opens (Point d)) (v t : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) : FreeL2 d →L[ℂ] FreeL2 d :=
  sourceRadialFirstCorrection Ω v τ hτ a as +
    ((firstWordDescriptors as).map (sourceRadialEndpointCorrection Ω v t τ hτ a)).sum

theorem sourceRadialEndpointShift_insertion (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter) :
    sourceRadialEndpointShift Ω v τ hτ a s =
      a.operator Ω v τ hτ * s.insertion (SourceRadialLetter.operator Ω v τ hτ)
        (fun b => b.derivative.operator Ω v τ hτ) := by
  simp only [sourceRadialEndpointShift, sourceRadialEndpointMiddle, sourceRadialEndpointTail,
    FirstWordDescriptor.insertion, sourceRadialWordOperator, SourceRadialLetter.operator,
    SourceRadialLetter.derivative, mul_assoc]

theorem sourceRadialShiftVariation_endpoint_expansion (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    sourceRadialShiftVariation Ω v τ hτ (a :: as) =
      sourceRadialFirstShift Ω v τ hτ a as +
        ((firstWordDescriptors as).map (sourceRadialEndpointShift Ω v τ hτ a)).sum := by
  change sourceRadialFirstShift Ω v τ hτ a as +
    a.operator Ω v τ hτ * sourceRadialShiftVariation Ω v τ hτ as = _
  rw [sourceRadialShiftVariation, operatorWordVariation_descriptors]
  rw [show sourceRadialEndpointShift Ω v τ hτ a =
    fun s => a.operator Ω v τ hτ *
      s.insertion (SourceRadialLetter.operator Ω v τ hτ)
        (fun b => b.derivative.operator Ω v τ hτ) from
          funext (sourceRadialEndpointShift_insertion Ω v hτ a)]
  congr 1
  simpa only [mul_one, List.map_map, Function.comp_def] using
    (finiteWord_sum_sandwich (a.operator Ω v τ hτ) 1
      ((firstWordDescriptors as).map
        (FirstWordDescriptor.insertion (SourceRadialLetter.operator Ω v τ hτ)
          (fun b => b.derivative.operator Ω v τ hτ)))).symm

theorem sourceRadialDotCoordinate_endpoint_expansion (Ω : Opens (Point d)) (v : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter) (as : List SourceRadialLetter) :
    (∑ j : Fin d, sourceRadialDotCoordinate Ω v τ hτ a as j) =
      (∑ j : Fin d, radialCoordinateSquareOperator a.weight.derivative v j) *
        a.kind.operator Ω τ hτ * sourceRadialWordOperator Ω v τ hτ as +
          ((firstWordDescriptors as).map (sourceRadialEndpointDot Ω v τ hτ a)).sum := by
  unfold sourceRadialDotCoordinate
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [CompactMomentumLetter.base, CompactMomentumLetter.coordinate,
      CompactMomentumLetter.ofRadial, SourceRadialLetter.derivative,
      radialCoordinateSquareOperator, Finset.sum_mul, mul_assoc]
  · have h (j : Fin d) :
        ((CompactMomentumLetter.ofRadial a v).coordinate j).base Ω τ hτ *
            sourceRadialCoordinateVariation Ω v τ hτ j as =
          ((firstWordDescriptors as).map (fun s =>
            radialCoordinateOperator a.weight v j *
              sourceRadialEndpointMiddle Ω v τ hτ a s *
                radialCoordinateOperator s.edge.weight.derivative v j *
                  sourceRadialEndpointTail Ω v τ hτ s)).sum := by
      rw [sourceRadialCoordinateVariation, operatorWordVariation_descriptors]
      have he (s : FirstWordDescriptor SourceRadialLetter) :
          ((CompactMomentumLetter.ofRadial a v).coordinate j).base Ω τ hτ *
            s.insertion (SourceRadialLetter.operator Ω v τ hτ)
              (fun b => ((CompactMomentumLetter.ofRadial b.derivative v).coordinate j).base Ω τ hτ) =
          radialCoordinateOperator a.weight v j *
              sourceRadialEndpointMiddle Ω v τ hτ a s *
                radialCoordinateOperator s.edge.weight.derivative v j *
                  sourceRadialEndpointTail Ω v τ hτ s := by
        simp only [FirstWordDescriptor.insertion, CompactMomentumLetter.base,
          CompactMomentumLetter.coordinate, CompactMomentumLetter.ofRadial,
          SourceRadialLetter.derivative, radialCoordinateOperator,
          sourceRadialEndpointMiddle, sourceRadialEndpointTail, sourceRadialWordOperator,
          mul_assoc]
      simp_rw [← he]
      simpa only [mul_one, List.map_map, Function.comp_def] using
        (finiteWord_sum_sandwich
          (((CompactMomentumLetter.ofRadial a v).coordinate j).base Ω τ hτ) 1
          ((firstWordDescriptors as).map
            (FirstWordDescriptor.insertion (SourceRadialLetter.operator Ω v τ hτ)
              (fun b => ((CompactMomentumLetter.ofRadial b.derivative v).coordinate j).base
                Ω τ hτ)))).symm
    simp_rw [h]
    rw [← list_sum_coordinate_sum]
    congr 1
    apply List.map_congr_left
    intro s _
    exact (Finset.sum_mul _ _ _).symm

theorem sourceRadialEndpointDot_eq_shift_sub_correction (Ω : Opens (Point d))
    {v t : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter)
    (s : FirstWordDescriptor SourceRadialLetter)
    (ha : v + a.weight.radius ≤ t)
    (hs : v + s.edge.weight.derivative.radius ≤ t) :
    (2 : ℂ) • sourceRadialEndpointDot Ω v τ hτ a s =
      (2 * (↑((d : ℝ) / 2 + v) : ℂ)) • sourceRadialEndpointShift Ω v τ hτ a s -
        sourceRadialEndpointCorrection Ω v t τ hτ a s := by
  unfold sourceRadialEndpointDot sourceRadialEndpointShift sourceRadialEndpointCorrection
  rw [← smul_mul_assoc, radialEndpointDotOperator_eq _ _ ha hs]
  simp only [sub_mul, add_mul, smul_mul_assoc]
  abel

theorem sourceRadial_transport_operator_identity (Ω : Opens (Point d))
    {v t : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) (a : SourceRadialLetter)
    (as : List SourceRadialLetter) (ha : v + a.weight.radius ≤ t)
    (hs : ∀ b ∈ as, v + b.weight.derivative.radius ≤ t) :
    (2 : ℂ) • (∑ j : Fin d, sourceRadialDotCoordinate Ω v τ hτ a as j) =
      (2 * (↑((d : ℝ) / 2 + v) : ℂ)) •
          sourceRadialShiftVariation Ω v τ hτ (a :: as) -
        sourceRadialTransportCorrection Ω v t τ hτ a as := by
  rw [sourceRadialDotCoordinate_endpoint_expansion,
    radialCoordinateSquareOperator_sum, sourceRadialShiftVariation_endpoint_expansion]
  have he :
      (2 : ℂ) • ((firstWordDescriptors as).map
          (sourceRadialEndpointDot Ω v τ hτ a)).sum =
        (2 * (↑((d : ℝ) / 2 + v) : ℂ)) •
            ((firstWordDescriptors as).map (sourceRadialEndpointShift Ω v τ hτ a)).sum -
          ((firstWordDescriptors as).map (sourceRadialEndpointCorrection Ω v t τ hτ a)).sum := by
    have hmem (s : FirstWordDescriptor SourceRadialLetter)
        (h : s ∈ firstWordDescriptors as) :
        (2 : ℂ) • sourceRadialEndpointDot Ω v τ hτ a s =
          (2 * (↑((d : ℝ) / 2 + v) : ℂ)) • sourceRadialEndpointShift Ω v τ hτ a s -
            sourceRadialEndpointCorrection Ω v t τ hτ a s := by
      apply sourceRadialEndpointDot_eq_shift_sub_correction Ω hτ a s ha
      apply hs s.edge
      rw [← firstWordDescriptors_spec as s h]
      simp [FirstWordDescriptor.word]
    generalize firstWordDescriptors as = ss at *
    induction ss with
    | nil =>
      simp only [List.map_nil, List.sum_nil,
        smul_zero (A := FreeL2 d →L[ℂ] FreeL2 d) (2 : ℂ),
        smul_zero (A := FreeL2 d →L[ℂ] FreeL2 d)
          (2 * (↑((d : ℝ) / 2 + v) : ℂ)), sub_zero]
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, smul_add,
        hmem s List.mem_cons_self, ih (fun q hq => hmem q (List.mem_cons_of_mem s hq))]
      abel
  simp only [smul_add, sub_mul, smul_mul_assoc] at *
  rw [he]
  unfold sourceRadialTransportCorrection sourceRadialFirstShift sourceRadialFirstCorrection
    SourceRadialLetter.operator SourceRadialLetter.derivative
  simp only [smul_sub, smul_smul]
  module

end HighDimensionalNeumannPolya

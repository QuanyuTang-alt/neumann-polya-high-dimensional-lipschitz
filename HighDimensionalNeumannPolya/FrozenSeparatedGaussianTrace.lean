module

public import HighDimensionalNeumannPolya.FrozenRetainedCoefficients
public import HighDimensionalNeumannPolya.SeparatedFullAngularMixing

/-!
The finite Gaussian expression is an integral of genuine frozen radial
source traces. This identifies the finite expression exactly, before any
approximation or analytic cutoff is removed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Polynomial InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def SeparatedScalarProfile.frozenSymbol (s : SeparatedScalarProfile)
    (ε : ℝ≥0) (t : ℝ) (r y : Point d) : BoundedSymbol (Point d) :=
  boundedSymbolRealScale
    (s.parameterValue t r * angularProfile ε r s.angular.profile y) (s.radial.symbol 0)

theorem SeparatedScalarProfile.frozenSymbol_eq_value (s : SeparatedScalarProfile)
    (ε : ℝ≥0) (t : ℝ) (r y ξ : Point d) :
    (s.frozenSymbol ε t r y).symbol ξ =
      (s.value (frozenScalarCoordinates ε t r y (shellX d 0 ξ)) : ℂ) := by
  change ((s.parameter.profile (t, ‖r‖ ^ 2) *
    s.angular.profile (angularParameters ε r y) : ℝ) : ℂ) *
      (s.radial.profile (shellX d 0 ξ) : ℂ) =
    ((s.radial.profile (shellX d 0 ξ) *
      s.angular.profile (physicalRegularization ε y, ⟪y, r⟫_ℝ) *
        s.parameter.profile (t, ‖r‖ ^ 2) : ℝ) : ℂ)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  unfold angularParameters physicalRegularization
  ring

def separatedFrozenSumSymbol (as : List SeparatedScalarProfile) (ε : ℝ≥0)
    (t : ℝ) (r y : Point d) : BoundedSymbol (Point d) :=
  boundedSymbolListSum (as.map (fun s => s.frozenSymbol ε t r y))

theorem separatedFrozenSumSymbol_eq_sum (as : List SeparatedScalarProfile) (ε : ℝ≥0)
    (t : ℝ) (r y ξ : Point d) :
    (separatedFrozenSumSymbol as ε t r y).symbol ξ =
      (separatedScalarSum as (frozenScalarCoordinates ε t r y (shellX d 0 ξ)) : ℂ) := by
  unfold separatedFrozenSumSymbol
  rw [boundedSymbolListSum_symbol, List.map_map]
  simp_rw [Function.comp_def, SeparatedScalarProfile.frozenSymbol_eq_value]
  induction as with
  | nil => rfl
  | cons s as ih =>
    simpa only [List.map_cons, List.sum_cons, separatedScalarSum, Complex.ofReal_add] using
      congrArg (fun x : ℂ =>
        (s.value (frozenScalarCoordinates ε t r y (shellX d 0 ξ)) : ℂ) + x) ih

theorem frozenRetainedApproximationSymbol_eq_separatedFrozenSumSymbol (ε : ℝ≥0)
    (t : ℝ) (r y : Point d) (q w : ℝ[X]) (u : CompactRadialProfile)
    (α θ : CompactSmoothPairProfile) (ξ : Point d) :
    (frozenRetainedApproximationSymbol ε t r y q w u α θ).symbol ξ =
      (separatedFrozenSumSymbol
        (separatedPolynomialProfiles (retainedSeparatedPolynomial q w) u α θ)
        ε t r y).symbol ξ := by
  rw [separatedFrozenSumSymbol_eq_sum, separatedScalarSum_polynomial]
  rfl

def separatedFrozenCoefficient (xs : List SeparatedSourceCoefficient)
    (ε : ℝ≥0) (t : ℝ) (r y : Point d) : ℂ :=
  separatedSourceParameter xs t r *
    (angularProfile ε r (sourceFrameAngularProduct (separatedSourceLetters xs)) y : ℂ)

theorem separatedFrozenCoefficient_eq_product (xs : List SeparatedSourceCoefficient)
    (ε : ℝ≥0) (t : ℝ) (r y : Point d) :
    separatedFrozenCoefficient xs ε t r y =
      (xs.map (fun s =>
        ((s.profile.parameterValue t r *
          angularProfile ε r s.profile.angular.profile y : ℝ) : ℂ))).prod := by
  induction xs with
  | nil =>
    change (1 : ℂ) * (1 : ℂ) = 1
    exact mul_one _
  | cons s xs ih =>
    change ((s.profile.parameterValue t r : ℂ) * separatedSourceParameter xs t r) *
      ((s.profile.angular.profile (angularParameters ε r y) *
        sourceFrameAngularProduct (separatedSourceLetters xs) (angularParameters ε r y) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul]
    change _ = ((s.profile.parameterValue t r *
      angularProfile ε r s.profile.angular.profile y : ℝ) : ℂ) *
        (xs.map (fun s => ((s.profile.parameterValue t r *
          angularProfile ε r s.profile.angular.profile y : ℝ) : ℂ))).prod
    rw [← ih, Complex.ofReal_mul]
    unfold separatedFrozenCoefficient angularProfile
    ring

theorem separatedFrozenSourceWord_operator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (t : ℝ) (r y : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List SeparatedSourceCoefficient) :
    scalarSourceWordOperator Ω τ hτ xs (fun s => s.profile.frozenSymbol ε t r y)
      SeparatedSourceCoefficient.kind =
      separatedFrozenCoefficient xs ε t r y •
        sourceRadialWordOperator Ω 0 τ hτ
          (sourceFrameRadialLetters (separatedSourceLetters xs)) := by
  rw [separatedFrozenCoefficient_eq_product]
  induction xs with
  | nil =>
    change (1 : FreeL2 d →L[ℂ] FreeL2 d) = (1 : ℂ) • 1
    exact (one_smul ℂ _).symm
  | cons s xs ih =>
    change ((s.profile.frozenSymbol ε t r y).operator volume * s.kind.operator Ω τ hτ) *
      scalarSourceWordOperator Ω τ hτ xs (fun s => s.profile.frozenSymbol ε t r y)
        SeparatedSourceCoefficient.kind = _
    rw [ih, SeparatedScalarProfile.frozenSymbol, boundedSymbolRealScale_operator,
      smul_mul_assoc, smul_mul_smul_comm]
    rfl

theorem separatedFrozenSourceWord_freeValue (xs : List SeparatedSourceCoefficient)
    (ε : ℝ≥0) (t : ℝ) (r y ξ : Point d) :
    scalarSourceFreeValue xs (fun s => s.profile.frozenSymbol ε t r y) ξ =
      separatedFrozenCoefficient xs ε t r y *
        scalarRadialWord 0 (sourceFrameRadialLetters (separatedSourceLetters xs)) ξ := by
  rw [separatedFrozenCoefficient_eq_product]
  simp only [scalarSourceFreeValue, SeparatedScalarProfile.frozenSymbol, boundedSymbolRealScale,
    scalarRadialWord, sourceFrameRadialLetters, separatedSourceLetters,
    List.map_map, Function.comp_def, SourceFrameCompactLetter.radialLetter,
    SeparatedSourceCoefficient.sourceLetter, SeparatedScalarProfile.sourceLetter]
  exact List.prod_map_mul

theorem separatedFrozenSourceWord_relativeTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r y : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List SeparatedSourceCoefficient) (hn : 2 ≤ xs.length) :
    scalarSourceRelativeTrace Ω τ hτ xs (fun s => s.profile.frozenSymbol ε t r y)
      SeparatedSourceCoefficient.kind =
      separatedFrozenCoefficient xs ε t r y *
        sourceRadialListRelativeTrace Ω 0 τ hτ
          (sourceFrameRadialLetters (separatedSourceLetters xs)) := by
  have hlen : 2 ≤ (sourceFrameRadialLetters (separatedSourceLetters xs)).length := by
    simp only [sourceFrameRadialLetters, separatedSourceLetters, List.length_map]
    exact hn
  have hclass := sourceRadialWord_isTraceClass_of_length Ω hfinite 0 hτ _ hlen
  unfold scalarSourceRelativeTrace
  rw [separatedFrozenSourceWord_operator, operatorTrace_smul hclass]
  simp_rw [separatedFrozenSourceWord_freeValue]
  rw [integral_const_mul]
  unfold sourceRadialListRelativeTrace sourceRadialFreeCoefficient
  simp only [sourceFrameRadialLetters, separatedSourceLetters, List.map_map, Function.comp_def,
    SourceFrameCompactLetter.radialLetter, SeparatedSourceCoefficient.sourceLetter,
    SeparatedScalarProfile.sourceLetter]
  ring

theorem separatedFrozenSourceWord_integrable (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List SeparatedSourceCoefficient) (hn : 2 ≤ xs.length) :
    Integrable (fun y => scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.profile.frozenSymbol ε t r y) SeparatedSourceCoefficient.kind)
      (relativeGaussian d) := by
  simp_rw [separatedFrozenSourceWord_relativeTrace Ω hfinite ε t r _ τ hτ xs hn]
  exact ((integrable_gaussian_angularProfile ε r
    (sourceFrameAngularProduct (separatedSourceLetters xs))).ofReal.const_mul _).mul_const _

theorem integral_separatedFrozenSourceWord (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (xs : List SeparatedSourceCoefficient) (hn : 2 ≤ xs.length) :
    (∫ y, scalarSourceRelativeTrace Ω τ hτ xs
      (fun s => s.profile.frozenSymbol ε t r y) SeparatedSourceCoefficient.kind
      ∂relativeGaussian d) =
      separatedSourceParameter xs t r *
        sourceFrameGaussianRelativeTrace Ω ε r τ hτ (separatedSourceLetters xs) := by
  simp_rw [separatedFrozenSourceWord_relativeTrace Ω hfinite ε t r _ τ hτ xs hn]
  unfold separatedFrozenCoefficient
  rw [integral_mul_const, integral_const_mul, integral_complex_ofReal]
  rw [sourceFrameGaussianRelativeTrace, gaussianAngularMean, mul_assoc]

theorem separatedFrozenFullChoices_operator (Ω : Opens (Point d)) (ε : ℝ≥0)
    (t : ℝ) (r y : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (gs : List SeparatedSourceGroup) :
    scalarSourceWordOperator Ω τ hτ gs
      (fun g => separatedFrozenSumSymbol g.profiles ε t r y) SeparatedSourceGroup.kind =
      ((separatedFullSourceChoices gs).map (fun xs =>
        scalarSourceWordOperator Ω τ hτ xs
          (fun s => s.profile.frozenSymbol ε t r y) SeparatedSourceCoefficient.kind)).sum := by
  have hg (g : SeparatedSourceGroup) :
      (separatedFrozenSumSymbol g.profiles ε t r y).operator volume * g.kind.operator Ω τ hτ =
      (g.terms.map (fun s => (s.profile.frozenSymbol ε t r y).operator volume *
        s.kind.operator Ω τ hτ)).sum := by
    rw [separatedFrozenSumSymbol, boundedSymbolListSum_operator, List.map_map,
      ← List.sum_map_mul_right]
    simp only [SeparatedSourceGroup.terms, List.map_map, Function.comp_def]
  simp only [scalarSourceWordOperator]
  simp_rw [hg]
  have he := separatedCoefficientChoices_prod_sum (gs.map SeparatedSourceGroup.terms)
    (fun s : SeparatedSourceCoefficient =>
      (s.profile.frozenSymbol ε t r y).operator volume * s.kind.operator Ω τ hτ)
  simp only [List.map_map, Function.comp_def] at he
  exact he.symm

theorem separatedFrozenFullChoices_freeValue (gs : List SeparatedSourceGroup) (ε : ℝ≥0)
    (t : ℝ) (r y ξ : Point d) :
    scalarSourceFreeValue gs (fun g => separatedFrozenSumSymbol g.profiles ε t r y) ξ =
      ((separatedFullSourceChoices gs).map (fun xs =>
        scalarSourceFreeValue xs (fun s => s.profile.frozenSymbol ε t r y) ξ)).sum := by
  have hg (g : SeparatedSourceGroup) :
      (separatedFrozenSumSymbol g.profiles ε t r y).symbol ξ =
      (g.terms.map (fun s => (s.profile.frozenSymbol ε t r y).symbol ξ)).sum := by
    rw [separatedFrozenSumSymbol, boundedSymbolListSum_symbol, List.map_map]
    simp only [SeparatedSourceGroup.terms, List.map_map, Function.comp_def]
  simp only [scalarSourceFreeValue]
  simp_rw [hg]
  have he := separatedCoefficientChoices_prod_sum (gs.map SeparatedSourceGroup.terms)
    (fun s : SeparatedSourceCoefficient => (s.profile.frozenSymbol ε t r y).symbol ξ)
  simp only [List.map_map, Function.comp_def] at he
  exact he.symm

theorem separatedFrozenFullChoices_relativeTrace (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r y : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (gs : List SeparatedSourceGroup) (hn : 2 ≤ gs.length) :
    scalarSourceRelativeTrace Ω τ hτ gs
      (fun g => separatedFrozenSumSymbol g.profiles ε t r y) SeparatedSourceGroup.kind =
      ((separatedFullSourceChoices gs).map (fun xs =>
        scalarSourceRelativeTrace Ω τ hτ xs (fun s => s.profile.frozenSymbol ε t r y)
          SeparatedSourceCoefficient.kind)).sum := by
  let cs := separatedFullSourceChoices gs
  have hlen (xs) (hx : xs ∈ cs) :
      2 ≤ (sourceFrameRadialLetters (separatedSourceLetters xs)).length := by
    simp only [sourceFrameRadialLetters, List.length_map]
    rw [separatedFullSourceChoices_length gs xs hx]
    exact hn
  have htc (xs) (hx : xs ∈ cs) :
      IsTraceClass (scalarSourceWordOperator Ω τ hτ xs
        (fun s => s.profile.frozenSymbol ε t r y) SeparatedSourceCoefficient.kind) := by
    rw [separatedFrozenSourceWord_operator]
    exact (sourceRadialWord_isTraceClass_of_length Ω hfinite 0 hτ _ (hlen xs hx)).smul _
  have hi (xs) (hx : xs ∈ cs) :
      Integrable (fun ξ : Point d =>
        scalarSourceFreeValue xs (fun s => s.profile.frozenSymbol ε t r y) ξ) := by
    simp_rw [separatedFrozenSourceWord_freeValue]
    apply (scalarRadialWord_integrable 0
      (sourceFrameRadialLetters (separatedSourceLetters xs)) ?_).const_mul
    intro h
    have hl := hlen xs hx
    rw [h, List.length_nil] at hl
    omega
  have hfree (xs) (hx : xs ∈ cs) :
      (xs.map (fun s => s.kind.freeScalar)).prod =
        (gs.map (fun g => g.kind.freeScalar)).prod := by
    have he := congrArg (List.map RadialKernelKind.freeScalar)
      (separatedFullSourceChoices_kinds gs xs hx)
    simp only [List.map_map, Function.comp_def] at he
    exact congrArg List.prod he
  have htr :
      operatorTrace (scalarSourceWordOperator Ω τ hτ gs
        (fun g => separatedFrozenSumSymbol g.profiles ε t r y) SeparatedSourceGroup.kind) =
      (cs.map (fun xs => operatorTrace (scalarSourceWordOperator Ω τ hτ xs
        (fun s => s.profile.frozenSymbol ε t r y) SeparatedSourceCoefficient.kind))).sum := by
    rw [separatedFrozenFullChoices_operator, (operatorTrace_list_sum cs _ htc).2]
  have hfi :
      (∫ ξ : Point d,
        scalarSourceFreeValue gs (fun g => separatedFrozenSumSymbol g.profiles ε t r y) ξ) =
      (cs.map (fun xs => ∫ ξ : Point d,
        scalarSourceFreeValue xs (fun s => s.profile.frozenSymbol ε t r y) ξ)).sum := by
    simp_rw [separatedFrozenFullChoices_freeValue]
    exact integral_list_map_sum volume cs _ hi
  have hm :
      cs.map (fun xs => scalarSourceRelativeTrace Ω τ hτ xs
        (fun s => s.profile.frozenSymbol ε t r y) SeparatedSourceCoefficient.kind) =
      cs.map (fun xs => operatorTrace (scalarSourceWordOperator Ω τ hτ xs
        (fun s => s.profile.frozenSymbol ε t r y) SeparatedSourceCoefficient.kind) -
        ((domainVolume (Ω : Set (Point d)) : ℂ) * (gs.map (fun g => g.kind.freeScalar)).prod) *
          ∫ ξ : Point d, scalarSourceFreeValue xs
            (fun s => s.profile.frozenSymbol ε t r y) ξ) := by
    apply List.map_congr_left
    intro xs hx
    unfold scalarSourceRelativeTrace
    rw [hfree xs hx]
  rw [hm, complex_list_sum_sub, List.sum_map_mul_left]
  unfold scalarSourceRelativeTrace
  rw [htr, hfi]

theorem separatedFullSourceGaussianTrace_eq_frozenIntegral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (gs : List SeparatedSourceGroup) (hn : 2 ≤ gs.length) :
    separatedFullSourceGaussianTrace Ω ε t r τ hτ gs =
      ∫ y, ((separatedFullSourceChoices gs).map (fun xs =>
        scalarSourceRelativeTrace Ω τ hτ xs (fun s => s.profile.frozenSymbol ε t r y)
          SeparatedSourceCoefficient.kind)).sum ∂relativeGaussian d := by
  have hlen (xs) (hx : xs ∈ separatedFullSourceChoices gs) : 2 ≤ xs.length := by
    have h := separatedFullSourceChoices_length gs xs hx
    simp only [separatedSourceLetters, List.length_map] at h
    omega
  have hi (xs) (hx : xs ∈ separatedFullSourceChoices gs) :=
    separatedFrozenSourceWord_integrable Ω hfinite ε t r τ hτ xs (hlen xs hx)
  rw [integral_list_map_sum (relativeGaussian d) (separatedFullSourceChoices gs) _ hi]
  unfold separatedFullSourceGaussianTrace
  apply congrArg List.sum
  apply List.map_congr_left
  intro xs hx
  exact (integral_separatedFrozenSourceWord Ω hfinite ε t r τ hτ xs (hlen xs hx)).symm

theorem separatedFullSourceGaussianTrace_eq_actualFrozenIntegral (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ε : ℝ≥0)
    (t : ℝ) (r : Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (gs : List SeparatedSourceGroup) (hn : 2 ≤ gs.length) :
    Integrable (fun y => scalarSourceRelativeTrace Ω τ hτ gs
      (fun g => separatedFrozenSumSymbol g.profiles ε t r y) SeparatedSourceGroup.kind)
      (relativeGaussian d) ∧
    separatedFullSourceGaussianTrace Ω ε t r τ hτ gs =
      ∫ y, scalarSourceRelativeTrace Ω τ hτ gs
        (fun g => separatedFrozenSumSymbol g.profiles ε t r y) SeparatedSourceGroup.kind
        ∂relativeGaussian d := by
  have hlen (xs) (hx : xs ∈ separatedFullSourceChoices gs) : 2 ≤ xs.length := by
    have h := separatedFullSourceChoices_length gs xs hx
    simp only [separatedSourceLetters, List.length_map] at h
    omega
  have hi := integrable_list_map_sum (relativeGaussian d) (separatedFullSourceChoices gs) _
    (fun xs hx => separatedFrozenSourceWord_integrable Ω hfinite ε t r τ hτ xs (hlen xs hx))
  have he := separatedFrozenFullChoices_relativeTrace Ω hfinite ε t r
  refine ⟨hi.congr (Filter.Eventually.of_forall fun y => (he y τ hτ gs hn).symm), ?_⟩
  simp_rw [separatedFrozenFullChoices_relativeTrace Ω hfinite ε t r _ τ hτ gs hn]
  exact separatedFullSourceGaussianTrace_eq_frozenIntegral Ω hfinite ε t r τ hτ gs hn

end HighDimensionalNeumannPolya

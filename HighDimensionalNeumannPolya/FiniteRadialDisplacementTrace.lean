module

public import HighDimensionalNeumannPolya.FiniteTraceSums

/-!
The actual coordinate-summed second insertion expansion of every finite
supported radial word. Same-edge insertions use the cyclic squared
kernel bound. Distinct edges are paired before Cauchy--Schwarz.
The sum of the absolute grouped traces is bounded by C B, with C
independent of the dimension and the domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def secondRadialDisplacementConstant (T : ℝ) (τ : ℝ≥0) :
    SecondWordDescriptor SupportedRadialEdge → ℝ
  | .diagonal before a after =>
    radialComplementaryPathConstant a.kind.squareKind T τ a.left a.right
      (supportedRadialWordPath after ++ supportedRadialWordPath before)
  | .mixed before a between b after =>
    radialPathBudget τ (supportedRadialWordPath between) *
      radialPathBudget τ (supportedRadialWordPath after ++ supportedRadialWordPath before) *
        Real.sqrt (a.kind.coordinateConstant T a.left a.right) *
          Real.sqrt (b.kind.coordinateConstant T b.left b.right)

theorem secondRadialDisplacementConstant_nonneg (T : ℝ) (τ : ℝ≥0)
    (s : SecondWordDescriptor SupportedRadialEdge) :
    0 ≤ secondRadialDisplacementConstant T τ s := by
  cases s with
  | diagonal before a after => exact radialComplementaryPathConstant_nonneg _ _ _ _ _ _
  | mixed before a between b after =>
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (radialPathBudget_nonneg _ _) (radialPathBudget_nonneg _ _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

variable {d : ℕ}

def secondRadialCoordinateOperator (Ω : Opens (Point d)) (v t : ℝ)
    (τ : ℝ≥0) (hτ : 0 < τ) (s : SecondWordDescriptor SupportedRadialEdge) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  ∑ i : Fin d, s.eval (SupportedRadialEdge.operator Ω v τ hτ)
    ((shellMomentumSymbol (supportedMomentumShellTime (d := d) 0 t) i).operator volume)

theorem secondRadialCoordinateOperator_diagonal (Ω : Opens (Point d)) (v t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (before after : List SupportedRadialEdge)
    (a : SupportedRadialEdge) :
    secondRadialCoordinateOperator Ω v t τ hτ (.diagonal before a after) =
      supportedRadialWordOperator Ω v τ hτ before *
        a.kind.squareKind.operator Ω v t a.left a.right τ hτ *
          supportedRadialWordOperator Ω v τ hτ after := by
  rw [← a.double_commutator Ω v t hτ]
  simp only [secondRadialCoordinateOperator, SecondWordDescriptor.eval,
    momentumDoubleCommutator, Finset.mul_sum, Finset.sum_mul]
  rfl

theorem secondRadialCoordinateOperator_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (s : SecondWordDescriptor SupportedRadialEdge) {v t T : ℝ}
    (hs : ∀ a ∈ s.word, a.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsTraceClass (secondRadialCoordinateOperator Ω v t τ hτ s) ∧
      ‖operatorTrace (secondRadialCoordinateOperator Ω v t τ hτ s)‖ ≤
        secondRadialDisplacementConstant T τ s * relativeHeatMass Ω hfinite := by
  classical
  cases s with
  | diagonal before a after =>
    have ha : a.Enclosed v t := hs a (by simp [SecondWordDescriptor.word])
    have hb : ∀ b ∈ before, b.Enclosed v t := by
      intro b hb
      exact hs b (by simp [SecondWordDescriptor.word, hb])
    have hf : ∀ b ∈ after, b.Enclosed v t := by
      intro b hb
      exact hs b (by simp [SecondWordDescriptor.word, hb])
    have h := radialDisplacement_cyclicPath_trace_le a.kind.squareKind Ω hfinite hpos hd
      a.left a.right (supportedRadialWordPath before) (supportedRadialWordPath after)
      ha.1 ha.2 (supportedRadialWordPath_enclosed before hb)
      (supportedRadialWordPath_enclosed after hf) ht htT hp hτ
    rw [secondRadialCoordinateOperator_diagonal,
      supportedRadialWordOperator_eq_path, supportedRadialWordOperator_eq_path]
    exact h
  | mixed before a between b after =>
    have ha : a.Enclosed v t := hs a (by simp [SecondWordDescriptor.word])
    have hb : b.Enclosed v t := hs b (by simp [SecondWordDescriptor.word])
    let Y := supportedRadialWordOperator Ω v τ hτ before
    let Z := supportedRadialWordOperator Ω v τ hτ after
    let M := supportedRadialWordOperator Ω v τ hτ between
    let S := fun i => radialCoordinateEdge a.kind Ω v t a.left a.right τ hτ i
    let Q := fun i => radialCoordinateEdge b.kind Ω v t b.left b.right τ hτ i
    let E := fun i : Fin d => Y * S i * M * Q i * Z
    have hS (i : Fin d) : IsTraceClass (S i) := by
      dsimp only [S]
      rw [← a.coordinate_commutator Ω v t hτ i]
      exact (multiplierCommutator_trace_zero _ (a.isTraceClass Ω hfinite ha hτ)).1
    have hE (i : Fin d) : IsTraceClass (E i) :=
      (((hS i).comp_left Y).comp_right M).comp_right (Q i) |>.comp_right Z
    have he : secondRadialCoordinateOperator Ω v t τ hτ
        (.mixed before a between b after) = ∑ i : Fin d, E i := by
      unfold secondRadialCoordinateOperator
      apply Finset.sum_congr rfl
      intro i _
      simp only [SecondWordDescriptor.eval, a.coordinate_commutator Ω v t hτ i,
        b.coordinate_commutator Ω v t hτ i]
      rfl
    have hcyc (i : Fin d) : operatorTrace (E i) =
        operatorTrace (S i * M * Q i * (Z * Y)) := by
      have hC : IsTraceClass (S i * M * Q i) :=
        ((hS i).comp_right M).comp_right (Q i)
      have hc := (operatorTrace_cyclic_insertion hC Y Z).2
      simpa only [E, mul_assoc] using hc
    have hsum := operatorTrace_fintype_sum E hE
    have hpairs := radialCoordinatePairs_trace_le a.kind b.kind Ω hfinite hpos hd
      a.left a.right b.left b.right (supportedRadialWordPath between)
      (supportedRadialWordPath after ++ supportedRadialWordPath before)
      ha.1 ha.2 hb.1 hb.2 ht htT hp hτ
    refine ⟨he ▸ hsum.1, ?_⟩
    rw [he, hsum.2]
    simp_rw [hcyc]
    change ‖∑ i : Fin d, operatorTrace (S i * M * Q i * (Z * Y))‖ ≤ _
    dsimp only [M, Z, Y]
    rw [supportedRadialWordOperator_eq_path, supportedRadialWordOperator_eq_path,
      supportedRadialWordOperator_eq_path, ← radialPathOperator_append]
    exact hpairs.2

theorem momentumDoubleCommutator_supportedRadialWord (Ω : Opens (Point d)) (v t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (as : List SupportedRadialEdge) :
    momentumDoubleCommutator (supportedMomentumShellTime (d := d) 0 t)
      (supportedRadialWordOperator Ω v τ hτ as) =
        ((secondWordDescriptors as).map (secondRadialCoordinateOperator Ω v t τ hτ)).sum := by
  unfold secondRadialCoordinateOperator
  rw [list_sum_coordinate_sum]
  unfold momentumDoubleCommutator
  apply Finset.sum_congr rfl
  intro i _
  rw [secondWordDescriptors_sum]
  rfl

def finiteRadialDisplacementConstant (T : ℝ) (τ : ℝ≥0)
    (as : List SupportedRadialEdge) : ℝ :=
  ((secondWordDescriptors as).map (secondRadialDisplacementConstant T τ)).sum

theorem finiteRadialDisplacement_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (as : List SupportedRadialEdge) {v t T : ℝ}
    (hs : ∀ a ∈ as, a.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let C := finiteRadialDisplacementConstant T τ as
    let D := momentumDoubleCommutator (supportedMomentumShellTime (d := d) 0 t)
      (supportedRadialWordOperator Ω v τ hτ as)
    IsTraceClass D ∧
      ((secondWordDescriptors as).map (fun s =>
        ‖operatorTrace (secondRadialCoordinateOperator Ω v t τ hτ s)‖)).sum ≤
          C * relativeHeatMass Ω hfinite ∧
      ‖operatorTrace D‖ ≤ C * relativeHeatMass Ω hfinite := by
  have h := list_trace_bound (secondWordDescriptors as)
    (secondRadialCoordinateOperator Ω v t τ hτ) (secondRadialDisplacementConstant T τ)
    (relativeHeatMass Ω hfinite) (fun s hmem =>
      secondRadialCoordinateOperator_trace_le Ω hfinite hpos hd s
        (by rw [secondWordDescriptors_spec as s hmem]; exact hs) ht htT hp hτ)
  rw [momentumDoubleCommutator_supportedRadialWord]
  exact h

theorem uniform_finiteRadialDisplacement {T : ℝ} :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Ω : Opens (Point d),
      ∀ hfinite : volume (Ω : Set (Point d)) < ∞, 0 < volume (Ω : Set (Point d)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : ℝ,
          ∀ as : List SupportedRadialEdge, (∀ a ∈ as, a.Enclosed v t) →
            ∀ τ : ℝ≥0, ∀ hτ : 0 < τ,
              ((secondWordDescriptors as).map (fun s =>
                ‖operatorTrace (secondRadialCoordinateOperator Ω v t τ hτ s)‖)).sum ≤
                  finiteRadialDisplacementConstant T τ as * relativeHeatMass Ω hfinite := by
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * T)
  refine ⟨max D 4, ?_⟩
  intro d hd Ω hfinite hpos t ht htT v as hs τ hτ
  have hd4 : 4 ≤ d := (le_max_right D 4).trans hd
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast (le_max_left D 4).trans hd
  have hp : 2 * |t| ≤ (d : ℝ) / 2 := by
    rw [abs_of_nonneg ht]
    linarith only [hD, hDd, htT]
  exact (finiteRadialDisplacement_trace_le Ω hfinite hpos hd4 as hs ht htT hp hτ).2.1

theorem secondRadialCoordinateOperator_surround (Ω : Opens (Point d)) (v t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (before after : List SupportedRadialEdge)
    (s : SecondWordDescriptor SupportedRadialEdge) :
    secondRadialCoordinateOperator Ω v t τ hτ (s.surround before after) =
      supportedRadialWordOperator Ω v τ hτ before *
        secondRadialCoordinateOperator Ω v t τ hτ s *
          supportedRadialWordOperator Ω v τ hτ after := by
  simp only [secondRadialCoordinateOperator, SecondWordDescriptor.eval_surround,
    Finset.mul_sum, Finset.sum_mul]
  rfl

def surroundedSecondRadialDescriptors (before as after : List SupportedRadialEdge) :
    List (SecondWordDescriptor SupportedRadialEdge) :=
  (secondWordDescriptors as).map (SecondWordDescriptor.surround before after)

theorem momentumDoubleCommutator_supportedRadialSubword (Ω : Opens (Point d)) (v t : ℝ)
    {τ : ℝ≥0} (hτ : 0 < τ) (before as after : List SupportedRadialEdge) :
    supportedRadialWordOperator Ω v τ hτ before *
      momentumDoubleCommutator (supportedMomentumShellTime (d := d) 0 t)
        (supportedRadialWordOperator Ω v τ hτ as) *
          supportedRadialWordOperator Ω v τ hτ after =
      ((surroundedSecondRadialDescriptors before as after).map
        (secondRadialCoordinateOperator Ω v t τ hτ)).sum := by
  rw [momentumDoubleCommutator_supportedRadialWord]
  calc
    _ = ((secondWordDescriptors as).map (fun s =>
        supportedRadialWordOperator Ω v τ hτ before *
          secondRadialCoordinateOperator Ω v t τ hτ s *
            supportedRadialWordOperator Ω v τ hτ after)).sum := by
      simpa only [List.map_map, Function.comp_def] using
        (finiteWord_sum_sandwich (supportedRadialWordOperator Ω v τ hτ before)
          (supportedRadialWordOperator Ω v τ hτ after)
          ((secondWordDescriptors as).map (secondRadialCoordinateOperator Ω v t τ hτ))).symm
    _ = _ := by
      simp only [surroundedSecondRadialDescriptors, List.map_map, Function.comp_def,
        secondRadialCoordinateOperator_surround]

def finiteRadialSubwordDisplacementConstant (T : ℝ) (τ : ℝ≥0)
    (before as after : List SupportedRadialEdge) : ℝ :=
  ((surroundedSecondRadialDescriptors before as after).map
    (secondRadialDisplacementConstant T τ)).sum

theorem finiteRadialSubwordDisplacement_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (before as after : List SupportedRadialEdge) {v t T : ℝ}
    (hs : ∀ a ∈ before ++ as ++ after, a.Enclosed v t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let C := finiteRadialSubwordDisplacementConstant T τ before as after
    let D := supportedRadialWordOperator Ω v τ hτ before *
      momentumDoubleCommutator (supportedMomentumShellTime (d := d) 0 t)
        (supportedRadialWordOperator Ω v τ hτ as) *
          supportedRadialWordOperator Ω v τ hτ after
    IsTraceClass D ∧
      ((surroundedSecondRadialDescriptors before as after).map (fun s =>
        ‖operatorTrace (secondRadialCoordinateOperator Ω v t τ hτ s)‖)).sum ≤
          C * relativeHeatMass Ω hfinite ∧
      ‖operatorTrace D‖ ≤ C * relativeHeatMass Ω hfinite := by
  have h := list_trace_bound (surroundedSecondRadialDescriptors before as after)
    (secondRadialCoordinateOperator Ω v t τ hτ) (secondRadialDisplacementConstant T τ)
    (relativeHeatMass Ω hfinite) (by
      intro s hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      apply secondRadialCoordinateOperator_trace_le Ω hfinite hpos hd _ _ ht htT hp hτ
      rw [SecondWordDescriptor.word_surround, secondWordDescriptors_spec as q hq]
      exact hs)
  rw [momentumDoubleCommutator_supportedRadialSubword]
  exact h

end HighDimensionalNeumannPolya

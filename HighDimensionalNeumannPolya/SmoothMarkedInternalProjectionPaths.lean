module

public import HighDimensionalNeumannPolya.SmoothMarkedDampedProjectionPaths
public import HighDimensionalNeumannPolya.ProjectionPathBudgetAppend

/-!
A single explicitly small multiplier at any position of an original
projection path. Its complete commutator budget retains the small
factor, and the free collapse uses the original product profile.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem radialProjectionPathProfiles_append (us vs : List RadialProjectionPathFactor) :
    radialProjectionPathProfiles (us ++ vs) =
      radialProjectionPathProfiles us ++ radialProjectionPathProfiles vs := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u <;> simp only [List.cons_append, radialProjectionPathProfiles, ih]

def smoothMarkedInternalCommutatorConstant (T : ℝ) (b K : ℝ≥0)
    (us : List RadialProjectionPathFactor) (u : CompactRadialProfile)
    (vs : List RadialProjectionPathFactor) : ℝ :=
  radialProductBudget (radialProjectionPathProfiles us) *
    (u.markedValueControl b * radialCommutatorBudget T (radialProjectionPathProfiles vs) +
      u.markedCommutatorControl b K T * radialProductBudget (radialProjectionPathProfiles vs)) +
    radialCommutatorBudget T (radialProjectionPathProfiles us) *
      u.markedValueControl b * radialProductBudget (radialProjectionPathProfiles vs)

def smoothMarkedInternalProjectionPathConstant (T : ℝ) (b K : ℝ≥0)
    (us : List RadialProjectionPathFactor) (u : CompactRadialProfile)
    (vs : List RadialProjectionPathFactor) (z w : CompactRadialProfile) : ℝ :=
  Real.sqrt (radialDampedSquareConstant T z w) *
    smoothMarkedInternalCommutatorConstant T b K us u vs +
      smoothMarkedDampedSingleConstant T b K
        (CompactRadialProfile.withEndpoint
          (radialProjectionPathProfiles us ++ u :: radialProjectionPathProfiles vs) z) w

theorem smoothMarkedInternalCommutatorConstant_nonneg (T : ℝ) (b K : ℝ≥0)
    (us : List RadialProjectionPathFactor) (u : CompactRadialProfile)
    (vs : List RadialProjectionPathFactor) :
    0 ≤ smoothMarkedInternalCommutatorConstant T b K us u vs := by
  have hl := radialProjectionPath_budgets (d := 0) T 0 us
  have hr := radialProjectionPath_budgets (d := 0) T 0 vs
  unfold smoothMarkedInternalCommutatorConstant
  rw [← hl.1, ← hl.2, ← hr.1, ← hr.2]
  exact add_nonneg
    (mul_nonneg (projectionPathProductBudget_nonneg _)
      (add_nonneg (mul_nonneg (u.markedValueControl b).coe_nonneg
        (projectionPathCommutatorBudget_nonneg _))
          (mul_nonneg (u.markedCommutatorControl b K T).coe_nonneg
            (projectionPathProductBudget_nonneg _))))
    (mul_nonneg (mul_nonneg (projectionPathCommutatorBudget_nonneg _)
      (u.markedValueControl b).coe_nonneg) (projectionPathProductBudget_nonneg _))

theorem smoothMarkedInternalProjectionPathConstant_nonneg (T : ℝ) (b K : ℝ≥0)
    (us : List RadialProjectionPathFactor) (u : CompactRadialProfile)
    (vs : List RadialProjectionPathFactor) (z w : CompactRadialProfile) :
    0 ≤ smoothMarkedInternalProjectionPathConstant T b K us u vs z w :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (smoothMarkedInternalCommutatorConstant_nonneg _ _ _ _ _ _))
      (smoothMarkedDampedSingleConstant_nonneg _ _ _ _ _)

variable {d : ℕ}

theorem CompactRadialProfile.markedBy_operator_eq_mul (u : CompactRadialProfile)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (m : BoundedSymbol (Point d)) (hm : ∀ ξ, m.symbol ξ = (g (shellX d 0 ξ) : ℂ))
    (v : ℝ) :
    ((u.markedBy g hg v).symbol v).operator volume =
      m.operator volume * (u.symbol v).operator volume := by
  rw [← boundedSymbolMul_operator]
  apply BoundedSymbol.operator_eq_of_symbol_eq
  intro ξ
  change ((u.markedBy g hg v).symbol v).symbol ξ = m.symbol ξ * (u.symbol v).symbol ξ
  rw [u.markedBy_symbol, hm ξ]

theorem smoothMarkedInternal_projectionPath_trace_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (hpos : 0 < volume (Ω : Set (Point d)))
    (hd : 4 ≤ d) (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (η b K : ℝ≥0) (hb : ∀ s, |g s| ≤ (η : ℝ) * b)
    (hK : LipschitzWith (η * K) g) (m : BoundedSymbol (Point d))
    (hm : ∀ ξ, m.symbol ξ = (g (shellX d 0 ξ) : ℂ))
    (us : List RadialProjectionPathFactor) (u : CompactRadialProfile)
    (vs : List RadialProjectionPathFactor) (z w : CompactRadialProfile)
    {v t T : ℝ} (hz : v + z.radius ≤ t) (hw : v + w.radius ≤ t)
    (hu : v + u.radius ≤ t)
    (hus : ∀ x ∈ radialProjectionPathProfiles us, v + x.radius ≤ t)
    (hvs : ∀ x ∈ radialProjectionPathProfiles vs, v + x.radius ≤ t)
    (ht : 0 ≤ t) (htT : t ≤ T) (hp : 2 * |t| ≤ (d : ℝ) / 2)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let Y := radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial)
    let Z := radialPathOperator Ω v τ hτ (vs.map RadialProjectionPathFactor.toRadial)
    let M := ((u.markedBy g hg v).symbol v).operator volume
    let S := radialDampedOperator Ω v z w τ hτ
    IsTraceClass (S * (Y * M * Z)) ∧
      ‖operatorTrace (S * (Y * M * Z))‖ ≤
        η * smoothMarkedInternalProjectionPathConstant T b K us u vs z w *
          relativeHeatMass Ω hfinite := by
  let ls := us.map (fun x => x.toProjection (d := d) T v)
  let rs := vs.map (fun x => x.toProjection (d := d) T v)
  let l := u.explicitlyMarkedLetter (d := d) g hg η b K hb T v
  let path := ls ++ .letter l :: rs
  let ps := radialProjectionPathProfiles us ++ u :: radialProjectionPathProfiles vs
  let z' := CompactRadialProfile.withEndpoint ps z
  have hls := radialProjectionPath_controlled Ω hfinite hpos hd us hus ht htT hp
  have hrs := radialProjectionPath_controlled Ω hfinite hpos hd vs hvs ht htT hp
  have hl := u.explicitlyMarkedLetter_controlled Ω hfinite hpos hd g hg η b K hb hK hu ht htT hp
  have hc : ∀ x ∈ path, ProjectionPathControlled (positionProjection Ω)
      (relativeHeatMass Ω hfinite) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hls x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hl
      · exact hrs x hx
  have heM : l.operator = ((u.markedBy g hg v).symbol v).operator volume :=
    u.explicitlyMarkedSymbol_operator g hg η b hb v
  have heWord : projectionPathWord (positionProjection Ω) path =
      radialPathOperator Ω v τ hτ (us.map RadialProjectionPathFactor.toRadial) *
        ((u.markedBy g hg v).symbol v).operator volume *
          radialPathOperator Ω v τ hτ (vs.map RadialProjectionPathFactor.toRadial) := by
    rw [projectionPathWord_append]
    change _ * (l.operator * _) = _
    rw [heM, radialProjectionPath_word Ω T v hτ us, radialProjectionPath_word Ω T v hτ vs]
    exact (mul_assoc _ _ _).symm
  have hbudget : projectionPathCommutatorBudget path =
      η * smoothMarkedInternalCommutatorConstant T b K us u vs := by
    rw [projectionPathCommutatorBudget_distinguished ls rs l η
      (u.markedValueControl b) (u.markedCommutatorControl b K T) rfl rfl]
    rw [(radialProjectionPath_budgets (d := d) T v us).1,
      (radialProjectionPath_budgets (d := d) T v us).2,
      (radialProjectionPath_budgets (d := d) T v vs).1,
      (radialProjectionPath_budgets (d := d) T v vs).2]
    rfl
  have hcomm : projectionPathFreeProduct ls * m.operator volume =
      m.operator volume * projectionPathFreeProduct ls := by
    rw [radialProjectionPath_freeProduct, radialProjectionWord_freeProduct]
    exact boundedSymbol_operator_mul_comm volume _ m
  have heFree : projectionPathFreeProduct path =
      m.operator volume *
        projectionFreeProduct (ps.map (fun x => x.letter (d := d) T v)) := by
    rw [projectionPathFreeProduct_append]
    change _ * (l.operator * _) = _
    rw [heM, u.markedBy_operator_eq_mul g hg m hm v]
    rw [mul_assoc (m.operator volume) ((u.symbol v).operator volume)]
    rw [← mul_assoc (projectionPathFreeProduct ls) (m.operator volume), hcomm]
    rw [mul_assoc (m.operator volume)]
    congr 1
    have he := radialProjectionPath_freeProduct (d := d) T v (us ++ .multiplier u :: vs)
    rw [List.map_append, projectionPathFreeProduct_append] at he
    simpa only [List.map_cons, RadialProjectionPathFactor.toProjection,
      projectionPathFreeProduct, radialProjectionPathProfiles_append,
      radialProjectionPathProfiles, CompactRadialProfile.letter, symbolProjectionLetter,
      ls, rs, ps] using he
  have hmerge : projectionPathFreeProduct path * radialDampedOperator Ω v z w τ hτ =
      radialDampedOperator Ω v (z'.markedBy g hg v) w τ hτ := by
    rw [heFree, mul_assoc, radialDampedOperator_left_product Ω v T ps z w hτ]
    unfold radialDampedOperator
    rw [z'.markedBy_operator_eq_mul g hg m hm v]
    simp only [mul_assoc, z']
  have hz' := CompactRadialProfile.withEndpoint_supported (d := d) ps z hz
  have hw' := w.physical_supported (d := d) hw
  have hzero := (radialDampedOperator_trace_zero_of_support Ω hfinite (z'.markedBy g hg v) w
    (z'.markedBy_physical_supported g hg hz') hw' hτ).2
  have hsingle := smoothMarkedRadialDamped_projection_trace_le Ω hfinite hpos hd
    g hg η b K hb hK z' w hz' hw' ht htT hp hτ
  have hS := radialDampedOperator_hilbertSchmidtNorm_le Ω hfinite hpos hd z w hz hw ht htT hp hτ
  have hclass := (radialDampedOperator_trace_zero Ω hfinite z w hz hw hτ).1
  have h := onePositionFactor_projectionPath_mergedTrace_le (positionProjection Ω)
    (positionProjection_idempotent Ω) (norm_positionProjection_le Ω)
      (relativeHeatMass_nonneg Ω hfinite hpos hd) (Real.sqrt_nonneg _)
        (mul_nonneg η.coe_nonneg (smoothMarkedDampedSingleConstant_nonneg T b K z' w))
          path hc hclass hS.1 hS.2 hmerge hzero hsingle.2
  rw [heWord, hbudget] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  unfold smoothMarkedInternalProjectionPathConstant
  change _ = (η : ℝ) * (Real.sqrt (radialDampedSquareConstant T z w) *
    smoothMarkedInternalCommutatorConstant T b K us u vs +
      smoothMarkedDampedSingleConstant T b K z' w) * relativeHeatMass Ω hfinite
  ring

end HighDimensionalNeumannPolya

module

public import HighDimensionalNeumannPolya.NuclearOperations

/-!
The nuclear trace ideal on Hilbert spaces. The extended norm is the
infimum of costs of actual absolutely convergent rank-one expansions.
No singular-value or trace-norm identity is imposed as a hypothesis.
Identification with the Schatten norm is a separate proof obligation.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

def IsTraceClass (A : H →L[ℂ] K) : Prop :=
  ∃ s : NuclearSeries ℕ H K, s.operator = A

abbrev TraceRepresentation (A : H →L[ℂ] K) :=
  {s : NuclearSeries ℕ H K // s.operator = A}

def nuclearNorm (A : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨅ s : TraceRepresentation A, ENNReal.ofReal s.val.cost

omit [CompleteSpace H] [CompleteSpace K] in
theorem IsTraceClass.nonempty_representation {A : H →L[ℂ] K} (hA : IsTraceClass A) :
    Nonempty (TraceRepresentation A) := ⟨⟨hA.choose, hA.choose_spec⟩⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem isTraceClass_zero : IsTraceClass (0 : H →L[ℂ] K) :=
  ⟨NuclearSeries.zero, NuclearSeries.zero_operator⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem nuclearNorm_le_cost {A : H →L[ℂ] K} (s : NuclearSeries ℕ H K)
    (hs : s.operator = A) : nuclearNorm A ≤ ENNReal.ofReal s.cost :=
  iInf_le_of_le ⟨s, hs⟩ le_rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem IsTraceClass.nuclearNorm_lt_top {A : H →L[ℂ] K} (hA : IsTraceClass A) :
    nuclearNorm A < ∞ :=
  (nuclearNorm_le_cost hA.choose hA.choose_spec).trans_lt ENNReal.ofReal_lt_top

omit [CompleteSpace H] [CompleteSpace K] in
theorem ofReal_norm_le_nuclearNorm (A : H →L[ℂ] K) :
    ENNReal.ofReal ‖A‖ ≤ nuclearNorm A := by
  apply le_iInf
  intro s
  calc
    _ = ENNReal.ofReal ‖s.val.operator‖ := congrArg (fun B => ENNReal.ofReal ‖B‖) s.property.symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal s.val.norm_operator_le_cost

omit [CompleteSpace H] [CompleteSpace K] in
theorem nuclearNorm_zero : nuclearNorm (0 : H →L[ℂ] K) = 0 := by
  apply le_antisymm _ bot_le
  simpa using nuclearNorm_le_cost (NuclearSeries.zero : NuclearSeries ℕ H K)
    NuclearSeries.zero_operator

omit [CompleteSpace H] [CompleteSpace K] in
theorem nuclearNorm_eq_zero_iff (A : H →L[ℂ] K) : nuclearNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hh := ofReal_norm_le_nuclearNorm A
    rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  · rintro rfl
    exact nuclearNorm_zero

omit [CompleteSpace H] in
theorem IsTraceClass.add {A B : H →L[ℂ] K} (hA : IsTraceClass A) (hB : IsTraceClass B) :
    IsTraceClass (A + B) := by
  refine ⟨hA.choose.add hB.choose, ?_⟩
  rw [NuclearSeries.add_operator, hA.choose_spec, hB.choose_spec]

omit [CompleteSpace H] in
theorem nuclearNorm_add_le (A B : H →L[ℂ] K) :
    nuclearNorm (A + B) ≤ nuclearNorm A + nuclearNorm B := by
  change nuclearNorm (A + B) ≤
    (⨅ s : TraceRepresentation A, ENNReal.ofReal s.val.cost) +
      (⨅ r : TraceRepresentation B, ENNReal.ofReal r.val.cost)
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro s
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro r
  have he : (s.val.add r.val).operator = A + B := by
    rw [NuclearSeries.add_operator, s.property, r.property]
  have hh := nuclearNorm_le_cost (s.val.add r.val) he
  rw [NuclearSeries.add_cost, ENNReal.ofReal_add s.val.cost_nonneg r.val.cost_nonneg] at hh
  exact hh

omit [CompleteSpace H] [CompleteSpace K] in
theorem IsTraceClass.smul {A : H →L[ℂ] K} (hA : IsTraceClass A) (z : ℂ) :
    IsTraceClass (z • A) := by
  refine ⟨hA.choose.smul z, ?_⟩
  rw [NuclearSeries.smul_operator, hA.choose_spec]

omit [CompleteSpace H] [CompleteSpace K] in
theorem nuclearNorm_smul_le {A : H →L[ℂ] K} (hA : IsTraceClass A) (z : ℂ) :
    nuclearNorm (z • A) ≤ ENNReal.ofReal ‖z‖ * nuclearNorm A := by
  let := hA.nonempty_representation
  conv_rhs =>
    unfold nuclearNorm
    rw [ENNReal.mul_iInf (by intro h; exact False.elim (ENNReal.ofReal_ne_top h))]
  apply le_iInf
  intro s
  have he : (s.val.smul z).operator = z • A := by
    rw [NuclearSeries.smul_operator, s.property]
  simpa only [NuclearSeries.smul_cost, ENNReal.ofReal_mul (norm_nonneg _)] using
    nuclearNorm_le_cost (s.val.smul z) he

omit [CompleteSpace H] [CompleteSpace K] in
theorem IsTraceClass.neg {A : H →L[ℂ] K} (hA : IsTraceClass A) : IsTraceClass (-A) := by
  simpa using hA.smul (-1)

omit [CompleteSpace H] in
theorem IsTraceClass.sub {A B : H →L[ℂ] K} (hA : IsTraceClass A) (hB : IsTraceClass B) :
    IsTraceClass (A - B) := by simpa only [sub_eq_add_neg] using hA.add hB.neg

omit [CompleteSpace H] in
theorem IsTraceClass.comp_left {A : H →L[ℂ] K} (hA : IsTraceClass A) (B : K →L[ℂ] L) :
    IsTraceClass (B.comp A) := by
  refine ⟨hA.choose.mapTarget B, ?_⟩
  rw [NuclearSeries.mapTarget_operator, hA.choose_spec]

theorem IsTraceClass.comp_right {A : H →L[ℂ] K} (hA : IsTraceClass A) (B : L →L[ℂ] H) :
    IsTraceClass (A.comp B) := by
  refine ⟨hA.choose.mapSource B, ?_⟩
  rw [NuclearSeries.mapSource_operator, hA.choose_spec]

omit [CompleteSpace H] in
theorem nuclearNorm_comp_left_le {A : H →L[ℂ] K} (hA : IsTraceClass A)
    (B : K →L[ℂ] L) : nuclearNorm (B.comp A) ≤ ENNReal.ofReal ‖B‖ * nuclearNorm A := by
  let := hA.nonempty_representation
  conv_rhs =>
    unfold nuclearNorm
    rw [ENNReal.mul_iInf (by intro h; exact False.elim (ENNReal.ofReal_ne_top h))]
  apply le_iInf
  intro s
  have he : (s.val.mapTarget B).operator = B.comp A := by
    rw [NuclearSeries.mapTarget_operator, s.property]
  calc
    _ ≤ ENNReal.ofReal (s.val.mapTarget B).cost := nuclearNorm_le_cost _ he
    _ ≤ ENNReal.ofReal (‖B‖ * s.val.cost) :=
      ENNReal.ofReal_le_ofReal (s.val.mapTarget_cost_le B)
    _ = _ := ENNReal.ofReal_mul (norm_nonneg _)

theorem nuclearNorm_comp_right_le {A : H →L[ℂ] K} (hA : IsTraceClass A)
    (B : L →L[ℂ] H) : nuclearNorm (A.comp B) ≤ ENNReal.ofReal ‖B‖ * nuclearNorm A := by
  let := hA.nonempty_representation
  conv_rhs =>
    unfold nuclearNorm
    rw [ENNReal.mul_iInf (by intro h; exact False.elim (ENNReal.ofReal_ne_top h))]
  apply le_iInf
  intro s
  have he : (s.val.mapSource B).operator = A.comp B := by
    rw [NuclearSeries.mapSource_operator, s.property]
  calc
    _ ≤ ENNReal.ofReal (s.val.mapSource B).cost := nuclearNorm_le_cost _ he
    _ ≤ ENNReal.ofReal (‖B‖ * s.val.cost) :=
      ENNReal.ofReal_le_ofReal (s.val.mapSource_cost_le B)
    _ = _ := ENNReal.ofReal_mul (norm_nonneg _)

theorem IsTraceClass.adjoint {A : H →L[ℂ] K} (hA : IsTraceClass A) :
    IsTraceClass A.adjoint := by
  refine ⟨hA.choose.adjoint, ?_⟩
  rw [NuclearSeries.adjoint_operator, hA.choose_spec]

theorem nuclearNorm_adjoint_le (A : H →L[ℂ] K) : nuclearNorm A.adjoint ≤ nuclearNorm A := by
  apply le_iInf
  intro s
  have he : s.val.adjoint.operator = A.adjoint := by
    rw [NuclearSeries.adjoint_operator, s.property]
  simpa only [NuclearSeries.adjoint_cost] using nuclearNorm_le_cost _ he

theorem nuclearNorm_adjoint (A : H →L[ℂ] K) : nuclearNorm A.adjoint = nuclearNorm A := by
  exact le_antisymm (nuclearNorm_adjoint_le A) (by simpa using nuclearNorm_adjoint_le A.adjoint)

def operatorTrace (A : H →L[ℂ] H) : ℂ := by
  classical
  exact if hA : IsTraceClass A then hA.choose.trace else 0

theorem operatorTrace_eq_series {A : H →L[ℂ] H} (s : NuclearSeries ℕ H H)
    (hs : s.operator = A) : operatorTrace A = s.trace := by
  have hA : IsTraceClass A := ⟨s, hs⟩
  rw [operatorTrace, dite_eq_left hA]
  exact NuclearSeries.trace_representation_independent _ _ (hA.choose_spec.trans hs.symm)

theorem operatorTrace_eq_diagonal_tsum {ι : Type*} {A : H →L[ℂ] H}
    (hA : IsTraceClass A) (b : HilbertBasis ι ℂ H) :
    operatorTrace A = ∑' i, ⟪b i, A (b i)⟫_ℂ := by
  rw [operatorTrace_eq_series hA.choose hA.choose_spec,
    hA.choose.trace_eq_diagonal_tsum b, hA.choose_spec]

theorem IsTraceClass.summable_norm_diagonal {ι : Type*} {A : H →L[ℂ] H}
    (hA : IsTraceClass A) (b : HilbertBasis ι ℂ H) :
    Summable (fun i => ‖⟪b i, A (b i)⟫_ℂ‖) :=
  hA.choose_spec ▸ hA.choose.summable_norm_diagonal b

theorem ofReal_norm_operatorTrace_le_nuclearNorm (A : H →L[ℂ] H) :
    ENNReal.ofReal ‖operatorTrace A‖ ≤ nuclearNorm A := by
  apply le_iInf
  intro s
  rw [operatorTrace_eq_series s.val s.property]
  exact ENNReal.ofReal_le_ofReal s.val.norm_trace_le_cost

theorem operatorTrace_add {A B : H →L[ℂ] H} (hA : IsTraceClass A)
    (hB : IsTraceClass B) : operatorTrace (A + B) = operatorTrace A + operatorTrace B := by
  have he : (hA.choose.add hB.choose).operator = A + B := by
    rw [NuclearSeries.add_operator, hA.choose_spec, hB.choose_spec]
  rw [operatorTrace_eq_series _ he, NuclearSeries.add_trace,
    operatorTrace_eq_series _ hA.choose_spec, operatorTrace_eq_series _ hB.choose_spec]

theorem operatorTrace_smul {A : H →L[ℂ] H} (hA : IsTraceClass A) (z : ℂ) :
    operatorTrace (z • A) = z * operatorTrace A := by
  have he : (hA.choose.smul z).operator = z • A := by
    rw [NuclearSeries.smul_operator, hA.choose_spec]
  rw [operatorTrace_eq_series _ he, NuclearSeries.smul_trace,
    operatorTrace_eq_series _ hA.choose_spec]

theorem operatorTrace_adjoint {A : H →L[ℂ] H} (hA : IsTraceClass A) :
    operatorTrace A.adjoint = star (operatorTrace A) := by
  have he : hA.choose.adjoint.operator = A.adjoint := by
    rw [NuclearSeries.adjoint_operator, hA.choose_spec]
  rw [operatorTrace_eq_series _ he, NuclearSeries.adjoint_trace,
    operatorTrace_eq_series _ hA.choose_spec]

theorem operatorTrace_cyclic {A : H →L[ℂ] K} (hA : IsTraceClass A) (B : K →L[ℂ] H) :
    operatorTrace (B.comp A) = operatorTrace (A.comp B) := by
  have hl : (hA.choose.mapTarget B).operator = B.comp A := by
    rw [NuclearSeries.mapTarget_operator, hA.choose_spec]
  have hr : (hA.choose.mapSource B).operator = A.comp B := by
    rw [NuclearSeries.mapSource_operator, hA.choose_spec]
  rw [operatorTrace_eq_series _ hl, operatorTrace_eq_series _ hr]
  exact NuclearSeries.mapTarget_trace_eq_mapSource_trace _ B

end HighDimensionalNeumannPolya

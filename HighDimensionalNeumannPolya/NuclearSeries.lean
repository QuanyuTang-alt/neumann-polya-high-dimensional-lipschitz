module

public import HighDimensionalNeumannPolya.HilbertSchmidtProductTrace

/-!
Absolutely convergent rank-one expansions on actual Hilbert spaces.
The expansion is data, rather than an assumed trace identity. Its
operator converges in operator norm and its trace is proved to equal
the absolutely convergent diagonal series in every Hilbert basis.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K L ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

structure NuclearSeries (ι : Type*) (H K : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  target : ι → K
  source : ι → H
  summable_cost : Summable (fun i => ‖target i‖ * ‖source i‖)

namespace NuclearSeries

def cost (s : NuclearSeries ι H K) : ℝ := ∑' i, ‖s.target i‖ * ‖s.source i‖

theorem cost_nonneg (s : NuclearSeries ι H K) : 0 ≤ s.cost :=
  tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace K]

theorem summable_operators (s : NuclearSeries ι H K) :
    Summable (fun i => InnerProductSpace.rankOne ℂ (s.target i) (s.source i)) :=
  s.summable_cost.of_norm_bounded (fun _ => (InnerProductSpace.norm_rankOne _ _).le)

def operator (s : NuclearSeries ι H K) : H →L[ℂ] K :=
  ∑' i, InnerProductSpace.rankOne ℂ (s.target i) (s.source i)

omit [CompleteSpace K] in
theorem norm_operator_le_cost (s : NuclearSeries ι H K) : ‖s.operator‖ ≤ s.cost := by
  exact (norm_tsum_le_tsum_norm (by simpa using s.summable_cost)).trans_eq
    (tsum_congr fun _ => InnerProductSpace.norm_rankOne _ _)

theorem operator_apply (s : NuclearSeries ι H K) (x : H) :
    s.operator x = ∑' i, ⟪s.source i, x⟫_ℂ • s.target i := by
  simpa only [operator, ContinuousLinearMap.apply_apply, InnerProductSpace.rankOne_apply] using
    (ContinuousLinearMap.apply ℂ K x).map_tsum s.summable_operators

def mapTarget [CompleteSpace L] (s : NuclearSeries ι H K) (B : K →L[ℂ] L) :
    NuclearSeries ι H L where
  target i := B (s.target i)
  source := s.source
  summable_cost := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i => by
      calc
        ‖B (s.target i)‖ * ‖s.source i‖ ≤
            (‖B‖ * ‖s.target i‖) * ‖s.source i‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
        _ = ‖B‖ * (‖s.target i‖ * ‖s.source i‖) := mul_assoc _ _ _)
    (s.summable_cost.mul_left ‖B‖)

theorem mapTarget_operator [CompleteSpace L] (s : NuclearSeries ι H K)
    (B : K →L[ℂ] L) : (s.mapTarget B).operator = B.comp s.operator := by
  have h := (ContinuousLinearMap.compL ℂ H K L B).map_tsum s.summable_operators
  simpa only [ContinuousLinearMap.compL_apply, InnerProductSpace.comp_rankOne,
    operator, mapTarget] using h.symm

omit [CompleteSpace K] in
theorem mapTarget_cost_le [CompleteSpace L] (s : NuclearSeries ι H K)
    (B : K →L[ℂ] L) : (s.mapTarget B).cost ≤ ‖B‖ * s.cost := by
  rw [cost, cost, ← tsum_mul_left]
  apply (s.mapTarget B).summable_cost.tsum_le_tsum _
    (s.summable_cost.mul_left ‖B‖)
  intro i
  change ‖B (s.target i)‖ * ‖s.source i‖ ≤ _
  calc
    _ ≤ (‖B‖ * ‖s.target i‖) * ‖s.source i‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := mul_assoc _ _ _

end NuclearSeries

section Diagonal

variable [CompleteSpace H]

omit [CompleteSpace H] in
theorem hilbertBasis_sum_norm_inner_mul_inner_le {κ : Type*}
    (b : HilbertBasis κ ℂ H) (x y : H) (u : Finset κ) :
    (∑ i ∈ u, ‖⟪y, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖) ≤ ‖y‖ * ‖x‖ := by
  simp_rw [norm_mul, norm_inner_symm y]
  calc
    _ ≤ Real.sqrt (∑ i ∈ u, ‖⟪b i, y⟫_ℂ‖ ^ 2) *
        Real.sqrt (∑ i ∈ u, ‖⟪b i, x⟫_ℂ‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt u _ _
    _ ≤ Real.sqrt (‖y‖ ^ 2) * Real.sqrt (‖x‖ ^ 2) := by
      gcongr
      · exact b.orthonormal.sum_inner_products_le y
      · exact b.orthonormal.sum_inner_products_le x
    _ = _ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [CompleteSpace H] in
theorem hilbertBasis_summable_norm_inner_mul_inner {κ : Type*}
    (b : HilbertBasis κ ℂ H) (x y : H) :
    Summable (fun i => ‖⟪y, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _)
    (hilbertBasis_sum_norm_inner_mul_inner_le b x y)

omit [CompleteSpace H] in
theorem hilbertBasis_tsum_norm_inner_mul_inner_le {κ : Type*}
    (b : HilbertBasis κ ℂ H) (x y : H) :
    (∑' i, ‖⟪y, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖) ≤ ‖y‖ * ‖x‖ :=
  Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
    (hilbertBasis_sum_norm_inner_mul_inner_le b x y)

namespace NuclearSeries

def trace (s : NuclearSeries ι H H) : ℂ := ∑' i, ⟪s.source i, s.target i⟫_ℂ

omit [CompleteSpace H] in
theorem summable_norm_trace (s : NuclearSeries ι H H) :
    Summable (fun i => ‖⟪s.source i, s.target i⟫_ℂ‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)) s.summable_cost

omit [CompleteSpace H] in
theorem summable_trace (s : NuclearSeries ι H H) :
    Summable (fun i => ⟪s.source i, s.target i⟫_ℂ) := s.summable_norm_trace.of_norm

omit [CompleteSpace H] in
theorem norm_trace_le_cost (s : NuclearSeries ι H H) : ‖s.trace‖ ≤ s.cost := by
  calc
    _ ≤ ∑' i, ‖⟪s.source i, s.target i⟫_ℂ‖ := norm_tsum_le_tsum_norm s.summable_norm_trace
    _ ≤ _ := s.summable_norm_trace.tsum_le_tsum
      (fun _ => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)) s.summable_cost

omit [CompleteSpace H] in
theorem summable_norm_diagonal_pairs {κ : Type*} (s : NuclearSeries ι H H)
    (b : HilbertBasis κ ℂ H) :
    Summable (fun p : ι × κ =>
      ‖⟪s.source p.1, b p.2⟫_ℂ * ⟪b p.2, s.target p.1⟫_ℂ‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro i
    change Summable (fun j => ‖⟪s.source i, b j⟫_ℂ * ⟪b j, s.target i⟫_ℂ‖)
    exact hilbertBasis_summable_norm_inner_mul_inner b (s.target i) (s.source i)
  · change Summable (fun i => ∑' j, ‖⟪s.source i, b j⟫_ℂ * ⟪b j, s.target i⟫_ℂ‖)
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
      (fun i => (hilbertBasis_tsum_norm_inner_mul_inner_le b (s.target i) (s.source i)).trans_eq
        (mul_comm _ _)) s.summable_cost

theorem diagonal_eq_tsum {κ : Type*} (s : NuclearSeries ι H H)
    (b : HilbertBasis κ ℂ H) (j : κ) :
    ⟪b j, s.operator (b j)⟫_ℂ =
      ∑' i, ⟪s.source i, b j⟫_ℂ * ⟪b j, s.target i⟫_ℂ := by
  have h := ((innerSL ℂ (b j)).comp
    (ContinuousLinearMap.apply ℂ H (b j))).map_tsum s.summable_operators
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, InnerProductSpace.rankOne_apply, inner_smul_right, operator] using h

theorem summable_norm_diagonal {κ : Type*} (s : NuclearSeries ι H H)
    (b : HilbertBasis κ ℂ H) : Summable (fun j => ‖⟪b j, s.operator (b j)⟫_ℂ‖) := by
  have hpair := s.summable_norm_diagonal_pairs b
  have hj (j : κ) : Summable (fun i =>
      ‖⟪s.source i, b j⟫_ℂ * ⟪b j, s.target i⟫_ℂ‖) := by
    exact hpair.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hs : Summable (fun j => ∑' i,
      ‖⟪s.source i, b j⟫_ℂ * ⟪b j, s.target i⟫_ℂ‖) :=
    hpair.prod_symm.prod
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro j
  rw [s.diagonal_eq_tsum b j]
  exact norm_tsum_le_tsum_norm (hj j)

theorem trace_eq_diagonal_tsum {κ : Type*} (s : NuclearSeries ι H H)
    (b : HilbertBasis κ ℂ H) :
    s.trace = ∑' j, ⟪b j, s.operator (b j)⟫_ℂ := by
  have hp := (s.summable_norm_diagonal_pairs b).of_norm
  simp_rw [s.diagonal_eq_tsum b]
  calc
    _ = ∑' i, ∑' j, ⟪s.source i, b j⟫_ℂ * ⟪b j, s.target i⟫_ℂ :=
      tsum_congr fun i => (b.tsum_inner_mul_inner _ _).symm
    _ = _ := (hp.tsum_comm (f := fun i j =>
      ⟪s.source i, b j⟫_ℂ * ⟪b j, s.target i⟫_ℂ)).symm

theorem trace_representation_independent {κ : Type*} (s : NuclearSeries ι H H)
    (r : NuclearSeries κ H H) (h : s.operator = r.operator) : s.trace = r.trace := by
  obtain ⟨η, b, _⟩ := exists_hilbertBasis ℂ H
  rw [s.trace_eq_diagonal_tsum b, h, r.trace_eq_diagonal_tsum b]

end NuclearSeries

end Diagonal

end HighDimensionalNeumannPolya

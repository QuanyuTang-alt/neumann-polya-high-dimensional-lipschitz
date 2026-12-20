/-
Adapted for Lean 4.36 and arbitrary Euclidean dimension from Quanyu Tang and Zuoqin Wang,
planar-neumann-dirichlet-comparison-palomar, 097db4d249e46d6dfff0b1c552243265660282be,
Apache-2.0. See NOTICE for the original NeumannProduct development.
-/
module

public import NeumannProduct.Geometry
import Mathlib.Tactic

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace NeumannProduct

/-- The coordinates in the hyperplane orthogonal to the `k`-th coordinate direction. -/
def tangent {n : ℕ} (k : Fin n) (x : Point n) : EuclideanSpace ℝ {j : Fin n // j ≠ k} :=
  WithLp.toLp 2 (fun j => x j.val)

theorem norm_tangent_le {n : ℕ} (k : Fin n) (x : Point n) : ‖tangent k x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  change (∑ j : {j : Fin n // j ≠ k}, (x j.val) ^ 2) ≤ ∑ j, (x j) ^ 2
  rw [← Finset.subtype_univ (fun j : Fin n => j ≠ k),
    Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (fun j : Fin n => (x j) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => sq_nonneg _

/-- Locally at each boundary point, an orthogonal coordinate system centered at that
point puts the open set above the graph of a Lipschitz function. The comparison is
on a ball centered at the boundary point. The profile need only be Lipschitz on the
horizontal ball of the same radius. -/
def HasLipschitzBoundary {n : ℕ} (Ω : Set (Point n)) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (e : Point n ≃ₗᵢ[ℝ] Point n) (k : Fin n) (r : ℝ) (K : NNReal)
      (g : EuclideanSpace ℝ {j : Fin n // j ≠ k} → ℝ),
      0 < r ∧ g 0 = 0 ∧ LipschitzOnWith K g (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g (tangent k (e (x - p))) < (e (x - p)) k

/-- The geometric hypotheses on the domain of the weak Neumann problem. `IsConnected`
includes nonemptiness. -/
def IsBoundedLipschitzDomain {n : ℕ} (Ω : Set (Point n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ HasLipschitzBoundary Ω

end NeumannProduct

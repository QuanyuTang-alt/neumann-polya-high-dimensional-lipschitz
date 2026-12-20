module

public import HighDimensionalNeumannPolya.PhysicalMatrixFamily
public import HighDimensionalNeumannPolya.CellSignRegion

/-! Isometric slices through the frozen translation box. Outside
coordinates are fixed and all variable coordinates have common width. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace ContDiff
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

structure ParameterSlice (d n : ℕ) where
  ε : ℝ≥0
  t : ℝ
  eig : ℝ
  δ : ℝ
  r : Point d
  ζ : ParameterSpace n →ₗᵢ[ℝ] Point d
  ht : 0 < t
  heig : 1/2 ≤ eig
  hδ : 0 < δ
  hδ' : δ ≤ 1
  box : ∀ x ∈ openParameterCube n δ, ∀ i : Fin d, |(r + ζ x) i| ≤ ε * decayWeight i.val

structure FrozenBlock (d : ℕ) (ι H : Type) [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  b : OrthonormalBasis ι ℂ H
  p : ι → ℝ
  y : ι → Point d
  A : H →L[ℂ] H
  self : IsSelfAdjoint A

variable {d n : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ParameterSlice

variable (s : ParameterSlice d n)

def scale := min 1 (s.t/2)

theorem scale_pos : 0 < s.scale := lt_min zero_lt_one (half_pos s.ht)
theorem scale_le : s.scale ≤ 1 := min_le_left _ _

theorem height_sq {h : ℝ} (hp : 0 < h) (hh : h ≤ 1) : (s.scale*h)^2 ≤ s.t / 2 := by
  have hm := mul_le_of_le_one_right s.scale_pos.le hh
  exact (pow_le_of_le_one (mul_pos s.scale_pos hp).le (hm.trans s.scale_le)
    (by decide : (2:ℕ) ≠ 0)).trans (hm.trans (min_le_right _ _))

def shift (x : ParameterSpace n) := s.r + s.ζ x
def project (y : Point d) := s.ζ.toContinuousLinearMap.adjoint (y + s.r)
def law := frozenProductLaw (fun _ : Fin n => s.δ)
def density := equalWidthDensity (Fin n) s.δ
def localDensity (center : ParameterSpace n) (h : ℝ) :=
  coordinateCellDensityMajorant s.density center h

theorem project_inner (v x : ParameterSpace n) (y : Point d) :
    ⟪s.ζ v, y + s.shift x⟫_ℝ = ⟪v, s.project y + x⟫_ℝ := by
  rw [shift, ← add_assoc, inner_add_right, s.ζ.inner_map_map, project, inner_add_right v,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem density_smooth : ContDiff ℝ ∞ s.density := frozenProduct_smooth _
theorem density_nonneg (x : ParameterSpace n) : 0 ≤ s.density x :=
  frozenProduct_nonneg (fun _ => s.hδ) x
theorem law_probability : IsProbabilityMeasure s.law :=
  frozenProduct_probability (fun _ => s.hδ)

def matrix (D : FrozenBlock d ι H) (x : ParameterSpace n) :=
  physicalMatrixFamily D.b s.ε s.t s.eig D.p D.y D.A (s.shift x)

theorem matrix_continuous (D : FrozenBlock d ι H) : Continuous (s.matrix D) :=
  (continuous_physicalMatrixFamily _ _ _ _ _ _ _).comp
    (continuous_const.add s.ζ.continuous)

theorem matrix_self (D : FrozenBlock d ι H) (x : ParameterSpace n) :
    IsSelfAdjoint (s.matrix D x) :=
  physicalMatrixFamily_selfAdjoint _ _ _ _ _ _ D.self _

end ParameterSlice

theorem ParameterSlice.signed_strip (s : ParameterSlice d (n+1)) (D : FrozenBlock d ι H)
    {v : ParameterSpace (n+1)} (hv : ‖v‖ = 1)
    {Q : Set (ParameterSpace (n+1))} {σ h : ℝ} (hp : 0 < h) (hh : h ≤ 1)
    (hQ : Q ⊆ openParameterCube (n+1) s.δ)
    (hs : Q ⊆ cellSignRegion v (s.project ∘ D.y) σ h) :
    SignedStripOn (s.matrix D) v Q σ (s.t*h) (s.scale*h) := by
  refine physicalMatrixFamily_strip D.b s.ε D.p D.y D.self s.r s.ζ hv s.heig s.ht hp.le
    (s.height_sq hp hh) (fun _ hx => s.box _ (hQ hx)) ?_
  intro x hx i
  rw [← ParameterSlice.shift, s.project_inner]
  exact (hs hx i).le

end HighDimensionalNeumannPolya

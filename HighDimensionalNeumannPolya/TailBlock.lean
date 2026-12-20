module

public import HighDimensionalNeumannPolya.SurfaceFactors
public import HighDimensionalNeumannPolya.SurfaceFourier
public import HighDimensionalNeumannPolya.TailEndpoint
public import HighDimensionalNeumannPolya.HilbertRowsLinear
public import HighDimensionalNeumannPolya.SpatialDensitySandwichBounds

/-! A localized free kinetic commutator is Hilbert--Schmidt and has
a literal difference kernel on its bounding shell. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {q : ℝ} {Ω : Opens (Point d)}
namespace TailComm
variable {T δ M : ℝ}
open SurfaceBand
variable (Ω : Opens (Point d)) (hf : volume (Ω : Set (Point d)) < ∞)
  {l r : BoundedSymbol (Point d)}

def bracket (T : ℝ) :=
  U Ω hf * (shellPositiveSymbol T).operator volume -
    (shellPositiveSymbol T).operator volume * U Ω hf

def block (T : ℝ) (l r : BoundedSymbol (Point d)) :=
  l.operator volume * bracket Ω hf T * r.operator volume

theorem bracket_hs (T : ℝ) : IsHilbertSchmidt (bracket Ω hf T) := by
  have hi := integrableBoundedSymbol_memLp _ (symbol_int Ω hf)
  have hj : MemLp (shellPositiveSymbol (d:=d) T).symbol 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (BoundedSymbol.measurable _).aestronglyMeasurable).mpr
    simpa only [shellPositiveSymbol,Complex.norm_real,Real.norm_eq_abs,sq_abs,positiveShell] using
      integrable_positiveShell_sq d T
  exact (fourierDensity_rightLocalized_isHilbertSchmidt _ _ hi hj).sub
    (fourierDensity_leftLocalized_estimate _ _ hi hj (fun x => Complex.conj_ofReal _)).1

set_option maxHeartbeats 850000 in
theorem bracket_adj (T : ℝ) : (bracket Ω hf T).adjoint = -bracket Ω hf T := by
  have hu := fourierDensity_selfAdjoint (symbol Ω hf) (fun x => Complex.conj_ofReal _)
  have hx := (shellPositiveSymbol (d:=d) T).operator_selfAdjoint volume
    (fun x => Complex.conj_ofReal _)
  rw [bracket,U,map_sub,sharp_adjoint_mul,sharp_adjoint_mul,hu.adjoint_eq,hx.adjoint_eq,neg_sub]

theorem block_hs (T : ℝ) (l r : BoundedSymbol (Point d)) :
    IsHilbertSchmidt (block Ω hf T l r) :=
  ((bracket_hs Ω hf T).comp_left _).comp_right _

theorem block_adj (T : ℝ) (hl : ∀ ξ, (starRingEnd ℂ) (l.symbol ξ) = l.symbol ξ)
    (hr : ∀ ξ, (starRingEnd ℂ) (r.symbol ξ) = r.symbol ξ) :
    (block Ω hf T l r).adjoint = -block Ω hf T r l := by
  rw [block,block,sharp_adjoint_mul,sharp_adjoint_mul _ (bracket Ω hf T),
    (l.operator_selfAdjoint volume hl).adjoint_eq,(r.operator_selfAdjoint volume hr).adjoint_eq,
    bracket_adj,neg_mul,mul_neg,mul_assoc]

theorem U_rows : HasHilbertRows (U Ω hf) (fun ξ η => 𝓕 (symbol Ω hf).symbol (ξ-η)) :=
  HasHilbertRows.spatial _ (symbol_int Ω hf) (integrableBoundedSymbol_memLp _ (symbol_int Ω hf))
    (fun _ => Complex.conj_ofReal _)

theorem bracket_rows (T : ℝ) :
    HasHilbertRows (bracket Ω hf T) (fun ξ η =>
      ((positiveShell d T η - positiveShell d T ξ : ℝ) : ℂ) * 𝓕 (symbol Ω hf).symbol (ξ-η)) := by
  apply ((U_rows Ω hf).bracket (shellPositiveSymbol T)).congr
  intro ξ η
  rw [Complex.ofReal_sub]
  rfl

def blockKernel (l r : BoundedSymbol (Point d)) (ξ η : Point d) :=
  l.symbol ξ * ((shellX d 0 η - shellX d 0 ξ : ℝ) : ℂ) * r.symbol η *
    𝓕 (symbol Ω hf).symbol (ξ-η)

theorem block_rows (hl : Endpoint T l) (hr : Endpoint T r) :
    HasHilbertRows (block Ω hf T l r) (blockKernel Ω hf l r) := by
  apply ((bracket_rows Ω hf T).sandwich l r).congr
  intro ξ η
  unfold blockKernel
  by_cases h : shellX d T ξ ≤ 0
  · simp only [hl.out ξ h,zero_mul]
  by_cases g : shellX d T η ≤ 0
  · simp only [hr.out η g,mul_zero,zero_mul]
  have he : positiveShell d T η - positiveShell d T ξ = shellX d 0 η - shellX d 0 ξ := by
    rw [positiveShell,positiveShell,max_eq_left (le_of_not_ge g),max_eq_left (le_of_not_ge h)]
    unfold shellX
    ring
  rw [he]
  ring

end TailComm
end HighDimensionalNeumannPolya

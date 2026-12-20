module

public import HighDimensionalNeumannPolya.TailMainBlocks
public import HighDimensionalNeumannPolya.TailRemainder

/-! Identify the remainder operator exactly, with no spectral
or spatial regularization parameter left implicit. -/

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
variable {n : ℕ}

def cellTerm (δ : ℝ) (j : ℕ) (x y : ℝ) :=
  fraction δ j x * cell δ j y + fraction δ j y * cell δ j x

theorem mixed_rows (δ : ℝ) (j : Fin n) :
    HasHilbertRows (mixed Ω hf δ j) (fun ξ η =>
      (cellTerm δ j (shellX d 0 ξ) (shellX d 0 η) : ℂ) *
        (((shellX d 0 η - shellX d 0 ξ : ℝ):ℂ) * 𝓕 (symbol Ω hf).symbol (ξ-η))) := by
  have ha := (interior_band d (width_nonneg δ n) δ j).endpoint
  have hb := (exterior_band d δ j.isLt).endpoint
  apply ((block_rows Ω hf ha hb).add (block_rows Ω hf hb ha)).congr
  intro ξ η
  simp only [blockKernel,interior,exterior,multiplier,cellTerm,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem sum_cell (δ : ℝ) (n : ℕ) (x y : ℝ) :
    (∑ j : Fin n, cellTerm δ j x y) = coeff δ n x y + coeff δ n y x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => cellTerm δ j x y)]
  simp only [cellTerm,Finset.sum_add_distrib,coeff]

def remainder (δ : ℝ) (n : ℕ) := bracket Ω hf 0 - principal Ω hf δ n

theorem remainder_hs (δ : ℝ) (n : ℕ) : IsHilbertSchmidt (remainder Ω hf δ n) :=
  (bracket_hs Ω hf 0).sub (principal_hs Ω hf δ n)

theorem remainder_adj (δ : ℝ) (n : ℕ) :
    (remainder Ω hf δ n).adjoint = -remainder Ω hf δ n := by
  rw [remainder,map_sub,bracket_adj,principal_adj]
  abel

theorem remainder_rows (δ : ℝ) (n : ℕ) :
    HasHilbertRows (remainder Ω hf δ n) (fun ξ η =>
      (err δ n ξ η : ℂ) * 𝓕 (symbol Ω hf).symbol (ξ-η)) := by
  have ha := (core_band d (width_nonneg δ n)).endpoint
  have hb := HasHilbertRows.sum Finset.univ (mixed_rows (n:=n) Ω hf δ)
  apply ((bracket_rows Ω hf 0).sub ((block_rows Ω hf ha ha).add hb)).congr
  intro ξ η
  rw [← Finset.sum_mul,← Complex.ofReal_sum,sum_cell]
  simp only [err,residual,blockKernel,core,multiplier,positiveShell,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem remainder_sq (δ : ℝ) (n : ℕ) :
    let f := fun z : Point d × Point d =>
      err δ n z.1 z.2 ^ 2 * ‖𝓕 (symbol Ω hf).symbol (z.1-z.2)‖ ^ 2
    Integrable f (volume.prod volume) ∧
      hilbertSchmidtNorm (remainder Ω hf δ n) ^ 2 = ∫ z, f z ∂volume.prod volume := by
  have h := (remainder_rows Ω hf δ n).sq (remainder_hs Ω hf δ n)
  simpa only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

end TailComm
end HighDimensionalNeumannPolya

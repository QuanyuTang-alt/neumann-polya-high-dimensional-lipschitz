module

public import HighDimensionalNeumannPolya.GridDenominator

/-! Simultaneous commutator expansion for the squared penalized
denominator. The scalar penalty is bounded on the full support. -/

@[expose] public noncomputable section
open Set
open scoped NNReal
namespace HighDimensionalNeumannPolya
open ComplexNeumann
open NeumannProduct (Point)

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {ε : ℝ≥0}
  (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (m : ι → ℝ)

def gridSquare (ε : ℝ≥0) (t eig : ℝ) (p : PrimarySpace d) :=
  basisDiag b (fun i => eig * physicalFrozenD ε t p.2 (y i)^2 + eig*p.1*m i)

def gridSquareCost (U : H →L[ℂ] H) (ε : ℝ≥0) (t eig : ℝ) :=
  |eig| * ((gridMassD b y ε t * gridCostD b y U ε t +
    gridMassD b y ε t * gridCostD b y U ε t) + gridComm U (basisDiag b (fun i => 2*m i)))

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridSquare_eq (ε : ℝ≥0) (t eig : ℝ) (p : PrimarySpace d) :
    gridSquare b y m ε t eig p =
      (eig:ℂ) • (gridD b y ε t p * gridD b y ε t p +
        ((p.1/2:ℝ):ℂ) • basisDiag b (fun i => 2*m i)) := by
  apply basis_ext b
  intro i
  simp only [gridSquare,gridD,basisDiag_mul,smul_apply,add_apply,basisDiag_apply,smul_smul,
    ← add_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  congr 1
  ring

theorem gridSquare_trace (U : H →L[ℂ] H) (he : (ε:ℝ) ≤ 1/1000) (t eig : ℝ) :
    UniformTrace {p | PrimaryBox ε p} (fun p =>
      U * gridSquare b y m ε t eig p - gridSquare b y m ε t eig p * U)
      (gridSquareCost b y m U ε t eig) := by
  let s : Set (PrimarySpace d) := {p | PrimaryBox ε p}
  have h := gridD_uniform b y U he t
  have hl (p : PrimarySpace d) (hp : p ∈ s) : ‖((p.1/2:ℝ):ℂ)‖ ≤ 1 := by
    have h' : PrimaryBox ε p := hp
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [h'.1.1,h'.1.2]
  have hm := (UniformMultiplier.const s U (basisDiag b (fun i => 2*m i))).smul hl
  have hh := ((h.mul h).add hm).comm.const_smul (eig:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  apply hh.congr
  intro p _
  simp only [gridSquare_eq,mul_smul_comm,smul_mul_assoc,smul_sub]

end HighDimensionalNeumannPolya

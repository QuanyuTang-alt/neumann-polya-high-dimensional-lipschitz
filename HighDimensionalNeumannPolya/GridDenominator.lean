module

public import HighDimensionalNeumannPolya.UniformMultiplier
public import HighDimensionalNeumannPolya.ActivePhysicalRow
public import HighDimensionalNeumannPolya.FrozenClassical

/-! A polynomial expansion of the actual grid denominator in the
primary variables. Coefficient losses are just the sum of the
individual multiplier and commutator bounds. -/

@[expose] public noncomputable section
open Set
open scoped NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open ComplexNeumann
open NeumannProduct (Point)

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {ε : ℝ≥0} {t : ℝ}

theorem primaryBox_norm (he : (ε:ℝ) ≤ 1/1000) {p : PrimarySpace d} (hp : PrimaryBox ε p) :
    ‖p.2‖ ≤ 1 :=
  (norm_translation_le ε p.2 hp.2).trans (by linarith only [he])

def gridConstant (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (ε : ℝ≥0) (t : ℝ) :=
  basisDiag b (fun i => t + physicalRegularization ε (y i))
def gridLinear (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (k : Fin d) :=
  basisDiag b (fun i => 2 * y i k)
def gridD (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (ε : ℝ≥0) (t : ℝ)
    (p : PrimarySpace d) := basisDiag b (fun i => physicalFrozenD ε t p.2 (y i))

variable (b : OrthonormalBasis ι ℂ H) (y : ι → Point d) (U : H →L[ℂ] H)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem gridD_eq (ε : ℝ≥0) (t : ℝ) (p : PrimarySpace d) :
    gridD b y ε t p = gridConstant b y ε t +
      (∑ k, (p.2 k : ℂ) • gridLinear b y k) + (‖p.2‖ ^ 2 : ℝ) • (1 : H →L[ℂ] H) := by
  apply basis_ext b
  intro i
  simp only [gridD,gridConstant,gridLinear,add_apply,smul_apply,sum_apply,one_apply_eq_self,
    basisDiag_apply,smul_smul,physicalFrozenD,PiLp.inner_apply,RCLike.inner_apply,
    starRingEnd_apply,star_trivial,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,
    ← Complex.coe_smul,← Finset.sum_smul,← add_smul]
  congr 1
  rw [Finset.mul_sum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

def gridMassD (ε : ℝ≥0) (t : ℝ) :=
  ‖gridConstant b y ε t‖ + (∑ k, ‖gridLinear b y k‖) + ‖(1 : H →L[ℂ] H)‖

def gridComm (U Z : H →L[ℂ] H) := traceNorm (U*Z-Z*U)

def gridCostD (ε : ℝ≥0) (t : ℝ) :=
  gridComm U (gridConstant b y ε t) + (∑ k, gridComm U (gridLinear b y k)) +
    gridComm U (1 : H →L[ℂ] H)

theorem gridD_uniform (he : (ε:ℝ) ≤ 1/1000) (t : ℝ) :
    UniformMultiplier {p | PrimaryBox ε p} U (gridD b y ε t)
      (gridMassD b y ε t) (gridCostD b y U ε t) := by
  let s : Set (PrimarySpace d) := {p | PrimaryBox ε p}
  have hc (k : Fin d) (p : PrimarySpace d) (hp : p ∈ s) : ‖(p.2 k : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le p.2 k).trans (primaryBox_norm he hp)
  have hd (p : PrimarySpace d) (hp : p ∈ s) : ‖((‖p.2‖^2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (primaryBox_norm he hp)
  have hs := UniformMultiplier.sum Finset.univ (fun k p => (p.2 k : ℂ) • gridLinear b y k)
    (u:=fun k => ‖gridLinear b y k‖) (v:=fun k => gridComm U (gridLinear b y k))
    (s:=s) (U:=U) (fun k _ => (UniformMultiplier.const s U (gridLinear b y k)).smul (hc k))
  have hh := ((UniformMultiplier.const s U (gridConstant b y ε t)).add hs).add
    ((UniformMultiplier.const s U 1).smul hd)
  have e : gridD b y ε t = fun p => gridConstant b y ε t +
      (∑ k, (p.2 k : ℂ) • gridLinear b y k) + ((‖p.2‖^2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    funext p
    rw [gridD_eq,Complex.coe_smul]
  rw [e]
  exact hh

end HighDimensionalNeumannPolya

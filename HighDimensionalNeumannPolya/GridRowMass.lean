module

public import HighDimensionalNeumannPolya.GridWindowCost
public import HighDimensionalNeumannPolya.GridBandPowers
public import HighDimensionalNeumannPolya.GridBandSplit

/-! Three scalar endpoint masses suffice, including at the terminal row. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
namespace GridBand
variable {d : ℕ} {ι H : Type} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {D : GridBand d ι H} {C : GridSource d} {f h : ι → ℝ} {g R M N m : ℝ}
variable {w a q t l : ℝ} {ε : ℝ≥0} {i j : SignedSlot d}

def output (D : GridBand d ι H) (i : SignedSlot d) := primaryOutputWeight (signedSteps d) i ∘ D.y
def endWeight (D : GridBand d ι H) (ε : ℝ≥0) (a t : ℝ) (i : SignedSlot d) :=
  D.output i * gridRoot ε a t D.y

structure RowMass (D : GridBand d ι H) (ε : ℝ≥0) (a t : ℝ) (i : SignedSlot d) (M : ℝ) : Prop where
  root : D.mass (D.endWeight ε a t i) ≤ M
  shell : D.mass (D.output i * (gridX ε t D.y * gridRoot ε a t D.y)) ≤ M
  cubic : D.mass ((gridRoot ε a t D.y * gridRoot ε a t D.y) * D.endWeight ε a t i) ≤ M

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem RowMass.nonneg (h : D.RowMass ε a t i M) : 0 ≤ M := (D.mass_nonneg _).trans h.root

omit [FiniteDimensional ℂ H] in
theorem Coarse.outputOp (h : D.Coarse C w) (i : SignedSlot d) :
    PowerCap d 0 1 ‖basisDiag D.b (D.output i)‖ :=
  (PowerCap.unit h.two zero_le_one).mono (norm_nonneg _) (basisDiag_norm D.b zero_le_one
    fun _ => primaryOutputWeight_norm_le _ i _)

theorem Coarse.endpointBounds (h : D.Coarse C w) (v : GridWindow d ε a q t l) (i : SignedSlot d) :
    let u := gridRoot ε a t D.y
    let x := gridX ε t D.y
    (∀ r, |(D.output i * u) r| ≤ (d:ℝ)^300) ∧
    (∀ r, |(D.output i * (x*u)) r| ≤ (d:ℝ)^300) ∧
    (∀ r, |((u*u) * (D.output i*u)) r| ≤ (d:ℝ)^300) := by
  have he : (ε:ℝ) ≤ 1 := by linarith only [v.small]
  have ht : |t| ≤ d := (abs_of_pos (v.bottom.trans_le v.level)).le.trans v.top
  have hx := (h.symbols.shell he ht).op
  have hk := (h.symbols.root he ht v.root v.upper v.large).op
  have aux {n : ℕ} {f : ι → ℝ} (hf : PowerCap d n 1 ‖basisDiag D.b f‖)
      (hn : n ≤ 300) (r : ι) : |f r| ≤ (d:ℝ)^300 :=
    (basisDiag_le_norm D.b f r).trans (hf.raise hn).bound1
  have h₁ := (h.outputOp i).op_mul hk
  have h₂ := (h.outputOp i).op_mul (hx.op_mul hk)
  have h₃ := (hk.op_mul hk).op_mul h₁
  simp only [basisDiag_mul] at h₁ h₂ h₃
  exact ⟨aux h₁ (by decide),aux h₂ (by decide),aux h₃ (by decide)⟩

theorem Coarse.endpoints (h : D.Coarse C w) (v : GridWindow d ε a q t l)
    (hi : D.RowMass ε a t i M) (hj : D.RowMass ε a t j N) :
    let u := gridRoot ε a t D.y
    let x := gridX ε t D.y
    D.Endpoints (D.output i) (D.output j) u (x*u) (u*u) ((d:ℝ)^300) (M*N) := by
  obtain ⟨hu,hv,hz⟩ := h.endpointBounds v i
  obtain ⟨hu',hv',hz'⟩ := h.endpointBounds v j
  exact ⟨⟨hu,hu',mul_le_mul hi.root hj.root (D.mass_nonneg _) hi.nonneg⟩,
    ⟨hv,hu',mul_le_mul hi.shell hj.root (D.mass_nonneg _) hi.nonneg⟩,
    ⟨hu,hv',mul_le_mul hi.root hj.shell (D.mass_nonneg _) hi.nonneg⟩,
    ⟨hu,hz',mul_le_mul hi.root hj.cubic (D.mass_nonneg _) hi.nonneg⟩,
    ⟨hu',hz,(mul_le_mul hj.root hi.cubic (D.mass_nonneg _) hj.nonneg).trans_eq (mul_comm _ _)⟩⟩

end GridBand
end HighDimensionalNeumannPolya

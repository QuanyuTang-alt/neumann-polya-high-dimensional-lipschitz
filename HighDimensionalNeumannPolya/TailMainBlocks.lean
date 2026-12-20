module

public import HighDimensionalNeumannPolya.TailBinSymbol
public import HighDimensionalNeumannPolya.TailBlockTrace
public import HighDimensionalNeumannPolya.SourceLayerFiniteSums
public import HighDimensionalNeumannPolya.SourceCutoffFiniteReconstruction

/-! Sum the localized blocks symmetrically to preserve the
skew-adjoint structure of the full commutator. -/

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

def mixed (δ : ℝ) {n : ℕ} (j : Fin n) :=
  block Ω hf (width δ n) (interior d δ j) (exterior d δ j) +
  block Ω hf (width δ n) (exterior d δ j) (interior d δ j)

def principal (δ : ℝ) (n : ℕ) :=
  block Ω hf (width δ n) (core d) (core d) + ∑ j : Fin n, mixed Ω hf δ j

theorem principal_hs (δ : ℝ) (n : ℕ) : IsHilbertSchmidt (principal Ω hf δ n) := by
  have h (j : Fin n) : IsHilbertSchmidt (mixed Ω hf δ j) :=
    (block_hs Ω hf _ _ _).add (block_hs Ω hf _ _ _)
  exact (block_hs Ω hf _ _ _).add
    (hilbertSchmidt_finset_sum Finset.univ _ (fun i _ => h i)).1

theorem mixed_adj (δ : ℝ) (j : Fin n) : (mixed Ω hf δ j).adjoint = -mixed Ω hf δ j := by
  have h₁ (ξ) : (starRingEnd ℂ) ((interior d δ j).symbol ξ) =
      (interior d δ j).symbol ξ := Complex.conj_ofReal _
  have h₂ (ξ) : (starRingEnd ℂ) ((exterior d δ j).symbol ξ) =
      (exterior d δ j).symbol ξ := Complex.conj_ofReal _
  rw [mixed,map_add,block_adj Ω hf _ h₁ h₂,block_adj Ω hf _ h₂ h₁,neg_add_rev]

theorem principal_adj (δ : ℝ) (n : ℕ) :
    (principal Ω hf δ n).adjoint = -principal Ω hf δ n := by
  have h (ξ) : (starRingEnd ℂ) ((core d).symbol ξ) = (core d).symbol ξ := Complex.conj_ofReal _
  simp only [principal,map_add,block_adj Ω hf _ h h,map_sum,mixed_adj,Finset.sum_neg_distrib,
    neg_add]

theorem width_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ width δ n := by unfold width; positivity

theorem mixed_trace (hd : 4 ≤ d) (hTd : width δ n ≤ (d:ℝ)/2) (j : Fin n) :
    IsTraceClass (mixed Ω hf δ j * sharpK d) ∧
    traceNorm (mixed Ω hf δ j * sharpK d) ≤
      2*(charge (width δ n)*(unitWeyl d*surfaceVolume Ω hf)) := by
  have ht := width_nonneg δ n
  have ha := interior_band d ht δ j
  have hb := exterior_band d δ j.isLt
  have h₁ := weighted_trace Ω hf hd ht hTd ha hb
  have h₂ := weighted_trace Ω hf hd ht hTd hb ha
  rw [mixed,add_mul,two_mul]
  exact ⟨h₁.1.add h₂.1,(traceNorm_add_le h₁.1 h₂.1).trans (add_le_add h₁.2 h₂.2)⟩

def totalCharge (δ : ℝ) (n : ℕ) := (1+2*(n:ℝ))*charge (width δ n)

theorem totalCharge_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ totalCharge δ n :=
  mul_nonneg (by positivity) (charge_pos _).le

theorem principal_trace (hd : 4 ≤ d) (hTd : width δ n ≤ (d:ℝ)/2) :
    IsTraceClass (principal Ω hf δ n * sharpK d) ∧
    traceNorm (principal Ω hf δ n * sharpK d) ≤
      totalCharge δ n * (unitWeyl d * surfaceVolume Ω hf) := by
  have ht := width_nonneg δ n
  have ha := weighted_trace Ω hf hd ht hTd (core_band d ht) (core_band d ht)
  have hb := traceNorm_finset_sum_le Finset.univ
    (fun j : Fin n => mixed Ω hf δ j * sharpK d)
    (fun j _ => (mixed_trace Ω hf hd hTd j).1)
  rw [principal,add_mul,Finset.sum_mul]
  refine ⟨ha.1.add hb.1,(traceNorm_add_le ha.1 hb.1).trans ?_⟩
  refine (add_le_add ha.2 (hb.2.trans
    (Finset.sum_le_sum fun j _ => (mixed_trace Ω hf hd hTd j).2))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,totalCharge]
  ring

end TailComm
end HighDimensionalNeumannPolya

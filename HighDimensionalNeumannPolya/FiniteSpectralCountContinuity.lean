module

public import HighDimensionalNeumannPolya.FiniteInclusiveSpectralCount
public import HighDimensionalNeumannPolya.FiniteSpectralCountMeasurability

/-!
For a continuous self-adjoint family, the strict negative count is
lower semicontinuous and the inclusive count is upper semicontinuous.
Both counts near a fixed operator lie in the same interval, whose
width is exactly its actual nullity.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HighDimensionalNeumannPolya

variable {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K] [TopologicalSpace P]

omit [FiniteDimensional ℂ K] in
theorem continuous_posPart_selfAdjoint_family
    {A : P → K →L[ℂ] K} (hA : Continuous A) (hreal : ∀ p, IsSelfAdjoint (A p)) :
    Continuous (fun p => (A p)⁺) := by
  have hc : Continuous (fun p => (2⁻¹ : ℝ) • (CFC.abs (A p) + A p)) :=
    ((CFC.continuous_abs.comp hA).add hA).const_smul (2⁻¹ : ℝ)
  convert hc using 1
  funext p
  rw [CFC.abs_add_self (A p) (hreal p), two_smul, smul_add, ← add_smul]
  norm_num

theorem eventually_finitePositiveSpectralDimension_ge
    {A : P → K →L[ℂ] K} (hA : Continuous A) (hreal : ∀ p, IsSelfAdjoint (A p))
    (p : P) :
    ∀ᶠ q in 𝓝 p, Module.finrank ℂ (positiveSpectralSubspace (A p)) ≤
      Module.finrank ℂ (positiveSpectralSubspace (A q)) := by
  simp_rw [positiveSpectralSubspace_finrank_eq_rank_posPart]
  let n := Module.finrank ℂ (A p)⁺.range
  have ho := isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := K) (F := K) n
  have hm : (A p)⁺ ∈ {B : K →L[ℂ] K | (n : Cardinal) ≤ B.toLinearMap.rank} := by
    simp only [mem_ofPred_eq, LinearMap.rank, ← Module.finrank_eq_rank]
    exact le_rfl
  have he := (continuous_posPart_selfAdjoint_family hA hreal).continuousAt
    (ho.mem_nhds hm)
  filter_upwards [he] with q hq
  change (n : Cardinal) ≤ ((A q)⁺).toLinearMap.rank at hq
  simpa only [n, LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le] using hq

theorem eventually_finiteMatrixNegativeCount_ge
    {A : P → K →L[ℂ] K} (hA : Continuous A) (hreal : ∀ p, IsSelfAdjoint (A p))
    (p : P) :
    ∀ᶠ q in 𝓝 p, finiteMatrixNegativeCount (A p) ≤ finiteMatrixNegativeCount (A q) :=
  eventually_finitePositiveSpectralDimension_ge hA.neg (fun q => (hreal q).neg) p

theorem finiteMatrixCountWithInclusion_between
    (inclusive : Bool) (A : K →L[ℂ] K) (hA : IsSelfAdjoint A) :
    finiteMatrixNegativeCount A ≤ finiteMatrixNegativeCountWithInclusion inclusive A ∧
      finiteMatrixNegativeCountWithInclusion inclusive A ≤
        finiteMatrixNegativeCountWithInclusion true A := by
  rw [finiteMatrixNegativeCountWithInclusion_eq inclusive A hA,
    finiteMatrixNegativeCountWithInclusion_eq true A hA]
  cases inclusive <;> simp

theorem eventually_finiteMatrixCountWithInclusion_between
    (inclusive : Bool) {A : P → K →L[ℂ] K}
    (hA : Continuous A) (hreal : ∀ p, IsSelfAdjoint (A p)) (p : P) :
    ∀ᶠ q in 𝓝 p,
      finiteMatrixNegativeCount (A p) ≤ finiteMatrixNegativeCountWithInclusion inclusive (A q) ∧
      finiteMatrixNegativeCountWithInclusion inclusive (A q) ≤
        finiteMatrixNegativeCountWithInclusion true (A p) := by
  have hn := eventually_finiteMatrixNegativeCount_ge hA hreal p
  have hp := eventually_finiteMatrixNegativeCount_ge hA.neg (fun q => (hreal q).neg) p
  filter_upwards [hn, hp] with q hq hqp
  change finiteMatrixNegativeCount (-A p) ≤ finiteMatrixNegativeCount (-A q) at hqp
  have hb := finiteMatrixCountWithInclusion_between inclusive (A q) (hreal q)
  have heq := finiteMatrixInclusiveCount_add_opposite_strictCount (A q) (hreal q)
  have hep := finiteMatrixInclusiveCount_add_opposite_strictCount (A p) (hreal p)
  exact ⟨hq.trans hb.1, hb.2.trans (by omega)⟩

theorem finiteMatrixCountWithInclusion_local_oscillation
    (inclusive : Bool) {A : P → K →L[ℂ] K}
    (hA : Continuous A) (hreal : ∀ p, IsSelfAdjoint (A p)) (p : P) :
    ∃ U ∈ 𝓝 p, ∀ u ∈ U, ∀ v ∈ U,
      |(finiteMatrixNegativeCountWithInclusion inclusive (A u) : ℝ) -
          finiteMatrixNegativeCountWithInclusion inclusive (A v)| ≤
        (Module.finrank ℂ (A p).ker : ℝ) := by
  let U : Set P := {q |
    finiteMatrixNegativeCount (A p) ≤ finiteMatrixNegativeCountWithInclusion inclusive (A q) ∧
    finiteMatrixNegativeCountWithInclusion inclusive (A q) ≤
      finiteMatrixNegativeCountWithInclusion true (A p)}
  refine ⟨U, eventually_finiteMatrixCountWithInclusion_between inclusive hA hreal p, ?_⟩
  intro u hu v hv
  have hu₁ : (finiteMatrixNegativeCount (A p) : ℝ) ≤
      finiteMatrixNegativeCountWithInclusion inclusive (A u) := by exact_mod_cast hu.1
  have hu₂ : (finiteMatrixNegativeCountWithInclusion inclusive (A u) : ℝ) ≤
      finiteMatrixNegativeCountWithInclusion true (A p) := by exact_mod_cast hu.2
  have hv₁ : (finiteMatrixNegativeCount (A p) : ℝ) ≤
      finiteMatrixNegativeCountWithInclusion inclusive (A v) := by exact_mod_cast hv.1
  have hv₂ : (finiteMatrixNegativeCountWithInclusion inclusive (A v) : ℝ) ≤
      finiteMatrixNegativeCountWithInclusion true (A p) := by exact_mod_cast hv.2
  have he : (finiteMatrixNegativeCountWithInclusion true (A p) : ℝ) =
      finiteMatrixNegativeCount (A p) + Module.finrank ℂ (A p).ker := by
    exact_mod_cast finiteMatrixNegativeCountWithInclusion_eq true (A p) (hreal p)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end HighDimensionalNeumannPolya

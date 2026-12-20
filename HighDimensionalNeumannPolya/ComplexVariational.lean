module

public import HighDimensionalNeumannPolya.ComplexNeumannCount
public import HighDimensionalNeumannPolya.Weyl
public import Mathlib.Topology.Order.Compact

/-!
Zero-based complex Neumann variational levels and their strict relation to
the actual noncompact spectral count. The high-dimensional count estimate
is not assumed or asserted in this module.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

def massSq {Ω : Opens (Point d)} (u : Sobolev Ω) : ℝ := (mass u u).re

def energySq {Ω : Opens (Point d)} (u : Sobolev Ω) : ℝ := (energy u u).re

theorem massSq_eq_norm_sq {Ω : Opens (Point d)} (u : Sobolev Ω) :
    massSq u = ‖value Ω u‖ ^ 2 := by
  change RCLike.re (inner ℂ (value Ω u) (value Ω u)) = _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem energySq_eq_norm_sq {Ω : Opens (Point d)} (u : Sobolev Ω) :
    energySq u = ‖gradient Ω u‖ ^ 2 := by
  change RCLike.re (inner ℂ (gradient Ω u) (gradient Ω u)) = _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem massSq_pos {Ω : Opens (Point d)} {u : Sobolev Ω} (hu : u ≠ 0) :
    0 < massSq u := by
  rw [massSq_eq_norm_sq]
  have hv : value Ω u ≠ 0 := by
    intro h
    exact hu ((value_injective Ω) (by simpa using h))
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

def rayleigh {Ω : Opens (Point d)} (u : Sobolev Ω) : ℝ := energySq u / massSq u

theorem rayleigh_nonneg {Ω : Opens (Point d)} (u : Sobolev Ω) : 0 ≤ rayleigh u := by
  rw [rayleigh, energySq_eq_norm_sq, massSq_eq_norm_sq]
  positivity

theorem rayleigh_smul {Ω : Opens (Point d)} (u : Sobolev Ω)
    {a : ℂ} (ha : a ≠ 0) : rayleigh (a • u) = rayleigh u := by
  simp only [rayleigh, massSq_eq_norm_sq, energySq_eq_norm_sq, map_smul,
    norm_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))

theorem rayleigh_lt_iff {Ω : Opens (Point d)} {u : Sobolev Ω}
    (hu : u ≠ 0) (E : ℝ) : rayleigh u < E ↔ 0 < positiveForm E u := by
  rw [rayleigh, div_lt_iff₀ (massSq_pos hu), positiveForm]
  change energySq u < E * massSq u ↔ 0 < E * massSq u - energySq u
  exact sub_pos.symm

def upperRayleigh {Ω : Opens (Point d)} (S : Submodule ℂ (Sobolev Ω)) : ℝ≥0∞ :=
  ⨆ u : {u : S // u ≠ 0}, ENNReal.ofReal (rayleigh (u.val : Sobolev Ω))

/-- The `(j + 1)`-dimensional min-max definition, numbered from zero. -/
def variationalLevel (Ω : Opens (Point d)) (j : ℕ) : ℝ≥0∞ :=
  ⨅ S : {S : Submodule ℂ (Sobolev Ω) //
    FiniteDimensional ℂ S ∧ Module.finrank ℂ S = j + 1}, upperRayleigh S.val

theorem uniform_rayleigh_bound {Ω : Opens (Point d)} {E : ℝ}
    (S : Submodule ℂ (Sobolev Ω)) [FiniteDimensional ℂ S]
    (hS : IsPositiveSubspace E S) :
    ∃ M : ℝ, M < E ∧ ∀ u : S, u ≠ 0 → rayleigh (u : Sobolev Ω) ≤ M := by
  let f : S → ℝ := fun u => rayleigh (u : Sobolev Ω)
  have hf : ContinuousOn f (Metric.sphere 0 1) := by
    apply ContinuousOn.div
    · simp_rw [energySq_eq_norm_sq]
      fun_prop
    · simp_rw [massSq_eq_norm_sq]
      fun_prop
    · intro u hu
      exact (massSq_pos (Subtype.coe_ne_coe.mpr
        (ne_zero_of_mem_sphere (by norm_num) ⟨u, hu⟩))).ne'
  have hlt : ∀ u ∈ Metric.sphere (0 : S) 1, f u < E := by
    intro u hu
    exact (rayleigh_lt_iff (Subtype.coe_ne_coe.mpr
      (ne_zero_of_mem_sphere (by norm_num) ⟨u, hu⟩)) E).mpr
        (hS u (ne_zero_of_mem_sphere (by norm_num) ⟨u, hu⟩))
  obtain ⟨M, hM, hbound⟩ :=
    (isCompact_sphere (0 : S) 1).exists_forall_le' (α := ℝᵒᵈ) hf hlt
  refine ⟨M, hM, fun u hu => ?_⟩
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : ((‖u‖⁻¹ : ℝ) : ℂ) • u ∈ Metric.sphere (0 : S) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn)]
    exact inv_mul_cancel₀ hn.ne'
  have hv : rayleigh (((‖u‖⁻¹ : ℝ) : ℂ) • (u : Sobolev Ω)) ≤ (show ℝ from M) :=
    hbound (((‖u‖⁻¹ : ℝ) : ℂ) • u) hs
  rwa [rayleigh_smul _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hn.ne'))] at hv

theorem variationalLevel_lt_of_positive_subspace {Ω : Opens (Point d)}
    {E : ℝ} (hE : 0 < E) {j : ℕ}
    (S : Submodule ℂ (Sobolev Ω)) [FiniteDimensional ℂ S]
    (hdim : Module.finrank ℂ S = j + 1) (hS : IsPositiveSubspace E S) :
    variationalLevel Ω j < ENNReal.ofReal E := by
  obtain ⟨M, hM, hbound⟩ := uniform_rayleigh_bound S hS
  have hsup : upperRayleigh S ≤ ENNReal.ofReal M :=
    iSup_le fun u => ENNReal.ofReal_le_ofReal (hbound u.val u.property)
  exact (iInf_le _ ⟨S, inferInstance, hdim⟩).trans_lt
    (hsup.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hE).mpr hM))

theorem exists_positive_subspace_of_lt_formIndex {Ω : Opens (Point d)}
    {E : ℝ} {j : ℕ} (hj : (j : ℕ∞) < formIndex Ω E) :
    ∃ S : Submodule ℂ (Sobolev Ω), FiniteDimensional ℂ S ∧
      Module.finrank ℂ S = j + 1 ∧ IsPositiveSubspace E S := by
  obtain ⟨n, ⟨S, hfin, rfl, hS⟩, hn⟩ := lt_sSup_iff.mp hj
  let : FiniteDimensional ℂ S := hfin
  have hd : j + 1 ≤ Module.finrank ℂ S :=
    Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hn)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hd
  let w : Fin (j + 1) → Sobolev Ω := fun i => (v i : Sobolev Ω)
  have hw : LinearIndependent ℂ w :=
    hv.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let T := Submodule.span ℂ (Set.range w)
  have hfinT : FiniteDimensional ℂ T :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  have hdimT : Module.finrank ℂ T = j + 1 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hw
  have hle : T ≤ S := Submodule.span_le.mpr
    (by rintro _ ⟨i, rfl⟩; exact (v i).property)
  refine ⟨T, hfinT, hdimT, fun u hu => ?_⟩
  exact hS ⟨u.val, hle u.property⟩ (by
    intro hz
    exact hu (Subtype.ext (congrArg (fun v : S => (v : Sobolev Ω)) hz)))

/-- The strict min-max implication for the genuine complex spectral count. -/
theorem variationalLevel_lt_of_lt_count {Ω : Opens (Point d)}
    {E : ℝ} (hE : 0 < E) {j : ℕ} (hj : (j : ℕ∞) < count Ω E) :
    variationalLevel Ω j < ENNReal.ofReal E := by
  rw [count_eq_formIndex Ω hE] at hj
  obtain ⟨S, hfin, hdim, hS⟩ := exists_positive_subspace_of_lt_formIndex hj
  let : FiniteDimensional ℂ S := hfin
  exact variationalLevel_lt_of_positive_subspace hE S hdim hS

/-- The inverse Weyl implication at a positive index. The strict
count for Lipschitz domains is established in MainTheorems. -/
theorem variationalLevel_lt_weylEnergy_of_lt_count {Ω : Opens (Point d)}
    {V : ℝ} (hV : 0 < V) {j : ℕ} (hj : 0 < j)
    (hcount : (j : ℕ∞) < count Ω (weylEnergy d V j)) :
    variationalLevel Ω j < ENNReal.ofReal (weylEnergy d V j) :=
  variationalLevel_lt_of_lt_count (weylEnergy_pos d hV hj) hcount

end HighDimensionalNeumannPolya.ComplexNeumann

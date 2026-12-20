module

public import HighDimensionalNeumannPolya.TraceEigenbasis
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
Evaluation of the functional calculus on a full eigenbasis. This also
identifies its trace with a scalar sum whenever the test vanishes near zero.
-/

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContinuousFunctionalCalculus Topology

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cfcHom_apply_eigenvector {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {u : H} {r : ℝ} (he : A u = (r : ℂ) • u) (hr : (r : ℂ) ∈ spectrum ℂ A)
    (f : C(spectrum ℂ A, ℂ)) :
    cfcHom hA.isStarNormal f u = f ⟨(r : ℂ), hr⟩ • u := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const z =>
    change cfcHom hA.isStarNormal (algebraMap ℂ C(spectrum ℂ A, ℂ) z) u = z • u
    rw [AlgHomClass.commutes]
    rfl
  | id =>
    rw [cfcHom_id]
    exact he
  | star_id =>
    rw [map_star, cfcHom_id, hA.star_eq]
    change A u = (star (r : ℂ)) • u
    rw [Complex.star_def, Complex.conj_ofReal, he]
  | add f g hf hg =>
    rw [map_add, add_apply, hf, hg, ContinuousMap.add_apply, add_smul]
  | mul f g hf hg =>
    rw [map_mul, mul_apply_eq_comp, hg, map_smul, hf, ContinuousMap.mul_apply,
      mul_smul, smul_comm]
  | frequently f hf =>
    let S := {g : C(spectrum ℂ A, ℂ) |
      cfcHom hA.isStarNormal g u = g ⟨(r : ℂ), hr⟩ • u}
    have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
    exact hS.mem_of_frequently_of_tendsto hf tendsto_id

theorem cfc_apply_eigenvector {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {u : H} {r : ℝ} (he : A u = (r : ℂ) • u) (hu : u ≠ 0)
    {f : ℂ → ℂ} (hf : Continuous f) : cfc f A u = f r • u := by
  have hr : (r : ℂ) ∈ spectrum ℂ A := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.toLinearMap (r : ℂ) u from
        ⟨Module.End.mem_eigenspace_iff.mpr he, hu⟩)).mem_spectrum
  rw [cfc_apply f A hA.isStarNormal hf.continuousOn]
  exact cfcHom_apply_eigenvector hA he hr _

theorem IsTraceClass.cfc_of_zero_nhds {A : H →L[ℂ] H} (hc : IsTraceClass A)
    (hA : IsSelfAdjoint A) {f : ℂ → ℂ} (hf : Continuous f)
    (hf₀ : ∀ᶠ z in 𝓝 0, f z = 0) : IsTraceClass (cfc f A) := by
  let g := fun z => f z / z
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      have he : g =ᶠ[𝓝 0] (fun _ => 0) :=
        hf₀.mono fun z h => by simp only [g, h, zero_div]
      exact continuousAt_const.congr he.symm
    exact hf.continuousAt.div continuousAt_id hz
  have heq : f = fun z => g z * id z := by
    funext z
    by_cases hz : z = 0
    · subst z
      simp only [id_eq, mul_zero, hf₀.self_of_nhds]
    · exact (div_mul_cancel₀ (f z) hz).symm
  have hmul : cfc f A = cfc g A * A := by
    rw [heq, cfc_mul g id A hg.continuousOn continuous_id.continuousOn,
      cfc_id ℂ A hA.isStarNormal]
  rw [hmul]
  exact hc.comp_left _

namespace TraceEigenbasis

variable {A : H →L[ℂ] H} (e : TraceEigenbasis A)

theorem hasSum_cfc (hA : IsSelfAdjoint A) {f : ℝ → ℝ} (hf : Continuous f)
    (ht : IsTraceClass (cfc (fun z : ℂ => (f z.re : ℂ)) A)) :
    HasSum (fun i => f (e.val i)) (operatorTrace (cfc (fun z : ℂ => (f z.re : ℂ)) A)).re := by
  have h := hasSum_realDiagonal ht e.b
  refine h.congr_fun fun i => ?_
  rw [realDiagonal, cfc_apply_eigenvector (f := fun z : ℂ => (f z.re : ℂ)) hA (e.eigen i) (e.b.orthonormal.ne_zero i)
    (Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re)),
    inner_smul_right, inner_self_eq_norm_sq_to_K, e.norm_eq_one]
  simp

end TraceEigenbasis

end HighDimensionalNeumannPolya

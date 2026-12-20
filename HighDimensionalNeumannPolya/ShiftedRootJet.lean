module

public import HighDimensionalNeumannPolya.SmoothMomentWindow
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Derivatives of a smooth function evaluated at a translated square root.
Writing the derivatives in terms of the reciprocal radius puts all
parameters in a fixed compact set, even for arbitrarily large shifts.
-/

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace HighDimensionalNeumannPolya

def shiftedRootTest (G : ℝ → ℝ) (l h y : ℝ) := G (Real.sqrt (y/l) - h)

def shiftedRootCoordinates (l h y : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (y/l) - h, (Real.sqrt (y/l))⁻¹, l⁻¹)

def shiftedRootVelocity (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.2.2*z.2.1 / 2, -(z.2.2*z.2.1 / 2)*z.2.1^2, 0)

theorem shiftedRootCoordinates_hasDerivAt {l y : ℝ} (hl : 0 < l) (hy : 0 < y) (h : ℝ) :
    HasDerivAt (shiftedRootCoordinates l h)
      (shiftedRootVelocity (shiftedRootCoordinates l h y)) y := by
  have hpos := div_pos hy hl
  have hs := ((hasDerivAt_id' y).div_const l).sqrt hpos.ne'
  have hi := hs.inv (Real.sqrt_pos.mpr hpos).ne'
  have hv : shiftedRootVelocity (shiftedRootCoordinates l h y) =
      (1/l/(2*Real.sqrt (y/l)), -(1/l/(2*Real.sqrt (y/l))) / Real.sqrt (y/l)^2, (0 : ℝ)) := by
    dsimp only [shiftedRootVelocity, shiftedRootCoordinates]
    have hr := Real.sqrt_pos.mpr hpos
    ext <;> dsimp only <;> field_simp
  rw [hv]
  exact HasDerivAt.prodMk (hs.sub_const h) (HasDerivAt.prodMk hi (hasDerivAt_const y l⁻¹))

theorem shiftedRootTest_jet {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (k : ℕ) :
    ∃ F : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ l h y : ℝ, 0 < l → 0 < y →
      iteratedDeriv k (shiftedRootTest G l h) y = F (shiftedRootCoordinates l h y) := by
  induction k with
  | zero =>
    exact ⟨fun z => G z.1, hG.comp contDiff_fst, fun _ _ _ _ _ => by rw [iteratedDeriv_zero]; rfl⟩
  | succ k ih =>
    obtain ⟨F, hf, he⟩ := ih
    have hv : ContDiff ℝ ∞ shiftedRootVelocity := by
      unfold shiftedRootVelocity
      fun_prop
    refine ⟨fun z => fderiv ℝ F z (shiftedRootVelocity z),
      (hf.fderiv_right (by simp)).clm_apply hv, ?_⟩
    intro l h y hl hy
    have hn : iteratedDeriv k (shiftedRootTest G l h) =ᶠ[𝓝 y] F ∘ shiftedRootCoordinates l h :=
      (eventually_gt_nhds hy).mono (fun x hx => he l h x hl hx)
    rw [iteratedDeriv_succ, hn.deriv_eq]
    exact (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt y
      (shiftedRootCoordinates_hasDerivAt hl hy h)).deriv

end HighDimensionalNeumannPolya

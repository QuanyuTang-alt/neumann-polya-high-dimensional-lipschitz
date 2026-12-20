module

public import HighDimensionalNeumannPolya.EdgeProfiles
public import HighDimensionalNeumannPolya.L2Multiplier
public import HighDimensionalNeumannPolya.ShellProfiles

/-!
Actual bounded multiplication by a shell profile on whole-space L².
Polynomial growth of a positive-edge profile is harmless because the
positive shell has compact support in frequency.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def shellProfileBound (C : ℝ) (M d : ℕ) (t : ℝ) : ℝ :=
  C * (1 + max ((d : ℝ) / 2 + t) 0) ^ M * Real.sqrt (max ((d : ℝ) / 2 + t) 0)

theorem shellX_le_energy (t : ℝ) (ξ : Point d) :
    shellX d t ξ ≤ (d : ℝ) / 2 + t := by
  unfold shellX
  nlinarith only [sq_nonneg ‖ComplexNeumann.physicalMomentum ξ‖]

theorem HasEdgeBounds.norm_shell_le {f : ℝ → ℝ} {C : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (t : ℝ) (ξ : Point d) :
    ‖f (shellX d t ξ)‖ ≤ shellProfileBound C M d t := by
  have hmax : 0 ≤ max ((d : ℝ) / 2 + t) 0 := le_max_right _ _
  have hC := h.constant_nonneg
  have hbound : 0 ≤ shellProfileBound C M d t := by
    unfold shellProfileBound
    positivity
  by_cases hx : 0 < shellX d t ξ
  · have hs : shellX d t ξ ≤ max ((d : ℝ) / 2 + t) 0 :=
      (shellX_le_energy t ξ).trans (le_max_left _ _)
    have hp := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ 1 + shellX d t ξ)
      (by linarith only [hs] : 1 + shellX d t ξ ≤ 1 + max ((d : ℝ) / 2 + t) 0) M
    have hr := Real.sqrt_le_sqrt hs
    exact (h.size _ hx).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hp hC) hr (Real.sqrt_nonneg _)
      (mul_nonneg hC (by positivity)))
  · rw [h.zero _ (le_of_not_gt hx), norm_zero]
    exact hbound

def shellProfileSymbol (f : ℝ → ℝ) (C : ℝ) (M : ℕ)
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) : BoundedSymbol (Point d) where
  symbol := fun ξ => (f (shellX d t ξ) : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp
    (hf.comp (continuous_shellX d t).measurable)
  bound := ⟨shellProfileBound C M d t, by
    have hC := h.constant_nonneg
    have hm : 0 ≤ max ((d : ℝ) / 2 + t) 0 := le_max_right _ _
    unfold shellProfileBound
    positivity⟩
  norm_le ξ := by
    rw [Complex.norm_real]
    exact h.norm_shell_le t ξ

def shellProfileMultiplier (f : ℝ → ℝ) (C : ℝ) (M : ℕ)
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  (shellProfileSymbol f C M h hf t).operator volume

theorem shellProfileMultiplier_coeFn (f : ℝ → ℝ) (C : ℝ) (M : ℕ)
    (h : HasEdgeBounds f C M) (hf : Measurable f) (t : ℝ) (u : FreeL2 d) :
    shellProfileMultiplier f C M h hf t u =ᵐ[volume]
      fun ξ => (f (shellX d t ξ) : ℂ) * u ξ :=
  (shellProfileSymbol f C M h hf t).operator_coeFn volume u

theorem shellProfileMultiplier_sub {f g : ℝ → ℝ} {C D : ℝ} {M : ℕ}
    (h : HasEdgeBounds f C M) (k : HasEdgeBounds g D M)
    (hf : Measurable f) (hg : Measurable g) (t : ℝ) :
    shellProfileMultiplier (d := d) (fun x => f x - g x) (C + D) M (h.sub k) (hf.sub hg) t =
      shellProfileMultiplier f C M h hf t - shellProfileMultiplier g D M k hg t := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [shellProfileMultiplier_coeFn _ _ _ (h.sub k) (hf.sub hg) t u,
    shellProfileMultiplier_coeFn f C M h hf t u,
    shellProfileMultiplier_coeFn g D M k hg t u,
    Lp.coeFn_sub (shellProfileMultiplier f C M h hf t u)
      (shellProfileMultiplier g D M k hg t u)] with ξ hd hf' hg' hs
  change shellProfileMultiplier (fun x => f x - g x) (C + D) M (h.sub k) (hf.sub hg) t u ξ =
    (shellProfileMultiplier f C M h hf t u - shellProfileMultiplier g D M k hg t u) ξ
  rw [hd, hs]
  change ((f (shellX d t ξ) - g (shellX d t ξ) : ℝ) : ℂ) * u ξ =
    shellProfileMultiplier f C M h hf t u ξ - shellProfileMultiplier g D M k hg t u ξ
  rw [hf', hg', Complex.ofReal_sub, sub_mul]

end HighDimensionalNeumannPolya

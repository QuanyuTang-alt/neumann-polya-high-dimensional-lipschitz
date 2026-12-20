module

public import HighDimensionalNeumannPolya.ShellMultiplier

/-!
Exact operator identities for the five profiles of a single root.
The numerator is the actual multiplier `2 x k² - k⁴`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

theorem BoundedSymbol.operator_mul_commute (m n : BoundedSymbol (Point d)) :
    Commute (m.operator volume) (n.operator volume) := by
  change m.operator volume * n.operator volume = n.operator volume * m.operator volume
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [m.operator_coeFn volume (n.operator volume f),
    n.operator_coeFn volume f, n.operator_coeFn volume (m.operator volume f),
    m.operator_coeFn volume f] with ξ hmn hn hnm hm
  change m.operator volume (n.operator volume f) ξ = n.operator volume (m.operator volume f) ξ
  rw [hmn, hn, hnm, hm]
  ring

def edgeShellMultiplier {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) (b : EdgeKind) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  shellProfileMultiplier (edgeProfile k b) (edgeProfileConstant C b)
    (edgeProfileDegree b) (h.profiles b) (by
      cases b <;> unfold edgeProfile <;> fun_prop) t

theorem edgeShellMultiplier_coeFn {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) (b : EdgeKind)
    (f : FreeL2 d) :
    edgeShellMultiplier h hk t b f =ᵐ[volume]
      fun ξ => (edgeProfile k b (shellX d t ξ) : ℂ) * f ξ :=
  shellProfileMultiplier_coeFn _ _ _ _ _ t f

theorem edgeShellMultiplier_commute {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) (b c : EdgeKind) :
    Commute (edgeShellMultiplier (d := d) h hk t b) (edgeShellMultiplier h hk t c) :=
  BoundedSymbol.operator_mul_commute _ _

theorem edgeShellMultiplier_square {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    edgeShellMultiplier (d := d) h hk t .square =
      edgeShellMultiplier h hk t .root * edgeShellMultiplier h hk t .root := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [edgeShellMultiplier_coeFn h hk t .square f,
    edgeShellMultiplier_coeFn h hk t .root (edgeShellMultiplier h hk t .root f),
    edgeShellMultiplier_coeFn h hk t .root f] with ξ hh hkk hk'
  change edgeShellMultiplier h hk t .square f ξ =
    edgeShellMultiplier h hk t .root (edgeShellMultiplier h hk t .root f) ξ
  rw [hh, hkk, hk']
  simp only [edgeProfile, Complex.ofReal_mul]
  ring

theorem edgeShellMultiplier_defect {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    edgeShellMultiplier (d := d) h hk t .defect =
      edgeShellMultiplier h hk t .xroot -
        edgeShellMultiplier h hk t .square * edgeShellMultiplier h hk t .root := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [edgeShellMultiplier_coeFn h hk t .defect f,
    edgeShellMultiplier_coeFn h hk t .xroot f,
    edgeShellMultiplier_coeFn h hk t .square (edgeShellMultiplier h hk t .root f),
    edgeShellMultiplier_coeFn h hk t .root f,
    Lp.coeFn_sub (edgeShellMultiplier h hk t .xroot f)
      (edgeShellMultiplier h hk t .square (edgeShellMultiplier h hk t .root f))]
      with ξ hb hc hhk hk' hs
  change edgeShellMultiplier h hk t .defect f ξ =
    (edgeShellMultiplier h hk t .xroot f -
      edgeShellMultiplier h hk t .square (edgeShellMultiplier h hk t .root f)) ξ
  rw [hb, hs]
  change (edgeProfile k .defect (shellX d t ξ) : ℂ) * f ξ =
    edgeShellMultiplier h hk t .xroot f ξ -
      edgeShellMultiplier h hk t .square (edgeShellMultiplier h hk t .root f) ξ
  rw [hc, hhk, hk']
  simp only [edgeProfile, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

theorem edgeShellMultiplier_numerator {k : ℝ → ℝ} {C : ℝ}
    (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    edgeShellMultiplier (d := d) h hk t .numerator =
      edgeShellMultiplier h hk t .xroot * edgeShellMultiplier h hk t .root +
        edgeShellMultiplier h hk t .root * edgeShellMultiplier h hk t .xroot -
          edgeShellMultiplier h hk t .square * edgeShellMultiplier h hk t .square := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let K := edgeShellMultiplier (d := d) h hk t .root
  let X := edgeShellMultiplier (d := d) h hk t .xroot
  let H := edgeShellMultiplier (d := d) h hk t .square
  filter_upwards [edgeShellMultiplier_coeFn h hk t .numerator f,
    edgeShellMultiplier_coeFn h hk t .xroot (K f),
    edgeShellMultiplier_coeFn h hk t .root (X f),
    edgeShellMultiplier_coeFn h hk t .square (H f),
    edgeShellMultiplier_coeFn h hk t .root f,
    edgeShellMultiplier_coeFn h hk t .xroot f,
    edgeShellMultiplier_coeFn h hk t .square f,
    Lp.coeFn_sub (X (K f) + K (X f)) (H (H f)),
    Lp.coeFn_add (X (K f)) (K (X f))] with ξ hm hxk hkx hhh hk' hx hh hs ha
  change edgeShellMultiplier h hk t .numerator f ξ =
    (X (K f) + K (X f) - H (H f)) ξ
  rw [hm, hs]
  change (edgeProfile k .numerator (shellX d t ξ) : ℂ) * f ξ =
    (X (K f) + K (X f)) ξ - H (H f) ξ
  rw [ha]
  change (edgeProfile k .numerator (shellX d t ξ) : ℂ) * f ξ =
    edgeShellMultiplier h hk t .xroot (K f) ξ +
      edgeShellMultiplier h hk t .root (X f) ξ -
        edgeShellMultiplier h hk t .square (H f) ξ
  rw [hxk, hkx, hhh, hk', hx, hh]
  simp only [edgeProfile, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end HighDimensionalNeumannPolya

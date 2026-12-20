module

public import HighDimensionalNeumannPolya.GridBandPieces

/-! The full numerator has one directional charge, two products of
Hilbert–Schmidt norms, and a universal far-entry loss. -/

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
open GridSource

def lineHS (D : GridBand d ι H) (C : GridSource d) (f z : ι → ℝ) (q : PrimaryRotationFactor d) :=
  hilbertSchmidtNorm (gridBracket D.b (D.piece f z C.p) (primaryRotationFactorValue q ∘ D.y))

def endHS (D : GridBand d ι H) (C : GridSource d) (f : ι → ℝ) :=
  hilbertSchmidtNorm (gridBracket D.b (D.mat C.p) f)

def farPrice (d : ℕ) (R m : ℝ) := 6*d*(2*(R*(R*m))*m)

structure Endpoints (D : GridBand d ι H) (a c u v z : ι → ℝ) (R M : ℝ) : Prop where
  simple : D.Pair (a*u) (c*u) R M
  left : D.Pair (a*v) (c*u) R M
  right : D.Pair (a*u) (c*v) R M
  forward : D.Pair (a*u) (z*(c*u)) R M
  reverse : D.Pair (c*u) (z*(a*u)) R M

set_option maxHeartbeats 1000000 in
theorem Endpoints.split {a c u v z : ι → ℝ} (hp : D.Endpoints a c u v z R M)
    (H₀ : D.Bounds C g R m) (q : PrimaryRotationFactor d) :
    GridSplit D.b D.y g (gridBracket D.b (gridSandwich D.b a c (D.num C u v z))
      (primaryRotationFactorValue q ∘ D.y))
      (C.small g M q.1.1 + D.lineHS C (a*u) z q * D.endHS C (c*u) +
        D.lineHS C (c*u) z q * D.endHS C (a*u) + farPrice d R m)
      (C.totalTrace g R M) (totalHS d R m) := by
  have hr := H₀.radius
  have hm := H₀.hs
  obtain ⟨h₁,h₂,h₃⟩ := C.extraTrace_nonneg H₀.gap hr hp.simple.nonneg
  have hv : 0 ≤ (d:ℝ)*(4*(2*R*(2*R*(R*(R*m))))) := by positivity
  have hw : 0 ≤ (d:ℝ)*(4*(2*R*(R*(R*m)))) := by positivity
  have hu : 0 ≤ 2*(R*(R*m)) := by positivity
  have hD := (hp.simple.displacement_split H₀ q).mono le_rfl
    (show C.shiftTrace g R M ≤ C.extraTrace g R M by unfold extraTrace; linarith only [h₂,h₃])
    (show _ ≤ extraHS d R (R*(R*m)) by unfold extraHS; linarith only [hw,hu])
  have hG := (hp.simple.gradient_split H₀ q).mono le_rfl
    (show C.vectorTrace g R M ≤ C.extraTrace g R M by unfold extraTrace; linarith only [h₁,h₃])
    (show _ ≤ extraHS d R (R*(R*m)) by unfold extraHS; linarith only [hv,hu])
  have hQ := (hp.simple.scalar_split H₀ q).mono le_rfl
    (show 8*(C.price*M) ≤ C.extraTrace g R M by unfold extraTrace; linarith only [h₁,h₂])
    (show _ ≤ extraHS d R (R*(R*m)) by unfold extraHS; linarith only [hv,hw])
  have hh := gridNumerator_split (a:=a) (c:=c) (u:=u) (v:=v) (z:=z)
    (D.self_mat C.int_p C.p_real) H₀.gap H₀.p H₀.norm
    (hp.left.main_split H₀ q) (hp.right.main_split H₀ q)
    (hp.forward.main_split H₀ q) (hp.reverse.main_split H₀ q)
    le_rfl le_rfl hD hG hQ
  refine hh.mono (le_of_eq ?_) le_rfl le_rfl
  unfold gridNumeratorCharge small farPrice lineHS endHS piece
  ring

end GridBand
end HighDimensionalNeumannPolya

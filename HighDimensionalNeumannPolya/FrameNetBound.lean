module

public import HighDimensionalNeumannPolya.AngularBalance
public import HighDimensionalNeumannPolya.GridDeviation
public import HighDimensionalNeumannPolya.UniformGridTests

/-! The comparison remainder has an integrable majorant independent
of the time and threshold, with arbitrarily small relative mean. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}
open Filter
open scoped Topology
variable {ε : ℝ≥0} {t l : ℝ} {A : Set (Point d)}
  {R : ℕ → Quadrature A}
variable {a δ T : ℝ}
open scoped ContDiff
open AngularCountRow
variable {L η : ℝ}

namespace GridSource
variable (C : GridSource d)

theorem surface_mass (hp : 0 < volume (C.Ω : Set (Point d))) :
    C.S * unitWeyl d = C.mass := by
  unfold S mass relativeHeatMass unitWeyl
  rw [surfaceVolume_eq _ _ hp,mul_right_comm]

theorem rotate_mass (U : OrthogonalFrame d) : (C.rotate U).mass = C.mass :=
  relativeHeatMass_orthogonalDomain (frameIsometry U).symm C.Ω C.fin (C.rotate U).fin

theorem rotate_pos (hp : 0 < volume (C.Ω : Set (Point d))) (U : OrthogonalFrame d) :
    0 < volume ((C.rotate U).Ω : Set (Point d)) := by
  exact hp.trans_eq (orthogonalDomain_volume (frameIsometry U).symm C.Ω).symm

end GridSource

theorem AngularRange.net (b : AngularRange ε a δ T) (hL : 0 ≤ L) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ C : GridSource d, C.L = L →
    0 < volume (C.Ω : Set (Point d)) → 0 < C.S →
    ∃ G : OrthogonalFrame d → ℝ, Integrable G (frameAverage d) ∧
      (∫ U, G U ∂frameAverage d) ≤ η*C.mass ∧
      ∀ (U : OrthogonalFrame d) (t : ℝ) (ht : δ ≤ t), t ≤ T →
      ∀ l : ℝ, 1/2 ≤ l → l < 2 →
      |(C.rotate U).net ε b.root (b.bottom.trans_le ht) l| ≤ G U := by
  obtain ⟨P,hP⟩ := uniform_integralTests b.small b.root b.top L
  have hd (s : ℝ) : ∀ᶠ d : ℕ in atTop, s ≤ (d:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)
  filter_upwards [hP,P.eventual_deviation b.positive b.bottom hL hη,hd (4/a),hd T,
    eventually_ge_atTop 1] with d hp hq hda hdT hd₀
  obtain ⟨hr,hK,g,z,hs,hG⟩ := hq
  intro C he hvol hS
  have hg := hG C he hvol (unitWeyl d) (unitWeyl_pos hd₀).le
  rw [C.surface_mass hvol] at hg
  refine ⟨_,P.deviation_int C ε δ (unitWeyl d) g z,hg,?_⟩
  intro U t ht htT l hl hl'
  rw [GridSource.net_eq _ b.positive _ _ (by linarith only [hl])]
  have hv : GridWindow d ε a δ t l :=
    ⟨b.positive,b.small,b.root,b.upper,hda,b.bottom,ht,htT.trans hdT,hl,hl'.le⟩
  exact (hp C he hvol hS U t (b.bottom.le.trans ht) htT).compare hs hK hr hv hl'

end HighDimensionalNeumannPolya

module

public import HighDimensionalNeumannPolya.SmoothMarkedRadialProfiles

/-!
Explicit dimension-independent controls for smooth small radial marks.
All small factors are outside the scalar constants. No bound chosen by
compactness for the dimension-dependent marked profile is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem radialCommutatorHeatConstant_scale (η b D : ℝ≥0) (T : ℝ) :
    radialCommutatorHeatConstant (η * b) (η * D) T =
      (η : ℝ) ^ 2 * radialCommutatorHeatConstant b D T := by
  unfold radialCommutatorHeatConstant supportedPolynomialMassBound
  simp only [NNReal.coe_mul]
  ring

namespace CompactRadialProfile

def markedValueControl (u : CompactRadialProfile) (b : ℝ≥0) : ℝ≥0 := b * u.bound

def markedDerivativeControl (u : CompactRadialProfile) (b K : ℝ≥0) : ℝ≥0 :=
  b * u.derivativeBound + K * u.bound

def markedCommutatorControl (u : CompactRadialProfile) (b K : ℝ≥0) (T : ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (radialCommutatorHeatConstant (u.markedValueControl b)
    (u.markedDerivativeControl b K) T), Real.sqrt_nonneg _⟩

variable {d : ℕ}

def explicitlyMarkedSymbol (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (η b : ℝ≥0)
    (hb : ∀ s, |g s| ≤ (η : ℝ) * b) (v : ℝ) : BoundedSymbol (Point d) :=
  radialWeightSymbol (u.markedBy g hg v).profile
    (u.markedBy g hg v).smooth.continuous.measurable (η * u.markedValueControl b)
    (fun s => by
      simpa only [markedValueControl, NNReal.coe_mul, mul_assoc] using
        u.markedBy_abs_le g hg hb v s) v

theorem explicitlyMarkedSymbol_eq (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (η b : ℝ≥0)
    (hb : ∀ s, |g s| ≤ (η : ℝ) * b) (v : ℝ) (ξ : Point d) :
    (u.explicitlyMarkedSymbol g hg η b hb v).symbol ξ =
      (g (shellX d 0 ξ) : ℂ) * (u.symbol v).symbol ξ := by
  exact u.markedBy_symbol g hg v ξ

theorem explicitlyMarkedSymbol_operator (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (η b : ℝ≥0)
    (hb : ∀ s, |g s| ≤ (η : ℝ) * b) (v : ℝ) :
    (u.explicitlyMarkedSymbol (d := d) g hg η b hb v).operator volume =
      ((u.markedBy g hg v).symbol v).operator volume :=
  BoundedSymbol.operator_eq_of_symbol_eq _ volume _ (fun _ => rfl)

theorem explicitlyMarkedSymbol_commutator_heat_le (u : CompactRadialProfile)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (η b K : ℝ≥0)
    (hb : ∀ s, |g s| ≤ (η : ℝ) * b) (hK : LipschitzWith (η * K) g)
    {v t T : ℝ} (hu : v + u.radius ≤ t) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    hilbertSchmidtSq (positionCommutator Ω (u.explicitlyMarkedSymbol g hg η b hb v)) ≤
      ENNReal.ofReal ((η : ℝ) ^ 2 * (u.markedCommutatorControl b K T : ℝ) ^ 2 *
        relativeHeatMass Ω hfinite) := by
  have hD : ∀ s, |deriv (u.markedBy g hg v).profile s| ≤
      η * u.markedDerivativeControl b K := by
    intro s
    have he := u.markedBy_deriv_le g hg hK hb v s
    simpa only [markedDerivativeControl, NNReal.coe_mul, NNReal.coe_add, mul_add,
      mul_assoc] using he
  have hs : ∀ s, |(u.markedBy g hg v).profile s| ≤ η * u.markedValueControl b := by
    intro s
    simpa only [markedValueControl, NNReal.coe_mul, mul_assoc] using
      u.markedBy_abs_le g hg hb v s
  have h := radialWeightSymbol_commutator_heat_le Ω hfinite hpos hd
    ((u.markedBy g hg v).smooth.of_le (by norm_num))
      (η * u.markedValueControl b) (η * u.markedDerivativeControl b K) hs hD
        (u.markedBy_zero_below g hg v) hu ht htT hp
  rw [radialCommutatorHeatConstant_scale] at h
  have he : (u.markedCommutatorControl b K T : ℝ) ^ 2 =
      radialCommutatorHeatConstant (u.markedValueControl b)
        (u.markedDerivativeControl b K) T :=
    Real.sq_sqrt (radialCommutatorHeatConstant_nonneg _ _ _)
  rw [he]
  exact h

def explicitlyMarkedLetter (u : CompactRadialProfile) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (η b K : ℝ≥0)
    (hb : ∀ s, |g s| ≤ (η : ℝ) * b) (T v : ℝ) : ProjectionLetter (FreeL2 d) :=
  symbolProjectionLetter (u.explicitlyMarkedSymbol g hg η b hb v)
    (η * u.markedCommutatorControl b K T)

theorem explicitlyMarkedLetter_controlled (u : CompactRadialProfile)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (η b K : ℝ≥0)
    (hb : ∀ s, |g s| ≤ (η : ℝ) * b) (hK : LipschitzWith (η * K) g)
    {v t T : ℝ} (hu : v + u.radius ≤ t) (ht : 0 ≤ t) (htT : t ≤ T)
    (hp : 2 * |t| ≤ (d : ℝ) / 2) :
    ProjectionLetterControlled (positionProjection Ω) (relativeHeatMass Ω hfinite)
      (u.explicitlyMarkedLetter g hg η b K hb T v) := by
  apply symbolProjectionLetter_controlled Ω (relativeHeatMass_nonneg Ω hfinite hpos hd)
  simpa only [NNReal.coe_mul, mul_pow, mul_assoc] using
    u.explicitlyMarkedSymbol_commutator_heat_le Ω hfinite hpos hd g hg η b K hb hK
      hu ht htT hp

end CompactRadialProfile

end HighDimensionalNeumannPolya

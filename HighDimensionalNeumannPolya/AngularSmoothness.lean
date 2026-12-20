module

public import HighDimensionalNeumannPolya.RadialAngularVariation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Smoothness of the actual source angular profiles and their spherical
means. The spherical measure is pushed to its genuine compact support
in Euclidean space before applying differentiation under integration.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ} {n : ℕ∞}

theorem contDiff_regularization (ε : ℝ≥0) :
    ContDiff ℝ n (regularization (d := d) ε) := by
  unfold regularization
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  have hi : ContDiff ℝ n (fun ξ : Point d => physicalMomentum ξ i) := by
    change ContDiff ℝ n (fun ξ : Point d =>
      (2 * Real.pi) * EuclideanSpace.proj (𝕜 := ℝ) i ξ)
    exact contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) i : Point d →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul ((contDiff_const.add (hi.pow 2)).sqrt (fun ξ => by positivity))

theorem contDiff_momentumToFrequency :
    ContDiff ℝ n (momentumToFrequency (d := d)) := by
  unfold momentumToFrequency
  fun_prop

theorem contDiff_angularParameters (ε : ℝ≥0) (r : Point d) :
    ContDiff ℝ n (angularParameters ε r) :=
  ((contDiff_regularization ε).comp contDiff_momentumToFrequency).prodMk
    (contDiff_id.inner ℝ contDiff_const)

theorem contDiff_angularProfile (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ n a) : ContDiff ℝ n (angularProfile ε r a) :=
  ha.comp (contDiff_angularParameters ε r)

theorem sphereAverage_map_restrict :
    ((sphereAverage d).map (Subtype.val : UnitSphere d → Point d)).restrict
        (sphere (0 : Point d) 1) =
      (sphereAverage d).map (Subtype.val : UnitSphere d → Point d) := by
  rw [Measure.restrict_map measurable_subtype_coe
    (isClosed_sphere : IsClosed (sphere (0 : Point d) 1)).measurableSet]
  have heq : (Subtype.val : UnitSphere d → Point d) ⁻¹' sphere (0 : Point d) 1 = univ := by
    ext θ
    simp only [mem_preimage, mem_univ, iff_true]
    exact θ.property
  rw [heq, Measure.restrict_univ]

theorem sphereAngularMean_eq_ambient (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ}
    (ha : Continuous a) (ρ : ℝ) :
    sphereAngularMean ε r a ρ =
      ∫ y in sphere (0 : Point d) 1, angularProfile ε r a (ρ • y)
        ∂(sphereAverage d).map (Subtype.val : UnitSphere d → Point d) := by
  rw [sphereAverage_map_restrict, integral_map
    continuous_subtype_val.measurable.aemeasurable
    (show AEStronglyMeasurable (fun y : Point d => angularProfile ε r a (ρ • y)) _
      from ((continuous_angularProfile ε r ha).comp
        (continuous_id.const_smul ρ)).aestronglyMeasurable)]
  exact rfl

theorem contDiff_sphereAngularMean (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (sphereAngularMean ε r a) := by
  have hF : ContDiff ℝ n (fun z : ℝ × Point d =>
      angularProfile ε r a (z.1 • z.2)) :=
    (contDiff_angularProfile ε r ha).comp (contDiff_fst.smul contDiff_snd)
  have h := hF.parametric_integral
    (μ := (sphereAverage d).map (Subtype.val : UnitSphere d → Point d))
    (f := fun ρ y => angularProfile ε r a (ρ • y))
    (isCompact_sphere (0 : Point d) 1) (Subset.refl _)
    (measure_ne_top _ _)
  convert h using 1
  funext ρ
  exact sphereAngularMean_eq_ambient ε r ha.continuous ρ

theorem contDiffOn_radialAngularMean (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ n a) :
    ContDiffOn ℝ n (radialAngularMean ε r a) (Iio ((d : ℝ) / 2)) := by
  have hsqrt : ContDiffOn ℝ n (fun s : ℝ => Real.sqrt ((d : ℝ) / 2 - s))
      (Iio ((d : ℝ) / 2)) :=
    (contDiff_const.sub contDiff_id).contDiffOn.sqrt (fun s hs => (sub_pos.mpr hs).ne')
  exact (contDiff_sphereAngularMean ε r ha).comp_contDiffOn hsqrt

theorem differentiableAt_radialAngularMean (ε : ℝ≥0) (r : Point d) {a : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) {s : ℝ} (hs : s < (d : ℝ) / 2) :
    DifferentiableAt ℝ (radialAngularMean ε r a) s :=
  ((contDiffOn_radialAngularMean ε r ha) s hs).contDiffAt
    (Iio_mem_nhds hs) |>.differentiableAt (by norm_num)

end HighDimensionalNeumannPolya

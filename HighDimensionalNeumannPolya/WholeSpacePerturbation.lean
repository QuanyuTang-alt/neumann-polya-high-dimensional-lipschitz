module

public import HighDimensionalNeumannPolya.ShellProfileAlgebra
public import HighDimensionalNeumannPolya.ProjectionChannel
public import HighDimensionalNeumannPolya.ShellDoubleHeat

/-!
The manuscript's whole-space numerator and its exact perturbation
decomposition for both position channels. Commutators are written in
the project's convention `[multiplier, projection]`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem projection_numerator_decomposition {A : Type*} [Ring A]
    (R K C H L : A) (hR : R * R = R) (hH : H = K * K) :
    C * R * K + K * R * C - K * R * H * R * K + L -
        (C * K + K * C - H * H) * R =
      -(C - H * K) * (K * R - R * K) - K * (C * R - R * C) +
        K * (H * R - R * H) * R * K + L := by
  have hRRK : R * (R * K) = R * K := by rw [← mul_assoc, hR]
  rw [hH]
  simp only [mul_sub, sub_mul, add_mul, neg_mul, mul_assoc, hRRK]
  noncomm_ring

variable {d : ℕ}

def channelRootDoubleCommutator (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  match b with
  | .inside => weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t
  | .outside => -weightedShellDoubleCommutator Ω (shellProfileSymbol k C 0 h hk t) t

def wholeSpaceNumerator (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let R := channelProjection Ω b
  let K := edgeShellMultiplier h hk t .root
  let X := edgeShellMultiplier h hk t .xroot
  let H := edgeShellMultiplier h hk t .square
  X * R * K + K * R * X - K * R * H * R * K +
    channelRootDoubleCommutator Ω b h hk t

def wholeSpacePerturbation (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  wholeSpaceNumerator Ω b h hk t -
    edgeShellMultiplier h hk t .numerator * channelProjection Ω b

theorem wholeSpacePerturbation_decomposition (Ω : Opens (Point d)) (b : PositionChannel)
    {k : ℝ → ℝ} {C : ℝ} (h : HasEdgeBounds k C 0) (hk : Measurable k) (t : ℝ) :
    wholeSpacePerturbation Ω b h hk t =
      -edgeShellMultiplier h hk t .defect *
          channelCommutator Ω b (shellProfileSymbol k C 0 h hk t) -
        edgeShellMultiplier h hk t .root *
          channelCommutator Ω b (shellProfileSymbol (edgeProfile k .xroot)
            (edgeProfileConstant C .xroot) (edgeProfileDegree .xroot)
              (h.profiles .xroot) (by unfold edgeProfile; fun_prop) t) +
        edgeShellMultiplier h hk t .root *
          channelCommutator Ω b (shellProfileSymbol (edgeProfile k .square)
            (edgeProfileConstant C .square) (edgeProfileDegree .square)
              (h.profiles .square) (by unfold edgeProfile; fun_prop) t) *
                channelProjection Ω b * edgeShellMultiplier h hk t .root +
        channelRootDoubleCommutator Ω b h hk t := by
  rw [wholeSpacePerturbation, wholeSpaceNumerator, edgeShellMultiplier_numerator,
    edgeShellMultiplier_defect]
  exact projection_numerator_decomposition _ _ _ _ _
    (channelProjection_idempotent Ω b) (edgeShellMultiplier_square h hk t)

end HighDimensionalNeumannPolya

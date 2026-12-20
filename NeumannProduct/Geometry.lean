module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
The Euclidean carrier used by the weak Sobolev construction.

Adapted from `NeumannProduct/Geometry.lean` in
`QuanyuTang/planar-neumann-dirichlet-comparison-palomar`,
revision `097db4d249e46d6dfff0b1c552243265660282be`, Apache-2.0.
The carrier is shared by the Sobolev and spectral constructions.
The local boundary condition is in NeumannProduct.LipschitzGeometry.
-/

@[expose] public noncomputable section

namespace NeumannProduct

/-- Real Euclidean space in arbitrary dimension. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

end NeumannProduct

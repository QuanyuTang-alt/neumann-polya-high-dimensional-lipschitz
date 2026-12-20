module

public import HighDimensionalNeumannPolya.PrimaryPairAverage

/-! Monotonicity and linearity in the two charges of a free pair. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya

variable {d : ℕ} {ε : ℝ≥0} {t b L g X Y X' Y' : ℝ}

theorem primaryCellFactor_pos (d : ℕ) (he : 0 < (ε:ℝ)) (ht : 0 < t) (q : ℕ) :
    0 < primaryCellFactor d ε t q := by
  have := cellDensityConstant_pos 24
  have := sliceWidth_pos d he
  have := gridStep_pos
  unfold primaryCellFactor
  positivity

theorem primaryPairCost_mono (he : 0 < (ε:ℝ)) (ht : 0 < t) (hb : 0 < b)
    (hl : 4 ≤ L) (hg : 0 < g) (hx : X ≤ X') (hy : Y ≤ Y') :
    primaryPairCost d ε t b L g X Y ≤ primaryPairCost d ε t b L g X' Y' := by
  have := gridScaleTotal_pos
  have := singleStripConstant_pos
  have := pairStripConstant_pos
  have := primaryCellFactor_pos d he ht 1
  have := primaryCellFactor_pos d he ht 2
  have := gridRowConstant_pos hl
  have := gridLinkConstant_pos hl hg
  unfold primaryPairCost
  gcongr

theorem primaryPairCost_add (d : ℕ) (ε : ℝ≥0) (t b L g X Y X' Y' : ℝ) :
    primaryPairCost d ε t b L g (X+X') (Y+Y') =
      primaryPairCost d ε t b L g X Y + primaryPairCost d ε t b L g X' Y' := by
  unfold primaryPairCost
  ring

theorem primaryPairCost_scale (d : ℕ) (ε : ℝ≥0) (t b L g X Y c : ℝ) :
    primaryPairCost d ε t b L g (c*X) (c*Y) = c * primaryPairCost d ε t b L g X Y := by
  unfold primaryPairCost
  ring

end HighDimensionalNeumannPolya

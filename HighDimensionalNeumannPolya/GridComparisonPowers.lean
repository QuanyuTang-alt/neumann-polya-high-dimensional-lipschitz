module

public import HighDimensionalNeumannPolya.GridCostFactors
public import HighDimensionalNeumannPolya.PowerCancellation
public import HighDimensionalNeumannPolya.GridTrialComparison

/-! A simultaneous choice of the rank and inverse cutoffs. Only the
squared Hilbert–Schmidt tail is charged a large positive power of d. -/

@[expose] public noncomputable section
open scoped NNReal
namespace HighDimensionalNeumannPolya
namespace GridCostRange
variable {d : ℕ} {ε : ℝ≥0} {q g t s x y E : ℝ}
  (h : GridCostRange d ε q)
include h

theorem pair_bound (ht : q ≤ t) (hg : 0 < g) (hi : g⁻¹ ≤ d)
    (hx : PowerCap d 201002 E x) (hy : PowerCap d 4000 E y) :
    PowerCap d 165000 E
      (primaryPairCost d ε t ((d:ℝ)^40000) (2*d) g x y) := by
  have h₁ := (((h.num 8).left (PowerCap.of_le h.two singleStripConstant_pos.le h.single)).left
    (h.cell ht (show 1 ≤ 2 by decide))).left h.rows
  have h₂ := (((h.num 64).left (PowerCap.of_le h.two pairStripConstant_pos.le h.pair)).left
    (h.cell ht (show 2 ≤ 2 by decide))).left (h.links hg hi)
  have h₃ := PowerCap.of_le h.two gridScaleTotal_pos.le h.scales
  have hl := h₁.middle hx (k:=40000) (p:=162000) (by decide)
  have hr := (h₂.left ((PowerCap.val h.two 40000).pow 4)).left hy
  exact (((h.num 2).pow 24).left (h₃.left (hl.add hr))).raise (by decide)

theorem link_bound (ht : q ≤ t) (hg : 0 < g) (hi : g⁻¹ ≤ d)
    (hs : PowerCap d 201001 E s) (hy : PowerCap d 4000 E y) :
    PowerCap d 190000 E
      (gridLinkCost d ε t ((d:ℝ)^40000) (2*d) g ((d:ℝ)^100) ((d:ℝ)^12000) s y) := by
  have hp := h.pair_bound ht hg hi ((h.num 12).left hs) hy
  have hl := ((h.num 2).left (PowerCap.val h.two 100)).middle (hs.add hs)
    (k:=12000) (p:=189200) (by decide)
  have hr := (((h.num 1).add (PowerCap.val h.two 12000)).pow 2).left hp
  exact ((h.num 4).left ((hl.add hl).add hr)).raise (by decide)

theorem compare_bound (ht : q ≤ t) (hg : 0 < g) (hi : g⁻¹ ≤ d)
    (hs : PowerCap d 201000 E s) (hy : PowerCap d 4000 E y) :
    PowerCap d 199999 E
      (gridComparisonCost d (Fintype.card (SignedSlot d)) ε t ((d:ℝ)^40000) (2*d) g
        ((d:ℝ)^100) ((d:ℝ)^12000) ((d:ℝ)^3000) s y) := by
  have hn : PowerCap d 3 1 (Fintype.card (SignedSlot d)) := by
    rw [signedSlots_card]
    push_cast
    exact ((h.num 2).left h.dim).add (h.num 1)
  have hl := ((h.num 2).left (PowerCap.val h.two 100)).middle hs
    (k:=3000) (p:=198200) (by decide)
  have ht' := (((hn.add (h.num 1)).left (PowerCap.val h.two 3000)).pow 2)
  have hv := h.link_bound ht hg hi (h.dim.left hs) hy
  exact (hl.add (ht'.left (hn.left (hn.left hv)))).raise (by decide)

end GridCostRange
end HighDimensionalNeumannPolya

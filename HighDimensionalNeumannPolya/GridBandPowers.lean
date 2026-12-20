module

public import HighDimensionalNeumannPolya.GridComparisonPowers
public import HighDimensionalNeumannPolya.GridSourceControl

/-! The same envelope is valid on every ordered pair of output rows. -/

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
variable {ε : ℝ≥0} {q w : ℝ}

theorem totalHS_cap (h : GridCostRange d ε q) (hm : 0 ≤ m) :
    PowerCap d 1300 m (totalHS d ((d:ℝ)^300) m) := by
  have hr := PowerCap.val h.two 300
  have hu := hr.left (hr.left (PowerCap.unit h.two hm))
  have h₂ := (h.num 2).left hr
  have h₁ := h.dim.left ((h.num 4).left (h₂.left (h₂.left hu)))
  have h₃ := h.dim.left ((h.num 4).left (h₂.left hu))
  have h₄ := (h₁.add h₃).add ((h.num 2).left hu)
  exact (((h.num 6).left ((h.num 2).left hu)).add ((h.num 5).left h₄)).raise (by decide)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem Coarse.totalTrace_cap (h₀ : D.Coarse C w) (h : GridCostRange d ε q)
    (hg : 0 < g) (hg' : g ≤ 1) (hi : g⁻¹ ≤ d) (hm : PowerCap d 3 w M) :
    PowerCap d 700 (C.S*w) (C.totalTrace g ((d:ℝ)^300) M) := by
  have hr := PowerCap.val h.two 300
  have ha := PowerCap.of_le h.two hg.le (hg'.trans h.dim.one_le)
  have hb := PowerCap.of_le h.two (inv_nonneg.mpr hg.le) hi
  have hk := PowerCap.of_le h.two rotationTraceConstant_nonneg h₀.rotation
  have hc := h.dim.mono (Real.sqrt_nonneg _)
    ((Real.sqrt_le_left (Nat.cast_nonneg d)).mpr (le_self_pow₀ h.dim.one_le (by decide)))
  have he := h₀.price.mul hm
  have hv := (hc.left h₀.price).mul hm
  have hx := (((((h.num 16).left h.dim).left ha).add ((h.num 32).left hb)).left
    (PowerCap.unit h.two C.S_nonneg)).mul hm
  have main := (h.num 4).left ((hk.left hx).add ((h.num 2).left he))
  have G := (h.num 12).left ha
  have shift := (G.left hx).add (G.left (G.left (h.dim.left he)))
  have X := (h.num 2).left hr
  have sh := ((h.num 8).left shift).add
    ((h.num 8).left (X.left (hx.add (X.left (h.dim.left he)))))
  have ve := ((h.num 8).left (G.left hv)).add ((h.num 8).left (X.left hv))
  have ex := (sh.add ve).add ((h.num 8).left he)
  exact (((h.num 18).left main).add ((h.num 5).left ex)).raise (by decide)

end GridBand
end HighDimensionalNeumannPolya

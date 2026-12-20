module

public import HighDimensionalNeumannPolya.GridEndpointBounds

/-! Dimension-dependent and directional costs of the sampled trial.
Only `small` will be weighted with the row-by-row count constants. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
namespace GridSource

variable {d : ℕ} (C : GridSource d) (g R M m : ℝ)

def lipschitz : ℝ := primaryRotationDerivativeBound
def axes := (16*d*g + 32*g⁻¹)*C.S
def angle (j : Fin d) := rotationTraceConstant * (axisPrice C.Ω C.fin g j * M)
def mainTrace := 4*(rotationTraceConstant * (C.axes g * M) + 2*(C.price*M))
def mainSmall (j : Fin d) := 3*C.angle g M j + 12*lipschitz*(4*g)*(C.price*M)
def shift := secondNearCost g (d*(C.price*M)) (C.axes g*M)
def shiftTrace := 8*C.shift g M + 8*(2*R*(C.axes g*M + 2*R*(d*(C.price*M))))
def vectorTrace := 8*(12*g*(Real.sqrt d*C.price*M)) + 8*(2*R*(Real.sqrt d*C.price*M))
def extraTrace := C.shiftTrace g R M + C.vectorTrace g R M + 8*(C.price*M)
def totalTrace := 18*C.mainTrace g M + 5*C.extraTrace g R M
def extraHS (d : ℕ) (R m : ℝ) := d*(4*(2*R*(2*R*m))) + d*(4*(2*R*m)) + 2*m
def totalHS (d : ℕ) (R m : ℝ) := 6*(2*(R*(R*m))) + 5*extraHS d R (R*(R*m))
def small (j : Fin d) :=
  6*C.mainSmall g M j + 12*lipschitz*g*C.shift g M +
    2*(12*lipschitz*g*(12*g*(Real.sqrt d*C.price*M)) + 12*lipschitz*g*(C.price*M))

theorem lipschitz_nonneg : 0 ≤ lipschitz := NNReal.coe_nonneg _

variable {g R M m}

theorem axes_nonneg (hg : 0 < g) : 0 ≤ C.axes g :=
  mul_nonneg (by positivity) C.S_nonneg

theorem axis_nonneg (hg : 0 < g) (i : Fin d) : 0 ≤ axisPrice C.Ω C.fin g i := by
  have := surfaceVolume_nonneg C.Ω C.fin
  have := axisEnergy_nonneg C.Ω C.fin i
  unfold axisPrice
  positivity

theorem axis_le_axes (hg : 0 < g) (j : Fin d) : axisPrice C.Ω C.fin g j ≤ C.axes g :=
  (Finset.single_le_sum (fun i _ => C.axis_nonneg hg i) (Finset.mem_univ j)).trans
    (axisPrice_sum C.Ω C.fin hg)

theorem extraTrace_nonneg (hg : 0 < g) (hr : 0 ≤ R) (hm : 0 ≤ M) :
    0 ≤ C.shiftTrace g R M ∧ 0 ≤ C.vectorTrace g R M ∧ 0 ≤ 8*(C.price*M) := by
  have := C.axes_nonneg hg
  have := C.price_nonneg
  unfold shiftTrace shift secondNearCost vectorTrace
  exact ⟨by positivity,by positivity,by positivity⟩

theorem totalHS_nonneg (d : ℕ) (hr : 0 ≤ R) (hm : 0 ≤ m) :
    0 ≤ totalHS d R m := by
  unfold totalHS extraHS
  positivity

end GridSource
end HighDimensionalNeumannPolya

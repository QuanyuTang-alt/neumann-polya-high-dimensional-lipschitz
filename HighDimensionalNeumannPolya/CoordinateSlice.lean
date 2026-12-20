module

public import HighDimensionalNeumannPolya.FrozenShiftAverage
public import HighDimensionalNeumannPolya.CoordinateInjection
public import HighDimensionalNeumannPolya.PrimaryTranslation

/-! A single primary law works for all coordinate directions. For
each estimate one may change to a different 24-dimensional slice. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped NNReal
namespace HighDimensionalNeumannPolya
open ComplexNeumann
open NeumannProduct (Point)

variable {d : ℕ} {ε : ℝ≥0} {t eig : ℝ}

def coordinateSlice (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) ≤ 1) (ht : 0 < t)
    (heig : 1/2 ≤ eig) (e : Fin 24 ↪ Fin d) {r : Point d}
    (hr : ∀ i, |r i| ≤ primaryWidths d ε i) : ParameterSlice d 24 where
  ε := ε
  t := t
  eig := eig
  δ := sliceWidth d ε
  r := r
  ζ := noiseEmbedding e
  ht := ht
  heig := heig
  hδ := sliceWidth_pos d hε
  hδ' := sliceWidth_le d hε'
  box x hx i := by
    have h := (noiseEmbedding_le e (sliceWidth_pos d hε)
      (fun j => (hx j).le) i).trans (sliceWidth_small ε i)
    have ha := (abs_add_le (r i) _).trans (add_le_add (hr i) h)
    unfold primaryWidths baseWidth at ha
    exact ha.trans (by linarith only [mul_pos hε (decayWeight_pos i.val)])

theorem primary_average_via_slice (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) ≤ 1)
    (ht : 0 < t) (heig : 1/2 ≤ eig) (e : Fin 24 ↪ Fin d)
    {f : Point d → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    {M : ℝ} (hm : ∀ x, f x ≤ M) {B : ℝ}
    (hb : ∀ (r : Point d) (hr : ∀ i, |r i| ≤ primaryWidths d ε i),
      let s := coordinateSlice hε hε' ht heig e hr
      (∫ x, f (s.shift x) ∂s.law) ≤ B) :
    (∫ r, f r ∂primaryLaw d ε) ≤ 2^24 * B := by
  let I := Finset.univ.image e
  have hi : I.card = 24 := by
    rw [show I = _ from rfl, Finset.card_image_of_injective _ e.injective,
      Finset.card_univ, Fintype.card_fin]
  let μ := frozenProductLaw (fun _ : Fin 24 => sliceWidth d ε)
  have hδ := sliceWidth_pos d hε
  let : IsProbabilityMeasure μ := frozenProduct_probability (fun _ => hδ)
  have hx : ∀ᵐ x ∂μ, ∀ i : Fin d, |noiseEmbedding e x i| ≤ primaryWidths d ε i / 8 := by
    filter_upwards [frozenProduct_ae (fun _ : Fin 24 => hδ)] with x h i
    exact (noiseEmbedding_le e hδ (fun j => (h j).trans (half_le_self hδ.le)) i).trans
      (sliceWidth_small ε i)
  rw [show (2:ℝ)^24 = 2^I.card by rw [hi]]
  refine frozenProduct_average_via_shift (primaryWidths_pos hε) I μ
    (noiseEmbedding e).continuous.measurable hx (fun x i hh => noiseEmbedding_zero e i hh x)
    hf hp hm ?_
  intro r hr
  refine hb r ?_
  intro i
  refine (hr i).trans ?_
  unfold widerWidths
  split
  · linarith
  · exact half_le_self (primaryWidths_pos hε i).le

end HighDimensionalNeumannPolya

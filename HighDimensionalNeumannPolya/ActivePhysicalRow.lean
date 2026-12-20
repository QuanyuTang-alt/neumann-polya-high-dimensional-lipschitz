module

public import HighDimensionalNeumannPolya.RowDirection
public import HighDimensionalNeumannPolya.InactiveDiagonal

/-! Extending the signed coordinates to the whole momentum grid.
The replacement leaves all active diagonals and all numerators intact. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann

namespace PhysicalRow

variable {d : ℕ} {ι H : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : ℝ≥0} {t t₀ eig : ℝ}
  (D : PhysicalRow d ι H) (q : RowDirection d)

def entry (ε : ℝ≥0) (t eig : ℝ) (p : PrimarySpace d) (i : ι) :=
  eig * physicalFrozenD ε t p.2 (D.y i) ^ 2 + D.offset eig p.1 i

theorem matrix_eq (ε : ℝ≥0) (t eig : ℝ) (p : PrimarySpace d) :
    D.matrix ε t eig p = basisDiag D.b (D.entry ε t eig p) - D.W := rfl

def enabled (i : ι) := RowDirection.active q (D.y i) (D.m i)

structure Supported : Prop where
  nonneg : ∀ i, 0 ≤ D.m i
  vanishes : ∀ i, ¬ D.enabled q i → D.W (D.b i) = 0 ∧ D.a i = 0

open Classical in
def filled : PhysicalRow d ι H :=
  { D with y := fun i => if D.enabled q i then D.y i else RowDirection.alt q
           m := fun i => if D.enabled q i then D.m i else 1 }

theorem filled_active (i : ι) :
    RowDirection.active q ((D.filled q).y i) ((D.filled q).m i) := by
  by_cases hi : D.enabled q i
  · simpa [filled,hi] using (show RowDirection.active q (D.y i) (D.m i) from hi)
  · simpa [filled,hi] using RowDirection.alt_active q

theorem entry_lower (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hg : 1/2 ≤ eig)
    {p : PrimarySpace d} (hp : PrimaryBox ε p) {i : ι} (ha : D.a i = 0) (hm : 0 ≤ D.m i) :
    (1/2)*t₀^2 ≤ D.entry ε t eig p i := by
  have hy := ht.trans (physicalFrozenD_ge ε t p.2 (D.y i) hp.2)
  have hl : 0 ≤ p.1 := zero_le_one.trans hp.1.1
  have he : 0 ≤ eig := by linarith only [hg]
  unfold entry offset
  rw [ha,add_zero]
  exact (mul_le_mul hg (pow_le_pow_left₀ ht₀.le hy 2) (sq_nonneg _) he).trans
    (le_add_of_nonneg_right (by positivity))

theorem fill_change (hs : D.Supported q) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hg : 1/2 ≤ eig)
    {p : PrimarySpace d} (hp : PrimaryBox ε p) :
    InactiveChange D.b D.W ((D.filled q).entry ε t eig p) (D.entry ε t eig p) ((1/2)*t₀^2) := by
  refine ⟨D.self,by positivity,?_⟩
  intro i hi
  have h : ¬ D.enabled q i := by
    intro ha
    exact hi (by simp [entry,offset,filled,ha])
  obtain ⟨hw,ha⟩ := hs.vanishes i h
  exact ⟨hw,(D.filled q).entry_lower ht₀ ht hg hp (i:=i) ha (by simp [filled,h]),
    D.entry_lower ht₀ ht hg hp ha (hs.nonneg i)⟩

end PhysicalRow
end HighDimensionalNeumannPolya

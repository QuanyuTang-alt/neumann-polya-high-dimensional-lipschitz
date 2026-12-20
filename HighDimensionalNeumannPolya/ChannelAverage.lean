module

public import HighDimensionalNeumannPolya.ChannelExpansion
public import HighDimensionalNeumannPolya.ChannelCut

/-! From free-link estimates to a link between coupled rows. Only
bounded factors and rank tails occur outside the middle. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace HighDimensionalNeumannPolya
namespace DiagonalChannel

variable {P H G W K H' G' W' J : Type} [MeasurableSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ K]
  [FiniteDimensional ℂ W'] [FiniteDimensional ℂ J]
  {ι ι' : Type} [Fintype ι] [Fintype ι']
  {μ : Measure P} [IsFiniteMeasure μ] {u v T : ℝ}

structure Control (μ : Measure P) (A : P → H →L[ℂ] H) (Q : G →L[ℂ] H)
    (D : ι → DiagonalChannel P H G W) (u v : ℝ) : Prop where
  weak : WeakCompression μ A u
  unit : ∀ᵐ x ∂μ, IsUnit (A x)
  resolution : ∑ i, (D i).B.comp (D i).F = Q
  free_self : ∀ i x, IsSelfAdjoint ((D i).M x)
  regular : ∀ i, ∀ᵐ x ∂μ, IsUnit ((D i).M x)
  exact : ∀ i, ∀ᵐ x ∂μ, (D i).exactAt A x
  bound : ∀ i, ∀ᵐ x ∂μ, ‖(D i).V x‖ ≤ v

set_option maxHeartbeats 1600000 in
theorem Control.average
    {D : ι → DiagonalChannel P H G W} {E : ι' → DiagonalChannel P H' G' W'}
    {A : P → H →L[ℂ] H} {A' : P → H' →L[ℂ] H'} {Q : G →L[ℂ] H} {Q' : G' →L[ℂ] H'}
    (hd : Control μ A Q D u v) (he : Control μ A' Q' E u v)
    (C : K →L[ℂ] H) (Y : G' →L[ℂ] G) (R : J →L[ℂ] H')
    (ht : 0 < T) (hv : 0 ≤ v) {z : ι → ι' → ℝ}
    (h : ∀ i j, AverageCap μ (fun x => inverseLink ((D i).M x) ((E j).M x)
        ((D i).columns C) ((D i).middle (E j) Y) ((E j).columns R)) (z i j)) :
    AverageCap μ (fun x => inverseLink (A x) (A' x) C (Q.comp (Y.comp Q'.adjoint)) R)
      (∑ i, ∑ j, ((D i).outerCost C u T + (E j).outerCost R u T + (1+T*v)^2 * z i j)) := by
  let b (i : ι) (j : ι') :=
    (D i).outerCost C u T + (E j).outerCost R u T + (1+T*v)^2 * z i j
  have hh (i : ι) (j : ι') : AverageCap μ ((D i).expandedLink (E j) A A' C Y R) (b i j) :=
    (h i j).sandwich ((D i).outside_cut C hd.weak ht (hd.bound i))
      ((E j).outside_cut R he.weak ht (he.bound j)).adjoint (le_add_of_nonneg_right (by positivity))
  have hs := AverageCap.sum Finset.univ
    (fun i x => ∑ j, (D i).expandedLink (E j) A A' C Y R x)
    (u:=fun i => ∑ j, b i j) (fun i _ => AverageCap.sum Finset.univ
      (fun j => (D i).expandedLink (E j) A A' C Y R) (u:=b i) (fun j _ => hh i j))
  refine hs.congr ?_
  filter_upwards [hd.unit,he.unit,ae_all_iff.mpr hd.regular,ae_all_iff.mpr he.regular,
    ae_all_iff.mpr hd.exact,ae_all_iff.mpr he.exact] with x hx hy hm hn hf hg
  exact (expansion D E C Y R hd.resolution he.resolution hx hy (he.weak.self x) hm hn
    (fun j => he.free_self j x) hf hg).symm

end DiagonalChannel
end HighDimensionalNeumannPolya

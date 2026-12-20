module

public import HighDimensionalNeumannPolya.SourceRadialCorrectionWords

/-! One finite profile list encloses the source and every radial correction. -/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

def sourceRadialTransportProfileList (as : List SourceRadialLetter) :
    List CompactRadialProfile :=
  as.flatMap (fun a =>
    [a.weight, a.weight.derivative, a.weight.timesArgument,
      a.weight.derivative.timesArgument])

theorem sourceRadialTransportProfileList_mem (as : List SourceRadialLetter)
    (a : SourceRadialLetter) (ha : a ∈ as) :
    a.weight ∈ sourceRadialTransportProfileList as ∧
      a.weight.derivative ∈ sourceRadialTransportProfileList as ∧
      a.weight.timesArgument ∈ sourceRadialTransportProfileList as ∧
      a.weight.derivative.timesArgument ∈ sourceRadialTransportProfileList as := by
  have h (u : CompactRadialProfile)
      (hu : u ∈ [a.weight, a.weight.derivative, a.weight.timesArgument,
        a.weight.derivative.timesArgument]) :
      u ∈ sourceRadialTransportProfileList as :=
    List.mem_flatMap.mpr ⟨a, ha, hu⟩
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

theorem sourceRadialCorrectionWords_profiles (a : SourceRadialLetter)
    (as w : List SourceRadialLetter) (hw : w ∈ sourceRadialCorrectionWords a as) :
    ∀ q ∈ w, q.weight ∈ sourceRadialTransportProfileList (a :: as) := by
  have ha := sourceRadialTransportProfileList_mem (a :: as) a List.mem_cons_self
  have hs (q : SourceRadialLetter) (hq : q ∈ as) :=
    sourceRadialTransportProfileList_mem (a :: as) q (List.mem_cons_of_mem a hq)
  simp only [sourceRadialCorrectionWords, List.mem_cons, List.mem_append,
    List.mem_map] at hw
  rcases hw with rfl | rfl | ⟨s, hmem, rfl⟩ | ⟨s, hmem, rfl⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha.2.2.2
    · exact (hs q hq).1
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha.2.2.2
    · exact (hs q hq).1
  · have he := firstWordDescriptors_spec as s hmem
    have hm (q : SourceRadialLetter) (hq : q ∈ s.word) : q ∈ as := by
      rwa [he] at hq
    intro q hq
    simp only [sourceRadialLeftCorrectionWord, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | rfl | hq
    · exact ha.2.2.1
    · exact (hs q (hm q (by simp [FirstWordDescriptor.word, hq]))).1
    · exact (hs s.edge (hm s.edge (by simp [FirstWordDescriptor.word]))).2.1
    · exact (hs q (hm q (by simp [FirstWordDescriptor.word, hq]))).1
  · have he := firstWordDescriptors_spec as s hmem
    have hm (q : SourceRadialLetter) (hq : q ∈ s.word) : q ∈ as := by
      rwa [he] at hq
    intro q hq
    simp only [sourceRadialRightCorrectionWord, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | rfl | hq
    · exact ha.1
    · exact (hs q (hm q (by simp [FirstWordDescriptor.word, hq]))).1
    · exact (hs s.edge (hm s.edge (by simp [FirstWordDescriptor.word]))).2.2.2
    · exact (hs q (hm q (by simp [FirstWordDescriptor.word, hq]))).1

end HighDimensionalNeumannPolya

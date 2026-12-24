
import LogicUnity.CrossRepo.DotIClosureSignedSpliceGapCut

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {X : Type v}

/-- A finite set whose members avoid arbitrarily long initial pools
admits a single selector avoiding every such pool that any member
avoids. Choose an outside-range element, or one with maximal first
entry index. No countable completeness of the ultrafilter. -/
theorem finite_pool_selector (q : Ω) (e : ℕ→Ω) (σ : X→Ω→Ω) (A : X→Finset Ω) :
    ∃ w : X→Ω,∀ f n,(∃ z∈A f,z∉(Finset.range n).image (σ f∘e)) →
      w f∈A f ∧ w f∉(Finset.range n).image (σ f∘e) := by
  classical
  have chooseW (f : X) : ∃ w,∀ n,(∃ z∈A f,z∉(Finset.range n).image (σ f∘e)) →
      w∈A f ∧ w∉(Finset.range n).image (σ f∘e) := by
    by_cases out : ∃ z∈A f,∀ i,σ f (e i)≠z
    · obtain ⟨z,hz,Out⟩:=out
      exact ⟨z,fun n _=>⟨hz,fun J=>by
        obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp J
        exact Out _ eq⟩⟩
    push Not at out
    rcases (A f).eq_empty_or_nonempty with empty|ne
    · exact ⟨q,fun n ⟨z,hz,_⟩=>by simpa [empty] using hz⟩
    let entry (z : Ω) := if E : ∃ i,σ f (e i)=z then Nat.find E else 0
    have entry_eq (z) (hz : z∈A f) : σ f (e (entry z))=z := by
      simp only [entry,dif_pos (out _ hz)]
      exact Nat.find_spec (out _ hz)
    have entry_min (z) (hz : z∈A f) (i : ℕ) (h : σ f (e i)=z) : entry z ≤ i := by
      simp only [entry,dif_pos (out _ hz)]
      exact Nat.find_min' (out _ hz) h
    let B := (A f).image entry
    have Bne : B.Nonempty := ne.image _
    obtain ⟨w,hw,hmax⟩:=Finset.mem_image.mp (B.max'_mem Bne)
    refine ⟨w,fun n ⟨z,hz,Z⟩=>⟨hw,?_⟩⟩
    have nz : n ≤ entry z := le_of_not_gt fun j=>Z
      (Finset.mem_image.mpr ⟨entry z,Finset.mem_range.mpr j,entry_eq _ hz⟩)
    have zw := (B.le_max' _ (Finset.mem_image_of_mem entry hz)).trans_eq hmax.symm
    intro J
    obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp J
    exact (nz.trans (zw.trans (entry_min _ hw _ eq))).not_gt (Finset.mem_range.mp hi)
  choose w prop using chooseW
  exact ⟨w,prop⟩

variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {b c q a : Ω} {U : Ultrafilter (Ω→Ω)} {A : (Ω→Ω)→Finset Ω}

/-- A countable source prefix converts escape from finite image
pools into one genuine escaped image point and a fixed source
order cut, even if the sizes of the failed tests are unbounded. -/
theorem input_pool_gap (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (aq : a<q) (small : (Set.Iio q).Countable)
    (low : ∀ᶠ f in U.toFilter,∀ z∈A f,z<spliceAt c id f q)
    (esc : ∀ H : Finset Ω,(∀ z∈H,z<q)→
      ∀ᶠ f in U.toFilter,∃ z∈A f,z∉H.image (spliceAt c id f)) :
    ∃ w : (Ω→Ω)→Ω,∃ t,GapCut c q t U w ∧
      ∀ᶠ f in U.toFilter,w f∈A f := by
  classical
  obtain ⟨e,eq⟩:=small.exists_eq_range ⟨a,aq⟩
  have el (n) : e n<q := (show e n∈Set.Iio q from by rw [eq];exact Set.mem_range_self _)
  obtain ⟨w,K⟩:=finite_pool_selector q e (fun f=>spliceAt c id f) A
  have event (n : ℕ) : ∀ᶠ f in U.toFilter,w f∈A f ∧
      w f∉(Finset.range n).image (spliceAt c id f∘e) := by
    have lo (z : Ω) (hz : z∈(Finset.range n).image e) : z<q := by
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
      exact el i
    exact (esc _ lo).mono fun f Q=>K f n (by simpa only [Finset.image_image] using Q)
  have member := (event 0).mono fun _ P=>P.1
  have roof := (member.and low).mono fun f P=>P.2 _ P.1
  have avoid (z) (zq : z<q) : ∀ᶠ f in U.toFilter,w f≠spliceAt c id f z := by
    obtain ⟨i,rfl⟩:=Set.mem_range.mp (eq ▸ (show z∈Set.Iio q from zq))
    refine (event (i+1)).mono ?_
    intro f P E
    exact P.2 (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),E.symm⟩)
  obtain ⟨t,G⟩:=gap_cut reg u v roof avoid
  exact ⟨w,t,G,member⟩

#print axioms finite_pool_selector
#print axioms input_pool_gap
end LogicUnity.CrossRepo.DotIClosureSignedSplice

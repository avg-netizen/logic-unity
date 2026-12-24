
import LogicUnity.CrossRepo.DotIClosureSignedSpliceDownPin

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c : Ω} {xs : List Ω} {l : ℕ}
variable {U : Ultrafilter (Ω→Ω)}

/-- Genuine infinite pinned fan of signed witnesses, not merely
arbitrarily long finite configurations. The low block of each
column lies below b, the high block remains above c, and the
external labels can be made cofinal in S. The fixed original low
block gives the opposite sign for every column. -/
structure DownFan (b c : Ω) (xs : List Ω) (l : ℕ) (H : Finset Ω)
    (W : ℕ→Ω→Ω) : Prop where
  signed : ∀ i,Copy b (H∪xs.toFinset) (W i)
  inside : ∀ i z,z∈H∪xs.toFinset→W i z<S
  low : ∀ i z,z∈H∪xs.toFinset→z<c→W i z<b
  high : ∀ i z,z∈H∪xs.toFinset→c≤z→c≤W i z
  pin : ∀ i,Pin (W i b) b
  strict : StrictMono fun i=>W i b
  cofinal : ∀ t<b,∃ i,t<W i b
  interpin : ∀ i j,i<j→Pin (W i b) (W j b)
  external : ∀ z∈H∪xs.toFinset,S≤z→∀ t<S,∃ i,t<W i z
  changed : ∀ i,Changed c xs l id (W i)

theorem down_fan (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (ab : a<b) (down : ∀ z<c,∀ᶠ f in U.toFilter,f z<b)
    (K : ∀ᶠ f in U.toFilter,Pin (f b) b)
    (C : ∀ᶠ f in U.toFilter,Changed c xs l id f)
    (H : Finset Ω) : ∃ W,DownFan reg b c xs l H W := by
  classical
  let G := H∪xs.toFinset
  have bS := u.lt.trans u.internal
  have aS := ab.trans bS
  have cs : (Set.Iio S).Countable := (next_spec reg (Iio_botI_countable reg)).2.2.1
  have cb : (Set.Iio b).Countable := cs.mono (fun _ j=>j.trans bS)
  obtain ⟨B,Be⟩:=cb.exists_eq_range ⟨a,ab⟩
  obtain ⟨D,De⟩:=cs.exists_eq_range ⟨a,aS⟩
  have Bl (n) : B n<b := (show B n∈Set.Iio b from by rw [Be]; exact Set.mem_range_self _)
  have Dl (n) : D n<S := (show D n∈Set.Iio S from by rw [De]; exact Set.mem_range_self _)
  let Z := {f : Ω→Ω // Pin (f b) b ∧ Copy b G f ∧
    (∀ z∈G,f z<S) ∧ (∀ z∈G,z<c→f z<b) ∧
    (∀ z∈G,c≤z→c≤f z) ∧ Changed c xs l id f}
  have A : ∀ᶠ f in U.toFilter,∀ z∈G,z<c→f z<b := by
    apply (eventually_all_finset G).mpr
    intro z _
    by_cases k : z<c
    · exact (down _ k).mono fun _ h _=>h
    exact Eventually.of_forall fun _ h=>(k h).elim
  have chooseF (t w : Ω) (tb : t<b) (wS : w<S) :
      ∃ f : Z,t<f.1 b ∧ ∀ z∈G,S≤z→w<f.1 z := by
    have E : ∀ᶠ f in U.toFilter,∀ z∈G,S≤z→w<f z := by
      apply (eventually_all_finset G).mpr
      intro z _
      by_cases j : S≤z
      · exact (v.external reg wS j).mono fun _ h _=>h
      exact Eventually.of_forall fun _ h=>(j h).elim
    obtain ⟨f,P,⟨J,L⟩,lo,hi,N,fix,mono,E⟩:=
      (K.and ((v G).and (A.and ((u.event_high reg G).and (C.and
        ((v.fix_before reg tb).and ((v.preserve_lt reg tb).and E))))))).exists
    exact ⟨⟨f,P,J,L,lo,hi,N⟩,fix.symm.trans_lt mono,E⟩
  obtain ⟨init,_,_⟩:=chooseF a a ab aS
  have step (i : ℕ) (f : Z) :
      ∃ g : Z,max (B i) (f.1 b)<g.1 b ∧ ∀ z∈G,S≤z→D i<g.1 z :=
    chooseF _ _ (max_lt (Bl i) f.2.1.lt) (Dl i)
  choose next prop using step
  let V : ℕ→Z := Nat.rec init next
  let W (i : ℕ) := (V i).1
  have nextP (i : ℕ) : max (B i) (W i b)<W (i+1) b ∧
      ∀ z∈G,S≤z→D i<W (i+1) z := prop i (V i)
  have mono : StrictMono fun i=>W i b := strictMono_nat_of_lt_succ
    (fun i=>(le_max_right (B i) (W i b)).trans_lt (nextP i).1)
  refine ⟨W,fun i=>(V i).2.2.1,fun i=>(V i).2.2.2.1,
    fun i=>(V i).2.2.2.2.1,fun i=>(V i).2.2.2.2.2.1,
    fun i=>(V i).2.1,mono,?_,?_,?_,fun i=>(V i).2.2.2.2.2.2⟩
  · intro t tb
    obtain ⟨i,rfl⟩:=Set.mem_range.mp (Be ▸ (show t∈Set.Iio b from tb))
    exact ⟨i+1,(le_max_left (B i) (W i b)).trans_lt (nextP i).1⟩
  · intro i j ij
    exact (V i).2.1.tree (V j).2.1 (mono ij)
  · intro z hz zs t ts
    obtain ⟨i,rfl⟩:=Set.mem_range.mp (De ▸ (show t∈Set.Iio S from ts))
    exact ⟨i+1,(nextP i).2 _ hz zs⟩

#print axioms down_fan
end LogicUnity.CrossRepo.DotIClosureSignedSplice

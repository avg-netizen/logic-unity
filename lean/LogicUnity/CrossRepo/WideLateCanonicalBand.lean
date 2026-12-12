import LogicUnity.CrossRepo.WideLateTransfer
import LogicUnity.CrossRepo.WideWarmTransfer

/-! In the original, unshifted late body the read from
parent to the first Y is exactly the last even row and
the original leading X. Copies are handled separately:
inserting a gap can add a genuine interval to this read. -/
namespace LogicUnity.CrossRepo.WideLateCanonicalBand

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideWarmSweep WideWarmEven
open LogicUnity.CrossRepo.WideWarmTall WideWarmPair WideWarmBareLate WideWarmSourceCopies
open LogicUnity.CrossRepo.WideLateTransfer WidePackedBottom WideNormalizationTrace
open LogicUnity.CrossRepo.WideHeadCompletion

theorem late_packed {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (R : Ready F S) (ok : AnchorOK S e J.anchor) :
    Packed (lateSite S e J R ok) := by
  constructor
  · change S.middleSpine.map (rename S e J)=
      List.range' (J.start+2) (S.middleSpine.map (rename S e J)).length
    rw [List.length_map]
    exact spine_images S e J R ok
  · change rename S e J S.start=J.start+2+(S.middleSpine.map (rename S e J)).length
    rw [(images S e J R ok).start,List.length_map,HeadSite.middleSpine,
      List.length_append,List.length_singleton]
    omega

def lastEven {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (J : Frame F) : Row×ℕ :=
    evenHead [S.u,S.v,S.v+1] (selectedSpine S false) J.anchor J.start (S.spine.length+3)

theorem current_snoc {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (J : Frame F) :
    currentRows S J.preRows J.anchor J.start =
      (J.preRows++evens [S.u,S.v,S.v+1] (S.spine++[S.parent,S.start]) J.anchor J.start)++
        [lastEven S J] := by
  let w := S.spine++[S.parent,S.start]
  have e : selectedSpine S false=w++[S.middleSeam] := by simp [selectedSpine,w,List.append_assoc]
  have n : w.length+1=S.spine.length+3 := by simp [w]
  unfold currentRows lastEven
  rw [e,evens_extend_public,←List.append_assoc,n]

theorem last_names {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (R : Ready F S) (ok : AnchorOK S e J.anchor) :
    ∀ x∈(lastEven S J).1,x≤(lateSite S e J R ok).start ∧ bottomNames J.anchor J.start x := by
  let T := lateSite S e J R ok
  let H := [S.u,S.v,S.v+1]
  let V := selectedSpine S false
  have p :  S.v+1<S.parent := S.parent_large
  have old := S.parent_before.trans S.seam_before
  have seam := S.parent_before'
  have after : S.middleSeam<S.next.start := S.next.parent_before.trans S.next.seam_before
  have below : S.next.start≤J.anchor := by cases e; exact (ok.1 rfl).ge; exact (ok.2 rfl).le
  have sz : V.length=S.spine.length+3 := by simp [V,selectedSpine]
  have rIn : lastEven S J∈evens H V J.anchor J.start := by
    unfold evens
    exact List.mem_map.mpr ⟨S.spine.length+3,List.mem_range.mpr (by omega),rfl⟩
  have tx : T.start=J.start+S.spine.length+5 := by
    change (currentRows S J.preRows J.anchor J.start).length+1+1=_
    rw [prefix_length S J]
  intro x hx
  have jOrder := J.before
  have baseOrder := S.head_increases
  have named := WideWarmTransfer.even_entries H V J.anchor J.start _ rIn x hx
  unfold bottomNames
  rw [tx]
  rcases named with base|tail|rfl|fresh
  · simp [H] at base
    omega
  · have q : x∈S.spine ∨ x=S.parent ∨ x=S.start ∨ x=S.middleSeam := by
      simpa only [V,selectedSpine,Bool.false_eq_true,if_false,List.append_nil,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false] using tail
    rcases q with h|rfl|rfl|rfl
    · have := S.older _ h
      omega
    · omega
    · omega
    · omega
  · omega
  · omega

def canonical_band {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (R : Ready F S) (ok : AnchorOK S e J.anchor) : Band (lateSite S e J R ok) := by
  let T := lateSite S e J R ok
  let A := J.preRows++evens [S.u,S.v,S.v+1] (S.spine++[S.parent,S.start]) J.anchor J.start
  have parent : T.parent=J.start+S.spine.length+3 := (images S e J R ok).start
  have len : A.length+1=T.parent := by
    simp only [A,List.length_append,evens_length,List.length_cons,List.length_nil] at *
    have jl := J.start_at
    omega
  have seam : T.seam=T.parent+1 := by
    change (currentRows S J.preRows J.anchor J.start).length+1=_
    rw [prefix_length S J,parent]
  have whole : T.preRows=A++[lastEven S J]++[leadX T] := by
    rw [(late_prefix_fields S e J R ok).1,current_snoc S J]
  exact ⟨[lastEven S J],by simpa only [List.length_singleton] using seam.symm,
    ⟨A,[],len,by simpa only [List.append_nil,List.append_assoc] using whole⟩,
    fun r hr x hx=>by
      obtain rfl := List.mem_singleton.mp hr
      exact last_names S e J R ok x hx⟩

theorem unshifted_bottom_two {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (R : Ready F S) (ok : AnchorOK S e J.anchor) (b : Bool) (P : Pat) (a c : ℕ) :
    let T := lateSite S e J R ok
    let Q := P++evens [T.u,T.v,T.v+1] (bottomSpine T false) a c
    let K := Q++[(mapRow (bottomMap T.u T.v a c) (lastEven S J))]
    AnchorBottom T b a→a<c→P.length+1=c→Stable P→T.preRows<+:P→
      Replay 2 (bottom T b P a c)
        (K++evens [T.u,T.v,T.v+1] T.spine (Q.length+1) (K.length+1)) := by
  intro T Q K cap ac addr stable retained
  let B := canonical_band S e J R ok
  have run := transfer_tail T (late_packed S e J R ok)
    (by change S.middleSpine.map (rename S e J)≠[]; simp [HeadSite.middleSpine])
    (late_prefix_fields S e J R ok).2.1 B b P a c cap ac addr stable retained
    (by
      dsimp only
      intro r hr fit
      change r∈[mapRow (bottomMap T.u T.v a c) (lastEven S J)] at hr
      obtain rfl := List.mem_singleton.mp hr
      have width : (selectedSpine S false).length=S.spine.length+3 := by simp [selectedSpine]
      simp only [mapRow,lastEven,evenHead,suitable,List.length_map,List.length_append,List.length_cons,
        List.length_nil,List.length_take,List.length_range',width,min_self] at fit
      have odd : (3+(S.spine.length+3)+1+(S.spine.length+3+2))%2=0 := by omega
      simp [odd] at fit)
  exact run

end LogicUnity.CrossRepo.WideLateCanonicalBand

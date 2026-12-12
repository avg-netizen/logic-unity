import LogicUnity.CrossRepo.WideLateCanonicalBand
import LogicUnity.CrossRepo.WidePackedEvenRead
import LogicUnity.CrossRepo.WideWarmYShift

/-! After the two bottom moves, the final even row
reads one actual row of the PARENT producer. Its head
is restored literally; the translated spine is not a
new independent chart through which rank must restart. -/
namespace LogicUnity.CrossRepo.WideLateProducerRead

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideWarmEven WideWarmSweep
open LogicUnity.CrossRepo.WideWarmSourceCopies WideWarmBareLate WideWarmPair
open LogicUnity.CrossRepo.WideLateTransfer WideLateCanonicalBand
open LogicUnity.CrossRepo.WidePackedBottom WidePackedEvenRead
open LogicUnity.CrossRepo.WideHeadCompletion WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

theorem even_slice (P : Pat) (H W : List ℕ) (a v i : ℕ) (atV : P.length+1=v) (fit : i≤W.length) :
    (⟨v+i,[evenHead H W a v i]⟩ : Slice).Present (P++evens H W a v) := by
  let E := evens H W a v
  have idx : i<E.length := by change i<(evens H W a v).length; rw [evens_length]; omega
  have h : E[i]=evenHead H W a v i := by simp [E,evens]
  have split := List.take_append_drop i E
  rw [List.drop_eq_getElem_cons idx,h] at split
  refine ⟨P++E.take i,E.drop (i+1),?_,?_⟩
  · simp [List.length_take,Nat.min_eq_left idx.le]
    omega
  · change P++E=(P++E.take i)++[evenHead H W a v i]++E.drop (i+1)
    conv_lhs => rw [←split]
    simp only [List.append_assoc,List.singleton_append]

theorem packed_even_snoc {k : ℕ} (T : HeadSite k) (packed : Packed T) (a c : ℕ) :
    let H := [T.u,T.v,T.v+1]
    let i := T.spine.length
    evens H T.spine a c=(List.range i).map (evenHead H T.spine a c)++[form T.u T.v a c i] := by
  intro H i
  unfold evens
  rw [List.range_succ,List.map_append,List.map_singleton]
  congr 2
  change evenHead H T.spine a c i=evenHead H (List.range' (T.v+2) i) a c i
  rw [←show T.spine=List.range' (T.v+2) i from packed.1]

theorem selected_below {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (anchor : AnchorOK S e J.anchor) :
    (∀ x∈([S.u,S.v,S.v+1] : List ℕ),x<J.anchor) ∧
      (∀ x∈selectedSpine S false,x<J.anchor) := by
  have uv := S.head_increases
  have high := anchor_above S e J.anchor anchor
  have h := S.parent_before'
  have cut : S.middleSeam<S.next.start := S.next.parent_before.trans S.next.seam_before
  have a := S.parent_before.trans S.seam_before
  have b : S.next.start≤J.anchor := by cases e; exact (anchor.1 rfl).ge; exact (anchor.2 rfl).le
  refine ⟨fun x hx=>by simp at hx; omega,?_⟩
  intro x hx
  simp only [selectedSpine,Bool.false_eq_true,if_false,List.append_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with z|rfl|rfl|rfl
  · have := S.older _ z
    omega
  · omega
  · omega
  · omega

theorem transfer_back_full {F : Pat} {m k : ℕ} (S : HeadSite (m+1)) (e : Bool) (J : Frame F)
    (anchor : AnchorOK S e J.anchor) (T : HeadSite k) (packed : Packed T)
    (u : T.u=J.anchor) (v : T.v=J.start) (width : T.spine.length=S.spine.length+1)
    (source : currentRows S J.preRows J.anchor J.start<+:T.preRows)
    (adj : T.start=T.seam+1) (B : Band T)
    (b : Bool) (P : Pat) (a c : ℕ) (cap : AnchorBottom T b a) (ac : a<c)
    (addr : P.length+1=c) (stable : Stable P) (retained : T.preRows<+:P)
    (finish : let Q := P++evens [T.u,T.v,T.v+1] (bottomSpine T false) a c
              let K := Q++B.rows.map (mapRow (bottomMap T.u T.v a c))
      ∀ r∈B.rows.map (mapRow (bottomMap T.u T.v a c)),suitable r.1=true→Local K r) :
    let H := [T.u,T.v,T.v+1]
    let Q := P++evens H (bottomSpine T false) a c
    let K := Q++B.rows.map (mapRow (bottomMap T.u T.v a c))
    let i := T.spine.length
    let a' := Q.length+1
    let c' := K.length+1
    let E := K++(List.range i).map (evenHead H T.spine a' c')
    Replay 3 (bottom T b P a c) (E++[evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a' c' i]) ∧
      Stable E ∧ E.length+1=c'+i ∧ P<+:E ∧ a'<c' ∧ c<a' := by
  intro H Q K i aa cc E
  have ne : T.spine≠[] := by intro e; rw [e,List.length_nil] at width; omega
  have path := transfer_tail T packed ne adj B b P a c cap ac addr stable retained finish
  have mid : Replay 2 (bottom T b P a c) (K++evens H T.spine aa cc) := path
  rw [packed_even_snoc T packed aa cc,←List.append_assoc] at mid
  change Replay 2 _ (E++[form T.u T.v aa cc i]) at mid
  have qStable : Stable Q := stable_even_suffix stable (evens_unsuitable H _ _ _ rfl)
  have kStable : Stable K := WideCleanupPair.stable_append_local qStable finish
  have eStable : Stable E := stable_even_suffix kStable (by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hr
    have le := (List.mem_range.mp hn).le
    exact evens_unsuitable H T.spine aa cc rfl _ (List.mem_map.mpr
      ⟨n,List.mem_range.mpr (by omega),rfl⟩))
  have qAddr : aa=c+i+2 := by simp [aa,Q,evens_length,bottomSpine,i,Nat.add_assoc] <;> omega
  have later : T.v+i+1<aa := by
    have pe := packed.2
    have h := T.parent_before.trans T.seam_before
    have tc : T.start≤a := by cases b; exact (cap.1 rfl).ge; exact (cap.2 rfl).le
    change T.v+T.spine.length+1<aa
    omega
  have after : aa<cc := by
    have h := T.parent_before
    have s := B.span
    simp only [aa,cc,K,List.length_append,List.length_map]
    omega
  have size : E.length≠1 := by
    have pa := T.parent_before.trans T.seam_before
    have v := T.parent_large
    have s := T.start_at
    have h := retained.length_le
    simp only [E,K,Q,List.length_append]
    omega
  have vi : i≤(selectedSpine S false).length := by simp [i,selectedSpine,width]
  have slot := even_slice J.preRows [S.u,S.v,S.v+1] (selectedSpine S false)
    J.anchor J.start i J.start_at vi
  have keep : currentRows S J.preRows J.anchor J.start<+:E :=
    (source.trans retained).trans ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..)))
  have original := slot.extend keep
  rw [←u,←v] at original
  have old := selected_below S e J anchor
  have step := earlier_even [S.u,S.v,S.v+1] (selectedSpine S false) (by change 0<T.spine.length; omega)
    T.head_increases later after size eStable
    (by rw [u]; exact old.1) (by rw [u]; exact fun x hx=>old.2 x (List.mem_of_mem_take hx)) original rfl vi
  have endAt : E.length+1=cc+i := by simp [E,cc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have allKept : P<+:E := (List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  exact ⟨mid.append step,eStable,endAt,allKept,after,by omega⟩

theorem transfer_back {F : Pat} {m k : ℕ} (S : HeadSite (m+1)) (e : Bool) (J : Frame F)
    (anchor : AnchorOK S e J.anchor) (T : HeadSite k) (packed : Packed T)
    (u : T.u=J.anchor) (v : T.v=J.start) (width : T.spine.length=S.spine.length+1)
    (source : currentRows S J.preRows J.anchor J.start<+:T.preRows)
    (adj : T.start=T.seam+1) (B : Band T)
    (b : Bool) (P : Pat) (a c : ℕ) (cap : AnchorBottom T b a) (ac : a<c)
    (addr : P.length+1=c) (stable : Stable P) (retained : T.preRows<+:P)
    (finish : let Q := P++evens [T.u,T.v,T.v+1] (bottomSpine T false) a c
              let K := Q++B.rows.map (mapRow (bottomMap T.u T.v a c))
      ∀ r∈B.rows.map (mapRow (bottomMap T.u T.v a c)),suitable r.1=true→Local K r) :
    let H := [T.u,T.v,T.v+1]
    let Q := P++evens H (bottomSpine T false) a c
    let K := Q++B.rows.map (mapRow (bottomMap T.u T.v a c))
    let i := T.spine.length
    let a' := Q.length+1
    let c' := K.length+1
    let E := K++(List.range i).map (evenHead H T.spine a' c')
    Replay 3 (bottom T b P a c) (E++[evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a' c' i]) :=
  (transfer_back_full S e J anchor T packed u v width source adj B b P a c cap ac addr stable retained finish).1

theorem canonical_even {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (J : Frame F) (f : ℕ→ℕ) :
    suitable (mapRow f (lastEven S J)).1=false := by
  have hlen : (selectedSpine S false).length=S.spine.length+3 := by simp [selectedSpine]
  have mem : lastEven S J∈evens [S.u,S.v,S.v+1] (selectedSpine S false) J.anchor J.start :=
    List.mem_map.mpr ⟨S.spine.length+3,List.mem_range.mpr (by omega),rfl⟩
  have ev := evens_unsuitable _ _ _ _ rfl _ mem
  simpa only [mapRow,suitable,List.length_map] using ev

structure Landed {F : Pat} {r : ℕ} (S : HeadSite (2*r+1)) (e : Bool) (J : Frame F) where
  before : Pat
  a : ℕ
  c : ℕ
  replay : Replay (7*r+4) (shiftedPrefix S e J.preRows J.anchor J.start)
    (before++[evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a c (S.spine.length+1)])

theorem canonical_lands {F : Pat} {r : ℕ} (S : HeadSite (2*r+1)) (e : Bool) (J : Frame F)
    (R : Ready F S) (ok : AnchorOK S e J.anchor) : Nonempty (Landed S e J) := by
  let T := lateSite S e J R ok
  let B := canonical_band S e J R ok
  obtain ⟨b,P,a,c,cap,stable,addr,ac,retain,run⟩ := WideWarmYShift.late_to_bottom S e J R ok
  have width : T.spine.length=S.spine.length+1 := by
    change (S.middleSpine.map (rename S e J)).length=_
    simp [HeadSite.middleSpine]
  have trace : currentRows S J.preRows J.anchor J.start<+:T.preRows := by
    rw [(late_prefix_fields S e J R ok).1]
    exact List.prefix_append ..
  have move := transfer_back_full S e J ok T (late_packed S e J R ok) rfl rfl width trace
    (late_prefix_fields S e J R ok).2.1 B b P a c cap ac addr stable retain (by
      dsimp only
      intro row hr fit
      change row∈[mapRow (bottomMap T.u T.v a c) (lastEven S J)] at hr
      obtain rfl := List.mem_singleton.mp hr
      rw [canonical_even] at fit
      contradiction)
  have both := run.append move.1
  rw [show 7*r+1+3=7*r+4 by omega,width] at both
  exact ⟨⟨_,_,_,both⟩⟩

end LogicUnity.CrossRepo.WideLateProducerRead

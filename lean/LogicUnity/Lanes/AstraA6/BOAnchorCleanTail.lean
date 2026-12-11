import LogicUnity.Lanes.AstraA6.BOAnchorSpines

/-! In the nonminimal route there is no arbitrary extension of
the fossil prefix: every newly archived row has even length and
references only the small head or addresses at/above the fossil owner. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem TerminalTail.weaken {d h a : ℕ} {S : Pat} (H : TerminalTail d h S) (ah : a≤h) :
    TerminalTail d a S := by
  intro z hz
  obtain ⟨ev,H⟩ := H z hz
  exact ⟨ev,fun x hx=>(H x hx).imp id (ah.trans ·)⟩

theorem TerminalTail.shift_at {d h cut off : ℕ} {S : Pat} (H : TerminalTail d h S)
    (dc : d+2<cut) : TerminalTail d h (S.map (mapRow (sh cut off))) := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  obtain ⟨ev,rs⟩ := H r hr
  refine ⟨by simpa only [mapRow,suitable,List.length_map] using ev,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rcases rs b hb with lb|ub
  · exact Or.inl (by rwa [sh,if_pos (lb.trans_lt dc)])
  · exact Or.inr (by unfold sh; split <;> omega)

private theorem TerminalTail.anchor_only (d h v k : ℕ) (hv : h≤v) :
    TerminalTail d h (anchorOnlyBlock d h v k) := by
  have L : TerminalTail d h [escapeLink d h v] := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨by simp [suitable,escapeLink,escapeAnchor],?_⟩
    intro x hx
    simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  apply L.append
  clear L
  induction k with
  | zero=>simp [templateBlocks,TerminalTail]
  | succ k ih=>
    rw [templateBlocks]
    apply ih.append
    intro z hz
    simp only [templateBlock,templateRows,List.length_nil,Nat.zero_add,Nat.one_mul] at hz
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨by simp [suitable,escapeAnchor],?_⟩
    intro x hx
    simp only [escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega

private theorem TerminalTail.suffix_blocks {d h cut : ℕ} {S : Pat} (H : TerminalTail d h S)
    (dc : d+2<cut) (pos : 0<S.length) (bd : ∀ r∈S,∀ x∈r.1,x≤cut+S.length) (k : ℕ) :
    TerminalTail d h ((suffixLayout cut S pos bd).blocks cut k) := by
  induction k with
  | zero=>simp [Layout.blocks,TerminalTail]
  | succ k ih=>
    rw [Layout.blocks]
    exact ih.append (H.shift_at dc)

def CleanAfter (d a : ℕ) (old P : Pat) : Prop :=
  ∃ X, P=old++X ∧ TerminalTail d a X

theorem CleanAfter.refl (d a : ℕ) (old : Pat) : CleanAfter d a old old :=
  ⟨[],by simp,by simp [TerminalTail]⟩

theorem CleanAfter.prefix {d a : ℕ} {old P : Pat} (H : CleanAfter d a old P) : old<+:P := by
  obtain ⟨X,rfl,_⟩ := H
  exact List.prefix_append ..

theorem CleanAfter.extend {d a : ℕ} {old P S : Pat}
    (H : CleanAfter d a old P) (T : TerminalTail d a S) : CleanAfter d a old (P++S) := by
  obtain ⟨X,rfl,H⟩ := H
  exact ⟨X++S,List.append_assoc _ _ _,H.append T⟩

theorem CleanAfter.initial {d a : ℕ} {old P Q : Pat}
    (H : CleanAfter d a old P) (qp : Q<+:P) (fit : old.length≤Q.length) :
    CleanAfter d a old Q := by
  obtain ⟨S,e,C⟩ := H
  let k := Q.length-old.length
  have E : Q=old++S.take k := by
    calc
      Q = P.take Q.length := List.prefix_iff_eq_take.mp qp
      _ = old++S.take k := by rw [e,List.take_append,List.take_of_length_le fit]
  exact ⟨S.take k,E,fun r hr=>C r (List.mem_of_mem_take hr)⟩

theorem CleanAfter.no_new_middle_address {d a : ℕ} {old P : Pat}
    (H : CleanAfter d a old P) {r : Row × ℕ} (hr : r∈P) {x : ℕ} (hx : x∈r.1)
    (lo : d+2<x) (hi : x<a) : r∈old := by
  obtain ⟨S,rfl,H⟩ := H
  rcases List.mem_append.mp hr with old|new
  · exact old
  · exact ((H r new).2 x hx).elim (fun k=>(not_le_of_gt lo k).elim) (fun k=>(not_le_of_gt hi k).elim)

private theorem EscapeSite.anchor_replication_clean {d n : ℕ} (u : EscapeSite d n) (k : ℕ)
    (T : Pat) (tail : TerminalTail d u.v T) (B : EntriesBounded ((u.advanceAnchor k).pre++T))
    (m : ℕ) {old p : Pat} (H : CleanAfter d u.h old u.pre)
    (step : E (((u.advanceAnchor k).pre++T)++[nodeRow u.v (((u.advanceAnchor k).pre++T).length+1)]) m=some p) :
    CleanAfter d u.h old p := by
  let S := anchorOnlyBlock d u.h u.v k++T
  have e : (u.advanceAnchor k).pre++T=u.pre++S := by
    simp only [EscapeSite.advanceAnchor,EscapeSite.anchorPrefix,anchorOnlyBlock,S,List.append_assoc]
  have pos : 0<S.length := by simp [S]
  have U := u.size
  have bound : ∀ r∈S,∀ x∈r.1,x≤u.v+S.length := by
    intro r hr x hx
    have B := B r (e.symm ▸ List.mem_append_right u.pre hr) x hx
    rw [e,List.length_append] at B
    omega
  obtain rfl : u.pre++(suffixLayout u.v S pos bound).blocks u.v (2^m)=p :=
    Option.some.inj ((E_suffix U (by have := u.dh; have := u.hv; omega) pos bound _ m).symm.trans
      (by simpa only [e] using step))
  exact H.extend (((TerminalTail.anchor_only d u.h u.v k u.hv.le).append (tail.weaken u.hv.le)).suffix_blocks
    (u.dh.trans u.hv) pos bound (2^m))

def EscapeSite.AnchorCleanScope {d n : ℕ} (s : EscapeSite d n) (k a : ℕ) (old : Pat) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧
    CleanAfter d a old u.pre ∧ s=u.advanceAnchor k

theorem anchorCleanScope_controlledCopyInvariant {d n : ℕ} (k a : ℕ) (old : Pat) :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.AnchorCleanScope k a old) := by
  intro s cs _ T tail st bd m
  obtain ⟨u,bu,uh,clean,rfl⟩ := cs
  obtain ⟨s',bs',⟨v,bv,vh,rfl⟩,sh',sv',copy⟩ :=
    (u.advanceAnchor k).replicate_anchor_cap_owner_tail ⟨u,bu,uh,rfl⟩ T st bd m
  have C := u.anchor_replication_clean k T tail bd (m+1) (uh.symm ▸ clean) copy
  let off := ((u.advanceAnchor k).pre.length+T.length-((u.advanceAnchor k).h-1))*(2^(m+1)-1)
  have pre : v.pre<+:(v.advanceAnchor k).pre++T.map (mapRow (sh (u.advanceAnchor k).h off)) := by
    change v.pre<+:v.anchorPrefix k++_
    rw [EscapeSite.anchorPrefix,List.append_assoc,List.append_assoc]
    exact List.prefix_append ..
  have fit : old.length≤v.pre.length := by
    have le := clean.prefix.length_le
    have h : v.v=u.v+off := by simpa only [off,List.length_append] using (show v.v=u.v+_ from sh')
    have U := u.size
    have V := v.size
    omega
  have cc : CleanAfter d a old v.pre := uh ▸ C.initial (by simpa only [off,List.length_append] using pre) fit
  exact ⟨v.advanceAnchor k,bs',⟨v,bv,vh,cc,rfl⟩,sh',sv',copy⟩

theorem EscapeSite.two_cap_bare_child_clean_scope {d n : ℕ} (s : EscapeSite d n)
    {a : ℕ} {old : Pat} (A : s.AnchorCleanScope 2 a old) (m : ℕ) :
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=a ∧ CleanAfter d a old t.pre ∧
      E (s.olderStemCut 0) (m+1)=some (t.anchorInput 1) := by
  obtain ⟨u,bu,uh,clean,rfl⟩ := A
  obtain ⟨t,bt,th,tv,step⟩ := u.older_bare_anchor_child bu 1 m
  have B : EntriesBounded ((u.advanceAnchor 2).pre++[]) := by
    simp only [List.append_nil]
    exact u.advanceAnchor_endBound 2 bu
  have copy : E (((u.advanceAnchor 2).pre++[])++[nodeRow u.v (((u.advanceAnchor 2).pre++[]).length+1)])
      (m+1)=some (t.anchorInput 1) := by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,
      List.append_nil,show (u.advanceAnchor 2).h=u.v from rfl] using step
  have C := u.anchor_replication_clean 2 [] (by simp [TerminalTail]) B (m+1) (uh.symm ▸ clean) copy
  have pre : t.pre<+:t.anchorInput 1 := by
    simp only [EscapeSite.anchorInput,EscapeSite.anchorPrefix,List.append_assoc]
    exact List.prefix_append ..
  have fit : old.length≤t.pre.length := by
    have le := clean.prefix.length_le
    have U := u.size
    have T := t.size
    omega
  exact ⟨t,bt,th.trans uh,uh ▸ C.initial pre fit,step⟩

theorem EscapeSite.two_cap_earlier_bare_of_clean_scope {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {a : ℕ} {old : Pat} (A : s.AnchorCleanScope 2 a old) (r : ℕ)
    (rank : ∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=a → CleanAfter d a old t.pre →
      ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1)) :
    s.EarlierBareRanks r := by
  intro w k mem y hy v bv eq z reach
  let Inv := anchorCleanScope_controlledCopyInvariant (d:=d) (n:=n) 2 a old
  obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound B w) Inv ⟨s,B,A,rfl⟩ hy
  have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
  have cz := reach.controlled_copy Inv bv (vt.symm ▸ ct)
  have cap : z.AnchorCapOwner 2 a := by
    obtain ⟨u,bu,uh,_,e⟩ := cz
    exact ⟨u,bu,uh,e⟩
  apply (z.two_cap_bare_rank_at_owner cap).mpr
  intro m
  obtain ⟨u,bu,hu,clean,step⟩ := z.two_cap_bare_child_clean_scope cz m
  exact ⟨u,bu,hu,step,rank u bu hu clean⟩

theorem EscapeSite.nonminimal_child_rank_of_clean_archive {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    let j := 2^(k+2)-4
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ s.h<u.h ∧
      u.pre=(s.beforeLastThree j).pre++(s.beforeLastThree j).pureAnchorSpine ∧
      s.afterAnchor (2^(k+2)-1)=(u.advanceAnchor 2).advanceAnchor 1 ∧
      ((∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=u.h →
        CleanAfter d u.h u.pre t.pre → ∀ p : ℕ, t.EarlierBareRanks (2^(p+1)-1)) →
        ∃ p b, E (s.pattern []) (k+2)=some p ∧ HasRankRaw p b) := by
  classical
  have four : 4≤(2:ℕ)^(k+2) := by
    rw [pow_add]
    have w : 0<(2:ℕ)^k := by positivity
    norm_num
    omega
  dsimp only
  obtain ⟨u,bu,eq,_,older,spine⟩ := s.nonminimal_older_owner_above_incoming B (2^(k+2)-4)
  rw [show 2^(k+2)-4+3=2^(k+2)-1 by omega] at eq
  refine ⟨u,bu,older,spine,eq,?_⟩
  intro older
  let t := u.advanceAnchor 2
  have cap : t.AnchorCleanScope 2 u.h u.pre :=
    ⟨u,bu,rfl,CleanAfter.refl _ _ _,rfl⟩
  have bt := u.advanceAnchor_endBound 2 bu
  have L (j : ℕ) : ∃ b, HasRankRaw ((t.advanceAnchor 1).linkReturn (j+1)) b := by
    rw [t.advanceAnchor_one_linkReturn]
    exact (t.pairLinkCut_rank_iff_earlier_bare bt _).mpr
      (t.two_cap_earlier_bare_of_clean_scope bt cap _ older)
  choose f r using L
  have R := (t.advanceAnchor 1).linkReturn_rank.mpr ⟨f,r,rfl⟩
  have step := s.return_anchor (k+2)
  rw [eq] at step
  obtain ⟨p,first,finish⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨p,_,first,(moves_rank_iff finish).mpr R⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.nonminimal_child_rank_of_clean_archive
#print axioms LogicUnity.Lanes.AstraA6.CleanAfter.no_new_middle_address

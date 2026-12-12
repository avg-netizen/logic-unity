import LogicUnity.Lanes.AstraA6.BOAnchorCleanTail
import LogicUnity.Lanes.AstraA6.BOGapThreePrefix

/-! The minimal route also has a fixed fossil and an exact
restriction on the entire suffix. Its only newly archived odd
rows are the three-consecutive-address fives rooted at the fossil
owner. Mixed and stem copies cannot create any other odd row. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def GapTail (d a lo : ℕ) (S : Pat) : Prop :=
  ∀ z∈S, (suitable z.1=false ∨ ∃ v, lo≤v ∧ a<v ∧ z=escapeRollFive a v (v+1) (v+2)) ∧
    ∀ x∈z.1,x≤d+2 ∨ a≤x

theorem GapTail.append {d a lo : ℕ} {S T : Pat} (HS : GapTail d a lo S) (HT : GapTail d a lo T) :
    GapTail d a lo (S++T) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (HS r) (HT r)

theorem GapTail.weaken {d a lo hi : ℕ} {S : Pat} (H : GapTail d a hi S) (le : lo≤hi) :
    GapTail d a lo S := by
  intro r hr
  refine ⟨?_,(H r hr).2⟩
  rcases (H r hr).1 with h|⟨v,Hv,V,E⟩
  · exact Or.inl h
  · exact Or.inr ⟨v,le.trans Hv,V,E⟩

theorem TerminalTail.toGapTail {d a lo : ℕ} {S : Pat} (H : TerminalTail d a S) :
    GapTail d a lo S := fun z hz=>⟨Or.inl (H z hz).1,(H z hz).2⟩

private theorem escapeRollFive_shift_clean {a cut off v : ℕ} (ac : a<cut) (cv : cut≤v) :
    mapRow (sh cut off) (escapeRollFive a v (v+1) (v+2))=
      escapeRollFive a (v+off) (v+off+1) (v+off+2) := by
  simp only [mapRow,escapeRollFive,List.map_cons,List.map_nil,sh,
    if_pos ac,if_neg (by omega : ¬v<cut),if_neg (by omega : ¬v+1<cut),
    if_neg (by omega : ¬v+2<cut),if_neg (by omega : ¬v+2+1<cut)]
  simp only [show v+1+off=v+off+1 by omega,show v+2+off=v+off+2 by omega,
    show v+2+1+off=v+off+2+1 by omega]

private theorem GapTail.shift_at {d a cut off : ℕ} {S : Pat} (H : GapTail d a cut S)
    (dc : d+2<cut) (ac : a<cut) : GapTail d a cut (S.map (mapRow (sh cut off))) := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  obtain ⟨shape,addresses⟩ := H r hr
  refine ⟨?_,?_⟩
  · rcases shape with even|⟨v,cv,av,rfl⟩
    · exact Or.inl (by simpa only [mapRow,suitable,List.length_map] using even)
    · exact Or.inr ⟨v+off,by omega,by omega,escapeRollFive_shift_clean ac cv⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rcases addresses y hy with lo|hi
    · exact Or.inl (by rwa [sh,if_pos (lo.trans_lt dc)])
    · exact Or.inr (by unfold sh; split <;> omega)

private theorem GapTail.suffix_blocks {d a cut : ℕ} {S : Pat} (H : GapTail d a cut S)
    (dc : d+2<cut) (ac : a<cut) (pos : 0<S.length)
    (bd : ∀ r∈S,∀ x∈r.1,x≤cut+S.length) (k : ℕ) :
    GapTail d a cut ((suffixLayout cut S pos bd).blocks cut k) := by
  induction k with
  | zero=>simp [Layout.blocks,GapTail]
  | succ k ih=>
    rw [Layout.blocks]
    exact ih.append (H.shift_at dc ac)

private theorem EscapeSite.widthAnchorBody_clean {d n : ℕ} (u : EscapeSite d n) :
    GapTail d u.h u.v (u.widthAnchorBody []) := by
  intro z hz
  simp only [EscapeSite.widthAnchorBody,templateBlock,templateRows,templateRow,List.append_nil,
    List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  have hv := u.hv
  rcases hz with rfl|rfl|rfl
  · refine ⟨Or.inl (by simp [escapeLink,suitable]),?_⟩
    intro x hx
    simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · refine ⟨Or.inl (by simp [suitable]),?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  · refine ⟨Or.inr ⟨u.v,le_rfl,hv,rfl⟩,?_⟩
    intro x hx
    simp only [escapeRollFive,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega

def GapCleanAfter (d a : ℕ) (old P : Pat) : Prop :=
  ∃ X, P=old++X ∧ GapTail d a old.length X

theorem GapCleanAfter.refl (d a : ℕ) (old : Pat) : GapCleanAfter d a old old :=
  ⟨[],by simp,by simp [GapTail]⟩

theorem GapCleanAfter.prefix {d a : ℕ} {old P : Pat} (H : GapCleanAfter d a old P) : old<+:P := by
  obtain ⟨X,rfl,_⟩ := H
  exact List.prefix_append ..

theorem GapCleanAfter.extend {d a : ℕ} {old P S : Pat}
    (H : GapCleanAfter d a old P) (T : GapTail d a old.length S) : GapCleanAfter d a old (P++S) := by
  obtain ⟨X,rfl,H⟩ := H
  exact ⟨X++S,List.append_assoc _ _ _,H.append T⟩

theorem GapCleanAfter.initial {d a : ℕ} {old P Q : Pat}
    (H : GapCleanAfter d a old P) (qp : Q<+:P) (fit : old.length≤Q.length) :
    GapCleanAfter d a old Q := by
  obtain ⟨S,e,C⟩ := H
  let k := Q.length-old.length
  have E : Q=old++S.take k := by
    calc
      Q = P.take Q.length := List.prefix_iff_eq_take.mp qp
      _ = old++S.take k := by rw [e,List.take_append,List.take_of_length_le fit]
  exact ⟨S.take k,E,fun r hr=>C r (List.mem_of_mem_take hr)⟩

theorem GapCleanAfter.new_suitable_is_fossil_five {d a : ℕ} {old P : Pat}
    (H : GapCleanAfter d a old P) {r : Row × ℕ} (hr : r∈P) (new : r∉old)
    (hs : suitable r.1=true) :
    ∃ v, old.length≤v ∧ a<v ∧ r=escapeRollFive a v (v+1) (v+2) := by
  obtain ⟨S,rfl,H⟩ := H
  have R := (H r ((List.mem_append.mp hr).resolve_left new)).1
  exact R.resolve_left (fun f=>Bool.noConfusion (f.symm.trans hs))

private theorem EscapeSite.gap_replication_clean {d n : ℕ} (u : EscapeSite d n)
    (T : Pat) (tail : TerminalTail d u.v T)
    (B : EntriesBounded (((WidthAnchorRun.emptyChart u).advancedSite 0).pre++T))
    (m : ℕ) {old p : Pat} (H : GapCleanAfter d u.h old u.pre)
    (step : E ((((WidthAnchorRun.emptyChart u).advancedSite 0).pre++T)++
      [nodeRow u.v ((((WidthAnchorRun.emptyChart u).advancedSite 0).pre++T).length+1)]) m=some p) :
    GapCleanAfter d u.h old p := by
  let S := u.widthAnchorBody []++T
  have e : ((WidthAnchorRun.emptyChart u).advancedSite 0).pre++T=u.pre++S := by
    simp only [WidthAnchorRun.advancedSite,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,
      WidthAnchorRun.emptyChart,templateBlocks,List.append_nil,S,List.append_assoc]
  have pos : 0<S.length := by simp [S,u.widthAnchorBody_length]
  have U := u.size
  have bound : ∀ r∈S,∀ x∈r.1,x≤u.v+S.length := by
    intro r hr x hx
    have B := B r (e.symm ▸ List.mem_append_right u.pre hr) x hx
    rw [e,List.length_append] at B
    omega
  obtain rfl : u.pre++(suffixLayout u.v S pos bound).blocks u.v (2^m)=p :=
    Option.some.inj ((E_suffix U (by have := u.dh; have := u.hv; omega) pos bound _ m).symm.trans
      (by simpa only [e] using step))
  have h := u.widthAnchorBody_clean.append ((tail.weaken u.hv.le).toGapTail (lo:=u.v))
  exact H.extend ((h.suffix_blocks (u.dh.trans u.hv) u.hv pos bound (2^m)).weaken
    (H.prefix.length_le.trans (by omega)))

def EscapeSite.GapCleanScope {d n : ℕ} (s : EscapeSite d n) (a : ℕ) (old : Pat) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧
    GapCleanAfter d a old u.pre ∧ s=(WidthAnchorRun.emptyChart u).advancedSite 0

theorem gapCleanScope_controlledCopyInvariant {d n : ℕ} (a : ℕ) (old : Pat) :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.GapCleanScope a old) := by
  intro s cs _ T tail st bd m
  obtain ⟨u,bu,uh,clean,rfl⟩ := cs
  let C (u : EscapeSite d n) := (WidthAnchorRun.emptyChart u).advancedSite 0
  obtain ⟨s',bs',⟨v,bv,vh,rfl⟩,sh',sv',copy⟩ :=
    (C u).replicate_gap_three_tail ⟨u,bu,uh,rfl⟩ T st bd m
  have H := u.gap_replication_clean T tail bd (m+1) (uh.symm ▸ clean) copy
  let off := ((C u).pre.length+T.length-((C u).h-1))*(2^(m+1)-1)
  have pre : v.pre<+:(C v).pre++T.map (mapRow (sh (C u).h off)) := by
    simp only [C,WidthAnchorRun.advancedSite,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,
      WidthAnchorRun.emptyChart,templateBlocks,List.append_nil,List.append_assoc]
    exact List.prefix_append ..
  have fit : old.length≤v.pre.length := by
    have le := clean.prefix.length_le
    have h : v.v=u.v+off := by simpa only [off,List.length_append] using (show v.v=u.v+_ from sh')
    have U := u.size
    have V := v.size
    omega
  have cc : GapCleanAfter d a old v.pre := uh ▸ H.initial (by simpa only [off,List.length_append] using pre) fit
  exact ⟨C v,bs',⟨v,bv,vh,cc,rfl⟩,sh',sv',copy⟩

theorem EscapeSite.gap_three_bare_child_clean_scope {d n : ℕ} (s : EscapeSite d n)
    {a : ℕ} {old : Pat} (A : s.GapCleanScope a old) (m : ℕ) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧ GapCleanAfter d a old u.pre ∧
      (E (s.olderStemCut 0) (m+1)).bind (moves (n+1))=some (u.pattern []) := by
  have B : EntriesBounded s.pre := by
    obtain ⟨u,bu,_,_,rfl⟩ := A
    exact (WidthAnchorRun.emptyChart u).advanced_site_bound bu 0
  obtain ⟨t,bt,⟨u,bu,hu,clean,te⟩,_,_,cp⟩ :=
    gapCleanScope_controlledCopyInvariant a old s A B [] (by simp [TerminalTail])
      (by simpa using s.stable) (by simpa using B) m
  have E : E (s.olderStemCut 0) (m+1)=some t.pre := by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,List.map_nil] using cp
  refine ⟨u,bu,hu,clean,?_⟩
  rw [E,Option.bind_some,te]
  exact (WidthAnchorRun.emptyChart u).empty_archive_normalizes rfl

theorem EscapeSite.gap_three_minimal_child_rank_of_clean_archive {d n : ℕ}
    (s : EscapeSite d n) (B : EntriesBounded s.pre) {a : ℕ} {old : Pat}
    (cap : s.GapCleanScope a old)
    (older : ∀ u : EscapeSite d n, EntriesBounded u.pre → u.h=a →
      GapCleanAfter d a old u.pre → ∃ b, HasRankRaw (u.pattern []) b) :
    ∃ p b, E (s.pattern []) 1=some p ∧ HasRankRaw p b := by
  classical
  have J (j : ℕ) : s.EarlierBareRanks (2^(j+1)-1) := by
    intro w k mem y ymem v bv eq z reach
    let Inv := gapCleanScope_controlledCopyInvariant (d:=d) (n:=n) a old
    obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
      (s.walkPairWord_bound B w) Inv ⟨s,B,cap,rfl⟩ ymem
    have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
    have cz := reach.controlled_copy Inv bv (vt.symm ▸ ct)
    have cap' : z.GapThreeCappedAt a := by
      obtain ⟨u,bu,uh,_,e⟩ := cz
      exact ⟨u,bu,uh,e⟩
    apply (z.gap_three_bare_rank_iff cap').mpr
    intro m
    obtain ⟨u,bu,hu,pu,step⟩ := z.gap_three_bare_child_clean_scope cz m
    exact ⟨u,bu,hu,step,older u bu hu pu⟩
  have L (j : ℕ) : ∃ b, HasRankRaw ((s.advanceAnchor 1).linkReturn (j+1)) b := by
    rw [s.advanceAnchor_one_linkReturn]
    exact (s.pairLinkCut_rank_iff_earlier_bare B _).mpr (J j)
  choose f r using L
  have R := (s.advanceAnchor 1).linkReturn_rank.mpr ⟨f,r,rfl⟩
  have step := s.return_anchor 1
  change (E (s.pattern []) 1).bind (moves (2+n))=some (s.advanceAnchor 1).anchorTerminal at step
  obtain ⟨p,first,finish⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨p,_,first,(moves_rank_iff finish).mpr R⟩

theorem WidthAnchorRun.actual_minimal_restart_rank_of_clean_archive {d n : ℕ}
    (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre) (empty : C.tail=[]) (m : ℕ) :
    let s := (C.after (2^(m+1))).site
    ∃ W : WidthAnchorRun d n, EntriesBounded W.site.pre ∧ W.tail=[] ∧
      s.h=W.site.v+4 ∧
      ((∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=W.site.v →
          GapCleanAfter d W.site.v (W.site.pre++W.site.shiftedFiveSpine) t.pre →
          ∃ b, HasRankRaw (t.pattern []) b) →
        ∃ p b, E (s.pattern []) 1=some p ∧ HasRankRaw p b) := by
  have power : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  obtain ⟨W,bw,ew,eq,cap,gap,spine⟩ := C.empty_restart_shifted_spine B empty (2^(m+1)-2)
  rw [show 2^(m+1)-2+2=2^(m+1) by omega] at eq cap gap
  dsimp only
  refine ⟨W,bw,ew,gap,?_⟩
  intro older
  let u := (W.advance 1).site
  let s := (C.after (2^(m+1))).site
  have zero : (W.advance 1).tail=[] := by
    change W.tail.map _=[]
    simp [ew]
  have eu : W.advance 1=WidthAnchorRun.emptyChart u :=
    WidthAnchorRun.same_site_tail rfl zero
  have eq' : s=(WidthAnchorRun.emptyChart u).advancedSite 0 := by
    dsimp only [s]
    rw [eq]
    exact congrArg (fun U : WidthAnchorRun d n=>U.advancedSite 0) eu
  have bu : EntriesBounded u.pre := W.advanced_site_bound bw 1
  have bs : EntriesBounded s.pre := eq'.symm ▸ (WidthAnchorRun.emptyChart u).advanced_site_bound bu 0
  exact s.gap_three_minimal_child_rank_of_clean_archive bs
    ⟨u,bu,rfl,GapCleanAfter.refl _ _ _,eq'⟩ (fun t bt ht cl=>by
      change GapCleanAfter d W.site.v (W.advance 1).site.pre t.pre at cl
      rw [spine] at cl
      exact older t bt ht cl)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.actual_minimal_restart_rank_of_clean_archive
#print axioms LogicUnity.Lanes.AstraA6.GapCleanAfter.new_suitable_is_fossil_five

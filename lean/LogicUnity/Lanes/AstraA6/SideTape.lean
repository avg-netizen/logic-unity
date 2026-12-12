import LogicUnity.Lanes.AstraA6.FourBoundary
import LogicUnity.Lanes.AstraA6.OlderOuterPositiveStems

/-! Actual side exits retain complete marked packets, including the mixed
word and stem count used in each positive copy. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

private def endsInStem (w : List ℕ) (xs : List ArchiveMark) : Prop :=
  ∃ ys, xs = ys ++ [ArchiveMark.mk w 1]

private theorem stemLeaves_marked (g : FossilPacketMode) (u : EscapeSite d n) (B : EntriesBounded u.pre)
    (w : List ℕ) {k : ℕ} {t : EscapeSite d n} (xs : List ArchiveMark)
    (P : ∀ m ∈ xs, m.Proper) (last : 0 < k ∨ endsInStem w xs)
    (h : t ∈ ((g.cap (g.archiveTape u xs)).walkPairWord w).olderStemLeaves k) :
    ∃ ys, (∀ m ∈ ys, m.Proper) ∧ endsInStem w ys ∧
      t = (g.cap (g.archiveTape u ys)).walkPairWord w := by
  induction k generalizing xs with
  | zero => exact ⟨xs,P,last.resolve_left (by omega),h⟩
  | succ k ih =>
    obtain ⟨j,z,⟨_,q,e,mv⟩,leaf⟩ := h
    let ys := xs ++ List.replicate (2^(j+1)-1) (ArchiveMark.mk w (k+1))
    have copy := (g.archiveTape_pushStem u xs B w k j).1
    change _ = some (((g.cap (g.archiveTape u ys)).walkPairWord w).olderStemCut k) at copy
    rw [e,Option.bind_some,mv] at copy
    have eq := EscapeSite.olderStemCut_injective k (Option.some.inj copy)
    rw [eq] at leaf
    have proper : ∀ m ∈ ys, ArchiveMark.Proper m := by
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact P m hm
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
        exact Or.inr (Nat.succ_pos _)
    have pos : 0 < (2:ℕ)^(j+1)-1 := by
      rw [pow_succ]
      have := Nat.two_pow_pos j
      omega
    obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have ending : 0 < k ∨ endsInStem w ys := by
      by_cases h : 0 < k
      · exact Or.inl h
      obtain rfl : k = 0 := by omega
      refine Or.inr ⟨xs ++ List.replicate q ⟨w,1⟩,?_⟩
      simp only [ys,hq,List.replicate_succ',List.append_assoc]
    exact ih ys proper ending leaf

private theorem bareReach_marked (g : FossilPacketMode) (u : EscapeSite d n) (B : EntriesBounded u.pre)
    {a z : EscapeSite d n} {w : List ℕ} (R : MixedBareReach a w z)
    (xs : List ArchiveMark) (P : ∀ m ∈ xs, m.Proper) (last : endsInStem w xs)
    (eq : a = g.cap (g.archiveTape u xs)) :
    ∃ ys, (∀ m ∈ ys, m.Proper) ∧ endsInStem [] ys ∧ z = g.cap (g.archiveTape u ys) := by
  induction R generalizing xs with
  | stop h => exact ⟨xs,P,h ▸ last,eq⟩
  | @step a w x next z h rest ih =>
    rcases List.eq_nil_or_concat' w with rfl | ⟨p,r,rfl⟩
    · exact False.elim h
    · obtain ⟨j,v,q,tail,k,_,_,_,e,mv,branch,rfl,leaf⟩ := (a.mixedNext_snoc x p next r).mp h
      let ys := xs ++ List.replicate (2^(j+1)-1) (ArchiveMark.mk (p++[r]) 0)
      have copy := (g.archiveTape_pushOuter u xs B p r j).1
      change _ = some (((g.cap (g.archiveTape u ys)).walkPairWord p).outerPost r) at copy
      rw [eq] at e
      rw [e,Option.bind_some,mv] at copy
      have ve := EscapeSite.walkPairWord_injective p (EscapeSite.outerPost_injective r (Option.some.inj copy))
      rw [ve] at leaf
      have proper : ∀ m ∈ ys, ArchiveMark.Proper m := by
        intro m hm
        rcases List.mem_append.mp hm with hm | hm
        · exact P m hm
        · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
          exact Or.inl (by simp)
      obtain ⟨ts,pt,lt,xt⟩ := stemLeaves_marked g u B (p++tail) ys proper
        (.inl (EscapeSite.outerBranches_stems_pos branch)) leaf
      exact ih ts pt lt (EscapeSite.walkPairWord_injective _ xt)

/-- Every bare exit above a cap has a literal tape of proper marks
at the original caller, ending with the empty word and exactly one stem. -/
theorem bareExit_unit (g : FossilPacketMode) (u : EscapeSite d n) (B : EntriesBounded u.pre)
    {z : EscapeSite d n} (h : (g.cap u).BareExit z) :
    ∃ xs : List ArchiveMark,
      (∀ m ∈ xs ++ [⟨[],1⟩], m.Proper) ∧ z = g.cap (g.archiveTape u (xs ++ [⟨[],1⟩])) := by
  obtain ⟨_,w,_,mem,y,hy,v,_,eq,path⟩ := h
  obtain ⟨xs,P,last,e⟩ := stemLeaves_marked g u B w [] (by simp)
    (.inl ((g.cap u).pairLinkReturns_olderStemCut_pos mem)) hy
  obtain ⟨ys,Q,⟨ts,rfl⟩,ze⟩ := bareReach_marked g u B path xs P last
    (EscapeSite.walkPairWord_injective w (eq.symm.trans e))
  exact ⟨ts,Q,ze⟩

theorem bareExit_marked (g : FossilPacketMode) (u : EscapeSite d n) (B : EntriesBounded u.pre)
    {z : EscapeSite d n} (h : (g.cap u).BareExit z) :
    ∃ (xs : List ArchiveMark) (w : List ℕ) (k : ℕ),
      (∀ m ∈ xs ++ [⟨w,k+1⟩], m.Proper) ∧ z = g.cap (g.archiveTape u (xs ++ [⟨w,k+1⟩])) := by
  obtain ⟨xs,p,e⟩ := bareExit_unit g u B h
  exact ⟨xs,[],0,p,e⟩

/-- Every actual side exit is a translated four-row base followed by
complete three-row packets with the exact proper archive marks. -/
theorem EscapeSite.SideExit.marked {s t : EscapeSite d n} {j : ℕ}
    (H : s.SideExit j t) (B : EntriesBounded s.pre) :
    let W := s.beforeLastThree (2^(j+2)-4)
    ∃ (a : EscapeSite d n) (xs : List ArchiveMark) (w : List ℕ) (k : ℕ),
      EntriesBounded a.pre ∧ (W.advanceAnchor 3).ActiveShift a ∧
      (∀ m ∈ xs ++ [⟨w,k+1⟩], m.Proper) ∧
      t = anchors.archiveTape a (xs ++ [⟨w,k+1⟩]) := by
  let W := s.beforeLastThree (2^(j+2)-4)
  let u := W.advanceAnchor 3
  obtain ⟨v,_,_,bv,exit,hv,_,_,path⟩ := H
  have bu := W.advanceAnchor_endBound 3 (s.beforeLastThree_bounded B _)
  obtain ⟨ys,w,k,P,e⟩ := bareExit_marked anchors u bu exit
  let xs := ys ++ [ArchiveMark.mk w (k+1)]
  have ev : v = anchors.archiveTape u xs := by
    have ep := congrArg EscapeSite.pre e
    rw [anchors.cap_pre,anchors.cap_pre] at ep
    have last : v.v = (anchors.archiveTape u xs).v := by
      simpa only [cap_h] using congrArg EscapeSite.h e
    have owner : v.h = (anchors.archiveTape u xs).h := by simpa using hv
    rw [owner,last] at ep
    exact EscapeSite.ext_pre_h (List.append_cancel_right ep) owner
  obtain ⟨_,a,ba,shift,eq⟩ := path.lift_base bv
    (anchors.frame.tape_copy xs u.activeShift_copy) ⟨u,bu,.refl u,ev⟩
  exact ⟨a,ys,w,k,ba,shift,P,eq⟩

/-- A tape whose last mark has a positive stem count ends in tag 3.
Neither exposed three-row packet ends in this tag. -/
theorem archiveTape_stem_unexposed (g : FossilPacketMode) (a : EscapeSite d n) (xs : List ArchiveMark)
    (w : List ℕ) (k : ℕ) :
    ¬ Exposed (g.archiveTape a (xs ++ [⟨w,k+1⟩])) := by
  rintro ⟨mode,u,_,e⟩
  have tags := congrArg (fun x : EscapeSite d n => x.pre.getLast?.map Prod.snd) e
  rw [g.archiveTape_snoc] at tags
  change (((g.cap (g.archiveTape a xs)).walkPairWord w).olderStems (k+1)).getLast?.map
    Prod.snd = (mode.cap u).pre.getLast?.map Prod.snd at tags
  rw [EscapeSite.olderStems,mode.cap_pre] at tags
  cases mode <;>
    simp [fixedStemRows,front,anchorOnlyBlock,templateBlocks,templateBlock,templateRows,
      escapeAnchor,escapeRollFive,List.getLast?_append] at tags

private theorem archiveTape_span (a : EscapeSite d n) (xs : List ArchiveMark) :
    (anchors.archiveTape a xs).v = a.v + (xs.map (fun m => 3+pairWordWidth m.word+m.stems)).sum := by
  induction xs using List.reverseRecOn with
  | nil => simp [FossilPacketMode.archiveTape,ArchiveFrame.archiveTape]
  | append_singleton xs m ih =>
    rw [anchors.archiveTape_snoc,anchors.archivePacket_v,ih,List.map_append,List.sum_append]
    simp
    omega

/-- Every actual side exit is already an unexposed long leaf.
Its last marked packet ends in at least one older stem. -/
theorem EscapeSite.SideExit.marked_boundary {s t : EscapeSite d n} {j : ℕ}
    (H : s.SideExit j t) (B : EntriesBounded s.pre) :
    let W := s.beforeLastThree (2^(j+2)-4)
    ∃ (a : EscapeSite d n) (xs : List ArchiveMark) (w : List ℕ) (k : ℕ),
      EntriesBounded a.pre ∧ (W.advanceAnchor 3).ActiveShift a ∧
      (∀ m ∈ xs ++ [⟨w,k+1⟩], m.Proper) ∧
      t = anchors.archiveTape a (xs ++ [⟨w,k+1⟩]) ∧
      ¬ Exposed t ∧ ¬ t.FourSpine ∧ 4 < t.v-t.h := by
  let W := s.beforeLastThree (2^(j+2)-4)
  obtain ⟨a,xs,w,k,ba,ha,P,rfl⟩ := H.marked B
  let u := anchors.archiveTape a (xs ++ [⟨w,k+1⟩])
  have spanA : a.v - a.h = 4 := by
    obtain ⟨off,_,e⟩ := ha
    change a.activeRows = (W.advanceAnchor 3).activeRows.map _ at e
    have len := congrArg List.length e
    simp only [EscapeSite.activeRows,List.length_drop,List.length_map] at len
    have size := (W.advanceAnchor 3).size
    have count : (W.advanceAnchor 3).v = W.v + 4 := by
      change ((EscapeSite.fourFrame false).cap W).v = _
      exact (EscapeSite.fourFrame false).cap_v W
    rw [count] at size
    rw [show (W.advanceAnchor 3).h = W.v from rfl] at len
    have := W.dh
    have := W.hv
    have := a.size
    have := a.dh
    omega
  have long : 4 < u.v-u.h := by
    dsimp only [u]
    rw [anchors.archiveTape_h,archiveTape_span,List.map_append,List.sum_append]
    simp
    omega
  refine ⟨a,xs,w,k,ba,ha,P,rfl,archiveTape_stem_unexposed anchors a xs w k,?_,long⟩
  change ¬ u.FourSpine
  rintro ⟨v,r,_,shape⟩
  rcases shape with eq|eq <;>
    have len := congrArg List.length eq <;>
    rw [EscapeSite.activeRows,List.length_drop,List.length_map] at len <;>
    change _ = 4 at len <;>
    have := u.size <;>
    have := u.dh <;>
    omega

/-- Once a side exit has completed its required peels, there is
no further step in the original four-row reduction. -/
theorem EscapeSite.SideExit.path_eq {s t : EscapeSite d n} {j : ℕ}
    (H : s.SideExit j t) (B : EntriesBounded s.pre)
    {x : FossilPacketMode × EscapeSite d n}
    (path : Relation.ReflTransGen FourStep x (.anchors,t)) :
    x = (.anchors,t) := by
  obtain ⟨_,_,_,_,_,_,_,_,ne,nf,_⟩ := H.marked_boundary B
  have stops {y : FossilPacketMode × EscapeSite d n} (e : FourStep y (.anchors,t)) : False := by
    cases e with
    | old e =>
      cases e with
      | pop b _ => exact ne ⟨_,_,b,rfl⟩
    | @block a _ _ _ five _ F _ _ _ _ _ _ =>
      obtain ⟨off,owner,rows⟩ := F
      exact nf ⟨a,off,owner,by cases five; exact Or.inr rows; exact Or.inl rows⟩
  exact path.head_induction_on (motive := fun y _ => y = (.anchors,t))
    rfl (fun step _ eq => (stops (eq ▸ step)).elim)

end LogicUnity.Lanes.AstraA6

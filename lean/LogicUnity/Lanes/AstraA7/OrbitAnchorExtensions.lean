import LogicUnity.Lanes.AstraA7.OrbitReflectedSpine

/-! Extend a predecessor-anchored reflected history
by translated roots and nodes. No certificate here
treats a moved face as a four-entry pair. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawThreePairFirst
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {i j k n : ℕ} {S D : Pat} {d : Deck}

theorem AnchorHead.append {l : Site} (h : AnchorHead l S) (D : Pat) :
    AnchorHead l (S++D) := by
  obtain ⟨r,T,rfl,e⟩ := h
  exact ⟨r,T++D,rfl,e⟩

theorem anchored_root_sound (q : AnchorRich (.up d) S) (ad : d.c+S.length=j) :
    AnchorSound (.up d) (S++[rowRoot (.up d) j]) := by
  have a := q.get
  have p := q.pos
  refine ⟨a.anchor.append _,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.safe x h
    obtain rfl := List.mem_singleton.mp h
    have hb := d.hb
    have bc := d.bc
    simp [rowRoot,translated,row,suitable,gapHi,Site.h,Site.b,Site.c];omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.high x h
    obtain rfl := List.mem_singleton.mp h
    exact fun _=>le_rfl
  intro D eq saved
  rw [←List.append_assoc]
  apply Red.step
  intro U _ u v s
  rw [←List.append_assoc] at v s
  have br := root_copy (saved.get d.hh d.hb).1 ((d.M.high _).trans_lt d.hh) d.hb u eq
    (Z:=U++(D++S)) (by rw [←List.append_assoc];exact List.prefix_append ..) v s
  have k := (q.stem.child (show Persistent d.M.world from d.M.per)
    (acted saved d.hh d.hb d.bc.le (by omega : d.c < j)) ad).get saved eq
  apply single _ (by rw [←List.append_assoc];exact br)
  exact fun _=>⟨_,by simp only [List.append_assoc,tr],k⟩

theorem AnchorRich.root_at_saved (q : AnchorRich (.up d) S) (ad : d.c+S.length=j) :
    AnchorRich (.up d) (S++[rowRoot (.up d) j]) := by
  intro o f a t
  cases o with
  | start => exact False.elim a.prev
  | up e =>
    have hj : d.c ≤ j := by omega
    have move : Tail j f := t.after hj
    rw [tr_add,show tr f [rowRoot (.up d) j]=[rowRoot (.up e) (f j)] by
      simp [tr,rowRoot,translated,row,mapRow,a.h,a.b,a.c,move.add]]
    apply anchored_root_sound (q.map a t)
    have dc : f d.c=e.c := a.c
    have len := (show Tail d.c f from t).add S.length
    rw [tr_len,←dc,←len,ad]

theorem stripeGroup_exact (n : ℕ) :
    groupRows 21 23 24 n=[spine25[24]]++RawTransientClosure.copies 26 [stripe 26] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : groupWord (n+1)=groupWord n++[.ptr 3] := by
      simp [groupWord,List.replicate_add]
    calc
      groupRows 21 23 24 (n+1)=groupRows 21 23 24 n++[stripe (26+n)] := by
        rw [groupRows,e,Frames.append,rows,rows]
        simp [groupRows,groupWord,stripe,row]
        omega
      _ = _ := by
        rw [ih,RawTransientClosure.copies,←List.append_assoc]
        have tail : ([stripe 26] : Pat).map (mapRow (sh 26 (([stripe 26] : Pat).length*n)))=
            [stripe (26+n)] := by simp [stripe,mapRow,sh]; omega
        rw [tail]

/-- The complete family of initial stripe children
has a reflected block at the actual address-24
face world. This uses the existing uniform Panel
interpreter, with the new moved face as its stem. -/
theorem spine_expanded_has_reflected_block (n : ℕ) :
    Red spineDeck24.M.world spineDeck24.x 21 23
      ([spine25[22]]++([spine25[23],spine25[24]]++RawTransientClosure.copies 26 [stripe 26] n)) := by
  let l : Level spineDeck24.M.world :=
    ⟨spineDeck24.x,21,23,24,spineDeck24.hh,spineDeck24.hb,spineDeck24.bc⟩
  have stem := (panel_group (show Persistent spineDeck24.M.world from spineDeck24.M.per) l n).get spine_anchor24.stem (by decide)
  have u : Block spineDeck24.M.world spineDeck24.x 21 23 [spine25[22]] :=
    sampled_marked_node spineMark19 21 23
  have red := ((stem.get u (by decide)).get spineDeck24.hh spineDeck24.hb).2
  change Red spineDeck24.M.world spineDeck24.x 21 23
    ([spine25[22]]++([spine25[23]]++groupRows 21 23 24 n)) at red
  rw [stripeGroup_exact n,←List.append_assoc [spine25[23]]] at red
  exact red

#print axioms AnchorRich.root_at_saved

#print axioms spine_expanded_has_reflected_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

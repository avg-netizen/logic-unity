import LogicUnity.CrossRepo.DeepRequestsPair

/-! Every move of the request grammar is a positive number of actual M calls
(generated from `DeepItemsMoves`). One call for the unit, marker, copy-head and request
captures, four for a pair. -/
namespace LogicUnity.CrossRepo.DeepRequests
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

private theorem one_step {P Q : Pat} (hk : Raw.case P = .M) (hM : M P = some Q) :
    moves 1 P = some Q := by
  simp [moves,hk,hM]

private theorem of_copyStep {z} {u : Term z} {c : Cursor} {P : Pat}
    (cs : CopyStep P (c.read u)) (hc : Shaped z c) (hp : Stable c.front) :
    ∃ n, 0 < n ∧ moves n P = some (c.read u) :=
  ⟨1,Nat.one_pos,
    one_step cs.1 (M_of_triv cs.2 (fun r hr hs => by simpa using u.stable hc hp [] _ hr hs))⟩

theorem Placed.inner {fs : List Cap} {own : Form} {A : ℕ → Prop} {c : Cursor}
    (hc : Placed z fs own A c) (hne : fs ≠ []) : z = .items ∨ z = .forest ∨ z = .body := by
  cases z with
  | roots => exact (hne (List.length_eq_zero_iff.1 (hc.len ▸ by simp [hc.zoned.top (.inl rfl)]))).elim
  | kids => exact (hne (List.length_eq_zero_iff.1 (hc.len ▸ by simp [hc.zoned.top (.inr rfl)]))).elim
  | items => exact .inl rfl
  | forest => exact .inr (.inl rfl)
  | body => exact .inr (.inr rfl)

theorem Term.Move.raw {z} {fs : List Cap} {own : Form} {t u : Term z} (h : Term.Move fs own t u)
    {A : ℕ → Prop} {c : Cursor} (hc : Placed z fs own A c) (ht : t.Ok A fs.length)
    (hp : Stable c.front) :
    ∃ n, 0 < n ∧ moves n (c.read t) = some (c.read u) := by
  have hsh := Shaped.of_zoned hc.zoned
  induction h generalizing A c with
  | @node z fs own i k k' h ih =>
    simp only [Cursor.read_node]
    exact ih (hc.node i) ht.2 (stable_enter_node (i.stable hsh hp)) (Shaped.of_zoned (hc.node i).zoned)
  | @req z fs own r i k k' h ih =>
    have hne : fs ≠ [] := fun e => by have := (hc.chain r ht.1).1; simp [e] at this
    have hz : z ≠ .roots := by
      rcases hc.inner hne with e | e | e <;> rw [e] <;> simp
    simp only [Cursor.read_req]
    exact ih (hc.req hz ht.1 i) ht.2.2 (stable_enter_even (i.stable hsh hp) (.inr (.inr ⟨r,rfl⟩)))
      (Shaped.of_zoned (hc.req hz ht.1 i).zoned)
  | @unit fs own i l l' h ih =>
    simp only [Cursor.read_unit]
    have hl : l.Ok A (fs ++ [(⟨own,i⟩ : Cap)]).length := by simpa using ht.2
    exact ih (hc.unit i ht.1) hl (stable_enter_even (i.stable hsh hp) (.inl rfl))
      (Shaped.of_zoned (hc.unit i ht.1).zoned)
  | @mark fs own l b b' h ih =>
    simp only [Cursor.read_mark]
    exact ih (hc.mark l) ht.2 (stable_enter_mark hsh (l.stable hsh hp)) (Shaped.of_zoned (hc.mark l).zoned)
  | @deep fs own b k k' h ih =>
    simp only [Cursor.read_copy]
    exact ih (hc.copy b) ht.2 (stable_enter_even (b.stable hsh hp) (.inr (.inl rfl)))
      (Shaped.of_zoned (hc.copy b).zoned)
  | @unit0 fs own i =>
    obtain ⟨o,rfl,hform,hgood,hown⟩ := hc.items rfl
    have hlen : o.st.length = fs.length := hc.len
    have capt : o.Capt i A := ⟨by rw [hlen]; exact ht.1,hgood,fun x hx => hown x (hform ▸ hx)⟩
    have cs := (Owner.Request.unit (o := o) (i := i)).raw capt (P := o.cursor.read i) []
      (by rw [List.append_nil]; exact o.read_source i)
    have tg := o.material_at i capt o.cursor [] (by simp [Owner.cursor]) i (.inl rfl)
    simp only [List.length_nil,Term.lift_zero] at tg
    have rd : o.cursor.read (.unit i .nil) = o.cursor.read i ++ [Owner.Request.unit.row (o := o) (i := i)] := by
      rw [Cursor.read_unit,Cursor.read_nil,Cursor.enter_front]; rfl
    rw [rd,← hform]
    exact of_copyStep (u := Term.X o.form i i) (c := o.cursor) (by rw [tg]; exact cs) hsh hp
  | @mark0 gs F own l =>
    obtain ⟨gs',F',o,B,hfs,hcur,hform,hcapt⟩ := hc.forest rfl
    obtain ⟨rfl,hF⟩ := List.append_inj' hfs rfl
    obtain rfl := List.singleton_inj.1 hF
    subst hcur
    have hlen : o.st.length = gs.length := by
      have := hc.len; simp [Owner.enter_unit_st] at this; omega
    have hcj : o.cut F.list < (o.cursor.enter .unit F.list.word).addr l.word := by
      simp only [Cursor.addr]; rw [Cursor.enter_start]; unfold Owner.cut; omega
    let r := Owner.Request.mark (o := o) (i := F.list) _ hcj
    let mid := Head.unit.row o.cursor.e o.cursor.st (o.cut F.list) ::
      l.word.emit (o.cursor.enter .unit F.list.word).e (o.cursor.enter .unit F.list.word).st
        (o.cursor.enter .unit F.list.word).start
    have he : (o.cursor.enter .unit F.list.word).read l =
        (base ++ o.before) ++ o.material F.list o.parent o.idx ++ mid := by
      rw [Cursor.read_eq,Cursor.enter_front,show base ++ o.cursor.extra F.list.word =
        o.cursor.read F.list from rfl,o.read_source]
      simp [mid,List.append_assoc]; rfl
    have cs := r.raw hcapt mid he
    have rd : (o.cursor.enter .unit F.list.word).read (.mark l .nil) =
        (o.cursor.enter .unit F.list.word).read l ++ [r.row] := by
      rw [Cursor.read_mark,Cursor.read_nil,Cursor.enter_front]; rfl
    have tg := o.material_at F.list hcapt (o.cursor.enter .unit F.list.word) [o.frame F.list] rfl l
      (.inr (.inl rfl))
    simp only [List.length_singleton] at tg
    rw [rd,← hform,← hlen]
    exact of_copyStep (by rw [tg]; exact cs) hsh hp
  | @copy gs F own b =>
    obtain ⟨gs',F',o,l,B,hfs,hcur,hform,hcapt⟩ := hc.body rfl
    obtain ⟨rfl,hF⟩ := List.append_inj' hfs rfl
    obtain rfl := List.singleton_inj.1 hF
    subst hcur
    have hds : ((o.cursor.enter .unit F.list.word).enter .mark l.word).st = o.st ++ [o.frame F.list] := rfl
    have hlen : o.st.length = gs.length := by
      have := hc.len; rw [hds] at this; simp at this; omega
    let c1 := o.cursor.enter .unit F.list.word
    let d := c1.enter .mark l.word
    have hca : o.cut F.list < c1.addr l.word := by
      simp only [c1,Cursor.addr]; rw [Cursor.enter_start]; unfold Owner.cut; omega
    have haj : c1.addr l.word < d.addr b.word := by
      show c1.addr l.word < d.start + b.word.size
      rw [show d.start = c1.addr l.word + 1 from Cursor.enter_start ..]; omega
    let r := Owner.Request.copy (o := o) (i := F.list) _ _ hca haj
    let mid := Head.unit.row o.cursor.e o.cursor.st (o.cut F.list) ::
      (l.word.emit c1.e c1.st c1.start ++ Head.mark.row c1.e c1.st (c1.addr l.word) ::
        b.word.emit d.e d.st d.start)
    have he : d.read b = (base ++ o.before) ++ o.material F.list o.parent o.idx ++ mid := by
      rw [Cursor.read_eq,Cursor.enter_front,show base ++ c1.extra l.word = c1.read l from rfl,
        Cursor.read_eq,Cursor.enter_front,show base ++ o.cursor.extra F.list.word =
        o.cursor.read F.list from rfl,o.read_source]
      simp [mid,List.append_assoc]; rfl
    have cs := r.raw hcapt mid he
    have rd : d.read (.copy b .nil) = d.read b ++ [r.row] := by
      rw [Cursor.read_copy,Cursor.read_nil,Cursor.enter_front]; rfl
    have tg := o.material_at F.list hcapt d [o.frame F.list] rfl b (.inr (.inr rfl))
    simp only [List.length_singleton] at tg
    change ∃ n, 0 < n ∧ moves n (d.read _) = some (d.read _)
    rw [rd,← hform,← hlen]
    exact of_copyStep (by rw [tg]; exact cs) hsh hp
  | @reqLeaf z fs own r i hr =>
    obtain ⟨o,B,hform,hst,hlook,⟨mid0,hmid⟩,hcapt⟩ := hc.frames r hr
    have hz := hc.inner (List.ne_nil_of_length_pos (by omega))
    obtain ⟨-,-,-,hcc⟩ := hc.chain r ht.1
    rw [hlook] at hcc
    have hrl : r < c.st.length := hc.len ▸ hr
    have hostl : o.st.length = r := by rw [hst,List.length_take]; omega
    have haj : c.e.p < c.addr i.word := hc.zoned.lt_start.trans_le (c.addr_ge _)
    let rq := Owner.Request.copy (o := o) (i := (fs[r]'hr).list) c.e.p (c.addr i.word) hcc haj
    have he : c.read i = (base ++ o.before) ++ o.material (fs[r]'hr).list o.parent o.idx ++
        (mid0 ++ i.word.emit c.e c.st c.start) := by
      rw [Cursor.read_eq,← hmid,o.read_source]; simp [List.append_assoc]
    have cs := rq.raw hcapt _ he
    have rd : c.read (.req r i .nil) = c.read i ++ [rq.row] := by
      rw [Cursor.read_req,Cursor.read_nil,Cursor.enter_front]
      show _ ++ [reqRow (look c.st r) c.e.p (c.addr i.word)] = _
      rw [hlook]; rfl
    have hY : c.st = o.st ++ c.st.drop r := by rw [hst,List.take_append_drop]
    have tg := o.material_at (fs[r]'hr).list hcapt c (c.st.drop r) hY i hz
    have e1 : (c.st.drop r).length = fs.length - r := by simp [hc.len]
    rw [e1,hostl,hform] at tg
    rw [rd]
    exact of_copyStep (by rw [tg]; exact cs) hsh hp
  | @om fs own i =>
    obtain ⟨o,rfl,hform,hgood,hown⟩ := hc.items rfl
    have hlen : o.st.length = fs.length := hc.len
    have capt : o.Capt i A := ⟨by rw [hlen]; exact ht,hgood,fun x hx => hown x (hform ▸ hx)⟩
    have hU : Stable (o.cursor.enter .unit i.word).front := stable_enter_even (i.stable hsh hp) (.inl rfl)
    refine ⟨4,by decide,?_⟩
    have h := Pair.four_moves_forest o i capt hU
    rw [h]; unfold Pair.target; rw [hform,hlen]
  | @kf gs F own =>
    obtain ⟨gs',F',o,B,hfs,hcur,hform,hcapt⟩ := hc.forest rfl
    obtain ⟨rfl,hF⟩ := List.append_inj' hfs rfl
    obtain rfl := List.singleton_inj.1 hF
    subst hcur
    have hlen : o.st.length = gs.length := by
      have := hc.len; simp [Owner.enter_unit_st] at this; omega
    refine ⟨4,by decide,?_⟩
    have h := Pair.four_moves_forest o F.list hcapt hp
    rw [← Cursor.read_unit_kf] at h
    simp only [Pair.target,Cursor.read_unit] at h
    rw [hform,hlen] at h
    exact h

end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Term.Move.raw

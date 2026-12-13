import LogicUnity.Lanes.AstraA8.HistoryLiveInnovationArchive

/-! Internal activation is different from rewiring an
old archive. The former consumes earlier input slots.
In Six the sum of live earlier roles and arity, with
live count as tiebreaker, pays for that activation. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ : List ℕ} {W K C Z : Pat} {q t r : R} {g : ℕ→ℕ} {i : ℕ}

def liveMass (Γ : List ℕ) (W : Pat) (q : R) : ℕ :=
  (liveLowerReceipts Γ W q).card+arity q

def LiveMassDescends (Γ : List ℕ) (W : Pat) (q : R)
    (Δ : List ℕ) (Z : Pat) (r : R) : Prop :=
  liveMass Δ Z r < liveMass Γ W q ∨
    (liveMass Δ Z r≤liveMass Γ W q ∧
      (liveLowerReceipts Δ Z r).card < (liveLowerReceipts Γ W q).card)

private theorem native_head_mem (fit : t.2+2≤t.1.length) : hd t∈t.1 := by
  unfold hd
  rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

private theorem native_source_mem (fit : t.2+2≤t.1.length) (len : 3≤t.1.length) :
    src t∈t.1 := by
  unfold src cutLo fromEnd
  split <;> rw [List.getD_eq_getElem _ _ (by omega)] <;> exact List.getElem_mem _

theorem moving_arity_pos (_row : RowAt i r) (high : 3≤hd r) (moves : hd r < src r) :
    0 < arity r := by
  by_contra! no
  have zero : arity r=0 := by omega
  have e : src r=cutLo r := if_neg (by omega)
  rw [e] at moves
  change hd r < r.1.getD (arity r) 0 at moves
  rw [zero,←head_getD] at moves
  exact moves.false

/-- The forward output uses a literal input interval
of the caller. The reminted terminal's arity and
the earlier palette of its head share that budget. -/
theorem sparse_forward_interval_budget
    (row : RowAt (W.length+1) q) (high : 3≤hd q) (head : hd q∈Γ)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1))
    (support : OnRows (Dom q) (C++[t]))
    (tag : RowAt i (mapRow (g∘act q) t))
    (notEarlier : g (hd q)≤hd (mapRow (g∘act q) t))
    (moves : hd (mapRow (g∘act q) t) < src (mapRow (g∘act q) t))
    (oldSrc : src t < cutLo q) :
    ∃ a b, a < b∧ b < arity q ∧ hd t=q.1.getD a 0 ∧
      hd (mapRow (g∘act q) t)=g (act q (q.1.getD a 0)) ∧
      arity (mapRow (g∘act q) t)+(Worlds.earlierHeadPalette q a g).toFinset.card≤b := by
  have F := move.ren_comp pin (act_ren row high)
  have len := tag.nontrivial
  have fits := tag.step_fits
  simp only [mapRow,List.length_map] at len fits
  have on := mapped_keep (Γ:=Γ) (n:=W.length) (f:=act q) support t (by simp)
  have h := on _ (native_head_mem fits)
  have s := on _ (native_source_mem fits len)
  have inc := tag.increasing
  change List.Pairwise (·<·) (t.1.map (g∘act q)) at inc
  rw [List.pairwise_map] at inc
  have ord : List.Pairwise (·<·) t.1 := by
    apply inc.imp_of_mem
    intro a b ma mb lt
    exact (F.cmp (on _ ma) (on _ mb)).mp lt
  have notOld : hd q≤hd t := by
    by_contra! e
    rw [F.head] at notEarlier
    change g (hd q)≤g (act q (hd t)) at notEarlier
    have e0 := Loose.fix row e
    rw [e0] at notEarlier
    exact notEarlier.not_gt (move.lt (e0 ▸ h.2) (.inr (.inl head)) e)
  rw [F.head,F.src _ h] at moves
  have nativeMove := (F.cmp h s).mp moves
  obtain ⟨a,b,ab,bq,hEq,_,count⟩ :=
    Worlds.relay_arity_and_palette_budget (g:=g) row high ord fits len notOld nativeMove oldSrc (support _ (by simp))
  refine ⟨a,b,ab,bq,hEq,?_,?_⟩
  · rw [F.head,hEq]
    rfl
  simpa only [arity,mapRow,List.length_map] using count

/-- A copied earlier-live role above the old head
comes from an input strictly behind the forward
relay's named head. This is a statement about any
used field of a copied row, not just its own head. -/
theorem a_copied_field_uses_earlier_palette
    (row : RowAt (W.length+1) q) (high : 3≤hd q) (head : hd q∈Γ)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (support : OnRows (Dom q) (C++[t])) {a : ℕ} (aQ : a < arity q)
    (anchor : Names Γ (W.length+1) ((C++[t]).map (mapRow (act q))) (act q (q.1.getD a 0)))
    {y : ℕ} (lo : g (hd q)≤y) (hi : y < g (act q (q.1.getD a 0)))
    {r : R} (mr : r∈C.map (mapRow (g∘act q))) (my : y∈r.1) :
    y∈Worlds.earlierHeadPalette q a g := by
  obtain ⟨r,mr0,rfl⟩ := List.mem_map.mp mr
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  have rs : r∈C++[t] := List.mem_append_left _ mr0
  have on : Names Γ (W.length+1) ((C++[t]).map (mapRow (act q))) (act q x) :=
    .inr (.inr (.inr ⟨_,List.mem_map_of_mem rs,List.mem_map_of_mem mx⟩))
  have before := (move.ren.cmp on anchor).mp hi
  have highX : hd q≤x := by
    by_contra! early
    have fix := Loose.fix row early
    change g (hd q)≤g (act q x) at lo
    rw [fix] at lo on
    exact lo.not_gt (move.lt on (.inr (.inl head)) early)
  exact List.mem_map_of_mem (Worlds.palette_anchor row high aQ (support r rs x mx) highX before)

/-- The forward half of live-mass accounting is
independent of the receiving arity cap. -/
theorem native_forward_strict_mass_for {Accept Receive : Pat→Prop}
    (u : Worlds.Real Accept Γ W) (row : RowAt (W.length+1) q) (high : 3≤hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1)) (used : OnRows (available W q) (C++[t]))
    (oldSrc : src t < cutLo q) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    Worlds.Real Receive (Γ.map g) Z → Valid (Z++[r]) → hd r < src r → g (hd q)≤hd r →
    (∀ y∈liveLowerReceipts (Γ.map g) Z r,y∉(liveLowerReceipts Γ W q).image g →
      ∃ z∈C.map (mapRow (g∘act q)),y∈z.1) →
    liveMass (Γ.map g) Z r < liveMass Γ W q := by
  intro r Z ur vr nextMoving forward internal
  have s : src q=cutLo q := if_neg (by omega)
  have head := saved _ (head_mem row) high (s.symm ▸ moving.le)
  have cut : cutLo q∈Γ := by
    have h := saved _ (src_mem row) (s.symm ▸ high.trans moving.le) le_rfl
    rwa [s] at h
  have order : Carries Γ g := fun _ mx _ my=>move.lt (.inr (.inl mx)) (.inr (.inl my))
  let A := liveLowerReceipts Γ W q
  let D := liveLowerReceipts (Γ.map g) Z r
  have count := liveLower_image_card (W:=W) (q:=q) order
  have tag := rowAt_last vr
  have dom : OnRows (Dom q) (C++[t]) := fun r mr x mx=>(used r mr x mx).1
  obtain ⟨i,j,ij,top,hh,actualHead,shared⟩ := sparse_forward_interval_budget row high head move pin dom
    tag forward nextMoving oldSrc
  have tf := tag.step_fits
  change t.2+2≤(t.1.map (g∘act q)).length at tf
  rw [List.length_map] at tf
  have anchor : Names Γ (W.length+1) ((C++[t]).map (mapRow (act q))) (act q (q.1.getD i 0)) := by
    rw [←hh]
    exact .inr (.inr (.inr ⟨_,List.mem_map_of_mem (by simp : t∈C++[t]),
      List.mem_map_of_mem (native_head_mem tf)⟩))
  have sub : D⊆A.image g∪(Worlds.earlierHeadPalette q i g).toFinset := by
    intro y my
    by_cases old : y∈A.image g
    · exact Finset.mem_union_left _ old
    obtain ⟨z,mz,yz⟩ := internal y my old
    have highY := (ur.receipt_bound (liveLowerReceipts_mem.mp my).1).1
    have before := (liveLowerReceipts_mem.mp my).2.1
    have above : g (hd q)≤y := by
      by_contra! low
      exact old (earlier_name_in_copied_tile_for u row moving head cut move used highY low mz yz)
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (a_copied_field_uses_earlier_palette row high head move dom (ij.trans top) anchor above
        (actualHead ▸ before) mz yz))
  have d := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  change D.card≤(A.image g).card+(Worlds.earlierHeadPalette q i g).toFinset.card at d
  rw [count] at d
  change D.card≤A.card+(Worlds.earlierHeadPalette q i g).toFinset.card at d
  change arity r+(Worlds.earlierHeadPalette q i g).toFinset.card≤j at shared
  change D.card+arity r < A.card+arity q
  omega

theorem native_charged_live_mass_for {Accept Receive : Pat→Prop}
    (u : Worlds.Real Accept Γ W) (row : RowAt (W.length+1) q) (high : 3≤hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1)) (used : OnRows (available W q) (C++[t]))
    (oldSrc : src t < cutLo q) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    Worlds.Real Receive (Γ.map g) Z → Valid (Z++[r]) → 3≤hd r → hd r < src r →
    ((lowerReceipts (Γ.map g) (hd r)).card < (lowerReceipts Γ (hd q)).card ∨ arity r < arity q) →
    arity r≤2 →
    (∀ y∈liveLowerReceipts (Γ.map g) Z r,y∉(liveLowerReceipts Γ W q).image g →
      ∃ z∈C.map (mapRow (g∘act q)),y∈z.1) →
    LiveMassDescends Γ W q (Γ.map g) Z r := by
  intro r Z ur vr nextHigh nextMoving charge cap internal
  have s : src q=cutLo q := if_neg (by omega)
  have head := saved _ (head_mem row) high (s.symm ▸ moving.le)
  have cut : cutLo q∈Γ := by
    have h := saved _ (src_mem row) (s.symm ▸ high.trans moving.le) le_rfl
    rwa [s] at h
  have parent := moving_arity_pos row high (s.symm ▸ moving)
  by_cases early : hd r < g (hd q)
  · have grade := live_grade_or_innovation_for u row high moving saved move pin used vr nextHigh charge
    change LiveInputGrade Γ W q (Γ.map g) Z r ∨
      (∃ y∈liveLowerReceipts (Γ.map g) Z r,y∉(liveLowerReceipts Γ W q).image g) at grade
    rcases grade with grade|⟨y,my,absent⟩
    · rcases grade with lives|⟨lives,arity⟩
      · have le : liveMass (Γ.map g) Z r≤liveMass Γ W q := by
          unfold liveMass
          omega
        exact .inr ⟨le,lives⟩
      · left
        unfold liveMass
        omega
    obtain ⟨z,mz,yz⟩ := internal y my absent
    have high := (ur.receipt_bound (liveLowerReceipts_mem.mp my).1).1
    have below := (liveLowerReceipts_mem.mp my).2.1.trans early
    exact (absent (earlier_name_in_copied_tile_for u row moving head cut move used high below mz yz)).elim
  exact .inl (native_forward_strict_mass_for u row high moving saved move pin used oldSrc
    ur vr nextMoving (le_of_not_gt early) internal)

theorem native_charged_live_mass
    (u : Real Γ W) (row : RowAt (W.length+1) q) (high : 3≤hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1)) (used : OnRows (available W q) (C++[t]))
    (oldSrc : src t < cutLo q) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    Obstruction (Γ.map g) Z r →
    ((lowerReceipts (Γ.map g) (hd r)).card < (lowerReceipts Γ (hd q)).card ∨ arity r < arity q) →
    arity r≤2 →
    (∀ y∈liveLowerReceipts (Γ.map g) Z r,y∉(liveLowerReceipts Γ W q).image g →
      ∃ z∈C.map (mapRow (g∘act q)),y∈z.1) →
    LiveMassDescends Γ W q (Γ.map g) Z r :=
  fun bad => native_charged_live_mass_for u row high moving saved move pin used oldSrc
    bad.1 bad.2.2.tape.1 bad.moving.1 bad.moving.2.1

/-- For the width-six paid program, internal named
targets cannot by themselves keep a charged run
alive. The exception is a newly live name whose
actual occurrences all lie in the reminted archive. -/
theorem Obstruction.six_full_paid_live_mass_or_archive (o : Obstruction Γ W q)
    (h : Horizon Γ q) (w : Tape W) (width : Width W)
    (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      let Δ := Paid Γ q W.length
      let r := mapRow (g∘act q) t
      let Z := K++C.map (mapRow (g∘act q))
      Carries Δ g ∧
      TransGen (StepR rawStep) (W.take (cutLo q-1)++C)
        (W.take (cutLo q-1)++spanRows W q) ∧
      ActualDonorOrigin W q (src t) (hd t) (stamp t) ∧
      Obstruction (Δ.map g) Z r ∧ Horizon (Δ.map g) r ∧
      (LiveMassDescends Γ W q (Δ.map g) Z r ∨
        ∃ y∈liveLowerReceipts (Δ.map g) Z r,y∉(liveLowerReceipts Γ W q).image g ∧
          ∀ s∈spanRows Z r,y∈s.1 → s∈K) := by
  let Δ := Paid Γ q W.length
  have row := rowAt_last o.2.2.tape.1
  obtain ⟨high,move,_⟩ := o.moving
  have head := o.2.1 _ (head_mem row) high move.le
  have e : src q=cutLo q := if_neg (by omega)
  have strict : hd q < cutLo q := e ▸ move
  have keep : Saved Δ q := fun x m hi lo=>paid_contains (o.2.1 _ m hi lo)
  have real : Real Δ W := (plan_iff_paid o.1 w row h le_rfl).mp plan
  have same := liveLowerReceipts_after_payment (W:=W) (limit:=W.length) h head
  obtain ⟨g,K,C,t,shift,pin,desc,origin,used,bad,hz,charge,oldSrc⟩ := o.full_paid_native_actual_exit h w plan
  let r := mapRow (g∘act q) t
  let Z := K++C.map (mapRow (g∘act q))
  have rTag := rowAt_last bad.2.2.tape.1
  have cap : arity r≤2 := by
    obtain ⟨z,mz,_,_,eq⟩ := origin
    have zl := width _ (sub_span mz)
    have tlen : z.1.length=t.1.length := congrArg Prod.fst eq
    have rlen : r.1.length=t.1.length := List.length_map _
    have leg := rTag.step
    change StepAllowed r.1.length r.2 at leg
    unfold StepAllowed arity at *
    omega
  have order : Carries Δ g := fun _ mx _ my=>shift.lt (.inr (.inl mx)) (.inr (.inl my))
  refine ⟨g,K,C,t,order,desc,origin,bad,hz,?_⟩
  by_cases inner : ∀ y∈liveLowerReceipts (Δ.map g) Z r,y∉(liveLowerReceipts Δ W q).image g →
      ∃ z∈C.map (mapRow (g∘act q)),y∈z.1
  · left
    have out := native_charged_live_mass real row high strict keep shift pin used oldSrc bad charge cap inner
    unfold LiveMassDescends liveMass at out ⊢
    rwa [same] at out
  right
  push Not at inner
  obtain ⟨y,mem,novel,outside⟩ := inner
  refine ⟨y,mem,by rwa [same] at novel,?_⟩
  intro s ms my
  rcases List.mem_append.mp (sub_span ms) with archive|tile
  · exact archive
  exact (outside _ tile my).elim

/-- No infinite chain of width-six paid witnesses
can keep every newly live role inside the transported
tile. Archive-only activation must recur. -/
theorem six_mass_chain_needs_archive_innovation
    (Γ : ℕ→List ℕ) (W : ℕ→Pat) (row : ℕ→R) (I : ℕ→Prop)
    (step : ∀ n,LiveMassDescends (Γ n) (W n) (row n) (Γ (n+1)) (W (n+1)) (row (n+1)) ∨ I n) :
    ∀ N,∃ n≥N,I n :=
  live_chain_needs_recurring_innovation (fun n=>liveMass (Γ n) (W n) (row n))
    (fun n=>(liveLowerReceipts (Γ n) (W n) (row n)).card) I step

#print axioms sparse_forward_interval_budget
#print axioms native_charged_live_mass
#print axioms Obstruction.six_full_paid_live_mass_or_archive
#print axioms six_mass_chain_needs_archive_innovation
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

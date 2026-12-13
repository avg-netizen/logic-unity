import LogicUnity.Lanes.AstraA8.HistoryArchiveMassGuard

/-! A strict rewind need not have bounded arity.
Every input that it regains below the former head
is an old live role that its new head discards.
Inputs at or above the former head come from the
previous input strip and cannot reuse its selected
source. The combined charge therefore falls. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Accept : Pat→Prop} {Γ : List ℕ} {W K C : Pat} {q t : R} {g : ℕ→ℕ} {i x : ℕ}

theorem native_inputs_before_source (inc : t.1.Pairwise (·<·))
    (fit : t.2+2 ≤ t.1.length) (big : 3 ≤ hd t) (used : x∈inputs t) :
    hd t ≤ x ∧ x < src t := by
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem used
  have a : arity t < t.1.length := by unfold arity;omega
  have j' : j < arity t := by simp only [inputs,List.length_take] at hj;omega
  have e : t.1[j]=x := (List.getElem_take (h:=hj)).symm.trans eq
  refine ⟨?_,?_⟩
  · unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ (by omega),←e]
    by_cases zero : j=0
    · simp [zero]
    exact (List.pairwise_iff_getElem.mp inc _ _ (by omega) (by omega) (by omega)).le
  rw [src,if_neg (by omega)]
  change x < t.1.getD (arity t) 0
  rw [List.getD_eq_getElem _ _ a,←e]
  exact List.pairwise_iff_getElem.mp inc _ _ (by omega) a j'

theorem dom_between_is_input (row : RowAt i q) (below : x < cutLo q) (above : hd q ≤ x)
    (d : Dom q x) : x∈inputs q := by
  obtain ⟨y,go⟩ := d below
  exact ((dispatch row).mp go).1.2.resolve_left (not_lt.mpr above) |>.resolve_right below.not_ge

theorem native_rewind_strict_mass_for
    (u : Worlds.Real Accept Γ W) (row : RowAt (W.length+1) q) (high : 3 ≤ hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1)) (used : OnRows (available W q) (C++[t]))
    (oldSrc : src t < cutLo q) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    Valid (Z++[r]) → (∀ y∈Γ.map g,3 ≤ y) → 3 ≤ hd r → hd r < g (hd q) →
    (∀ y∈liveLowerReceipts (Γ.map g) Z r,y∉(liveLowerReceipts Γ W q).image g →
      ∃ z∈C.map (mapRow (g∘act q)),y∈z.1) →
    liveMass (Γ.map g) Z r < liveMass Γ W q := by
  intro r Z valid highNew nextHigh rewind internal
  have se : src q=cutLo q := if_neg (by omega)
  have head := saved _ (head_mem row) high (se.symm ▸ moving.le)
  have cut : cutLo q∈Γ := se ▸ saved _ (src_mem row) (se.symm ▸ high.trans moving.le) le_rfl
  have parent := moving_arity_pos row high (se.symm ▸ moving)
  have order : Carries Γ g := fun _ a _ b=>move.lt (.inr (.inl a)) (.inr (.inl b))
  let A := liveLowerReceipts Γ W q
  let N := liveLowerReceipts (Γ.map g) Z r
  have newSub : N⊆A.image g := by
    intro y my
    by_contra absent
    obtain ⟨z,mz,myz⟩ := internal y my absent
    have props := liveLowerReceipts_mem.mp my
    exact absent (earlier_name_in_copied_tile_for u row moving head cut move used
      (highNew _ props.1) (props.2.1.trans rewind) mz myz)
  have tag := rowAt_last valid
  have fit := tag.step_fits
  have nontriv := tag.nontrivial
  change t.2+2≤(t.1.map (g∘act q)).length at fit
  change 3≤(t.1.map (g∘act q)).length at nontriv
  rw [List.length_map] at fit nontriv
  let F := move.ren_comp pin (act_ren row high)
  have d : OnRows (Dom q) (C++[t]) := fun a ma x mx=>(used a ma x mx).1
  have nativeFields := mapped_keep (Γ:=Γ) (n:=W.length) (f:=act q) d t (by simp)
  have inc := tag.increasing
  change (t.1.map (g∘act q)).Pairwise (·<·) at inc
  rw [List.pairwise_map] at inc
  have ordered : t.1.Pairwise (·<·) := by
    apply inc.imp_of_mem
    intro a b ma mb lt
    exact (F.cmp (nativeFields _ ma) (nativeFields _ mb)).mp lt
  have htMem : hd t∈t.1 := by
    unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have sourceMem : src t∈t.1 := by
    unfold src cutLo fromEnd
    split <;> rw [List.getD_eq_getElem _ _ (by omega)] <;> exact List.getElem_mem _
  have htDom := (used t (by simp) _ htMem).1
  have sourceDom := (used t (by simp) _ sourceMem).1
  have actual : hd r=g (act q (hd t)) := F.head t
  have earlier : hd t < hd q := by
    by_contra! late
    have band := act_band row htDom late
    rw [actual] at rewind
    exact ((move.ren.cmp (nativeFields _ htMem).2 (.inr (.inl head))).mp rewind).not_ge (by omega)
  rw [Loose.fix row earlier] at actual
  have htHigh : 3 ≤ hd t := by
    by_contra! low
    rw [actual,move.fix _ (by omega)] at nextHigh
    omega
  have htPaid := (Worlds.saved_of_supported_left_for u head cut moving (used t (by simp) _ htMem) earlier).resolve_left
    (by omega : ¬hd t ≤ 2)
  let I := (inputs t).toFinset
  let Lo := I.filter (fun y=>y < hd q)
  let Hi := I.filter (fun y=>¬y < hd q)
  have nativeLo (y : ℕ) (my : y∈Lo) :
      y∈A ∧ g y∉N := by
    obtain ⟨my,before⟩ := Finset.mem_filter.mp my
    have inT := List.mem_toFinset.mp my
    have range := native_inputs_before_source ordered fit htHigh inT
    have field := List.mem_of_mem_take inT
    have old := used t (by simp) _ field
    have name := (Worlds.saved_of_supported_left_for u head cut moving old before).resolve_left (by omega)
    have occurs : ∃ s∈spanRows W q,y∈s.1 := by
      rcases old.2 with low|seen|late
      · omega
      · exact seen
      omega
    refine ⟨liveLowerReceipts_mem.mpr ⟨name,before,occurs⟩,?_⟩
    intro found
    have before := (liveLowerReceipts_mem.mp found).2.1
    rw [actual] at before
    rcases eq_or_lt_of_le range.1 with same|lt
    · rw [same] at before
      omega
    exact (order _ htPaid _ name lt).not_gt before
  have dis : Disjoint N (Lo.image g) := Finset.disjoint_left.mpr (by
    intro y my m
    obtain ⟨x,mx,rfl⟩ := Finset.mem_image.mp m
    exact (nativeLo _ mx).2 my)
  have inside : N∪Lo.image g⊆A.image g := Finset.union_subset newSub
    (Finset.image_subset_image (fun x mx=>(nativeLo x mx).1))
  have lowCount : (Lo.image g).card=Lo.card := by
    apply Finset.card_image_of_injOn
    intro x mx y my eq
    have xx := (liveLowerReceipts_mem.mp (nativeLo x mx).1).1
    have yy := (liveLowerReceipts_mem.mp (nativeLo y my).1).1
    rcases lt_trichotomy x y with lt|same|gt
    · exact ((order _ xx _ yy lt).ne eq).elim
    · exact same
    exact ((order _ yy _ xx gt).ne' eq).elim
  have spend := Finset.card_le_card inside
  rw [Finset.card_union_of_disjoint dis,lowCount,liveLower_image_card order] at spend
  have upper : Hi.card < arity q := by
    by_cases xsrc : hd q ≤ src t
    · let G := (inputs q).toFinset
      have ss : src t∈G := List.mem_toFinset.mpr (dom_between_is_input row oldSrc xsrc sourceDom)
      have incl : Hi⊆G.erase (src t) := by
        intro x mx
        obtain ⟨mx,front⟩ := Finset.mem_filter.mp mx
        have inT := List.mem_toFinset.mp mx
        have lt := (native_inputs_before_source ordered fit htHigh inT).2
        have dx := (used t (by simp) _ (List.mem_of_mem_take inT)).1
        exact Finset.mem_erase.mpr ⟨lt.ne,List.mem_toFinset.mpr
          (dom_between_is_input row (lt.trans oldSrc) (by omega) dx)⟩
      have a := Finset.card_le_card incl
      have b := Finset.card_erase_lt_of_mem ss
      have c : G.card=arity q := by
        unfold G
        have nd : (inputs q).Nodup := (row.increasing.sublist (List.take_sublist ..)).nodup
        rw [List.toFinset_card_of_nodup nd,(lengths row).1]
      exact (a.trans_lt b).trans_eq c
    have nil : Hi=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x m
      obtain ⟨mx,front⟩ := Finset.mem_filter.mp m
      have lt := (native_inputs_before_source ordered fit htHigh (List.mem_toFinset.mp mx)).2
      omega
    rw [nil,Finset.card_empty]
    exact parent
  have partition : Lo∪Hi=I := by
    ext x
    simp only [Lo,Hi,Finset.mem_union,Finset.mem_filter]
    tauto
  have nonoverlap : Disjoint Lo Hi := by
    apply Finset.disjoint_left.mpr
    intro x a b
    exact (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2
  have count : I.card=arity r := by
    have od : (inputs t).Nodup := (ordered.sublist (List.take_sublist (arity t) t.1)).nodup
    have len : (inputs t).length=arity t := by
      simp only [inputs,List.length_take,arity,Nat.min_eq_left (Nat.sub_le ..)]
    have ar : arity r=arity t := by simp [r,arity,mapRow]
    unfold I
    rw [List.toFinset_card_of_nodup od,len,ar]
  have sum : Lo.card+Hi.card=arity r := by
    rw [←Finset.card_union_of_disjoint nonoverlap,partition,count]
  change N.card+Lo.card≤A.card at spend
  change N.card+arity r < A.card+arity q
  omega

/-- No width cap is required in either direction.
The same concrete archive-only defect is the only
exception to strict descent of live mass. -/
theorem native_charged_strict_mass_unbounded {Receive : Pat→Prop}
    (u : Worlds.Real Accept Γ W) (row : RowAt (W.length+1) q) (high : 3≤hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1)) (used : OnRows (available W q) (C++[t]))
    (oldSrc : src t < cutLo q) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    Worlds.Real Receive (Γ.map g) Z → Valid (Z++[r]) → 3≤hd r → hd r < src r →
    (∀ y∈liveLowerReceipts (Γ.map g) Z r,y∉(liveLowerReceipts Γ W q).image g →
      ∃ z∈C.map (mapRow (g∘act q)),y∈z.1) →
    liveMass (Γ.map g) Z r < liveMass Γ W q := by
  intro r Z real valid nextHigh nextMoving internal
  by_cases early : hd r < g (hd q)
  · exact native_rewind_strict_mass_for u row high moving saved move pin used oldSrc
      valid (fun _ m=>(real.receipt_bound m).1) nextHigh early internal
  exact native_forward_strict_mass_for u row high moving saved move pin used oldSrc
    real valid nextMoving (le_of_not_gt early) internal

/-- The strict charge applies to genuine semantic
tests of arbitrary width, not only to a geometry
with the rank hypotheses omitted. -/
theorem Obstruction.full_paid_strict_mass_or_archive
    (o : Obstruction Γ W q) (h : Horizon Γ q) (w : Tape W)
    (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      let Δ := Paid Γ q W.length
      let r := mapRow (g∘act q) t
      let D := C.map (mapRow (g∘act q))
      let L := (liveLowerReceipts Γ W q).image g
      Carries Δ g ∧
      TransGen (StepR rawStep) (W.take (cutLo q-1)++C)
        (W.take (cutLo q-1)++spanRows W q) ∧
      ActualDonorOrigin W q (src t) (hd t) (stamp t) ∧
      Obstruction (Δ.map g) (K++D) r ∧ Horizon (Δ.map g) r ∧
      ((archiveMassGuard (Δ.map g) L K D r=true ∧ liveMass (Δ.map g) (K++D) r < liveMass Γ W q) ∨
        ∃ y s,archiveMassWitness (Δ.map g) L K D r=some (y,s)) := by
  let Δ := Paid Γ q W.length
  have row := rowAt_last o.2.2.tape.1
  obtain ⟨high,move,_⟩ := o.moving
  have head := o.2.1 _ (head_mem row) high move.le
  have e : src q=cutLo q := if_neg (by omega)
  have strict : hd q < cutLo q := e ▸ move
  have keep : Saved Δ q := fun x m hi lo=>paid_contains (o.2.1 x m hi lo)
  have real := (plan_iff_paid o.1 w row h le_rfl).mp plan
  have same := liveLowerReceipts_after_payment (W:=W) (limit:=W.length) h head
  obtain ⟨g,K,C,t,shift,pin,desc,origin,used,bad,hz,_,oldSrc⟩ := o.full_paid_native_actual_exit h w plan
  let r := mapRow (g∘act q) t
  let D := C.map (mapRow (g∘act q))
  let L := (liveLowerReceipts Γ W q).image g
  have ord : Carries Δ g := fun _ mx _ my=>shift.lt (.inr (.inl mx)) (.inr (.inl my))
  refine ⟨g,K,C,t,ord,desc,origin,bad,hz,?_⟩
  by_cases good : archiveMassGuard (Δ.map g) L K D r=true
  · left
    refine ⟨good,?_⟩
    have inner := (archiveMassGuard_iff bad.1 bad.2.2.pre).mp good
    have out := native_charged_strict_mass_unbounded real row high strict keep shift pin used oldSrc
      bad.1 bad.2.2.tape.1 bad.moving.1 bad.moving.2.1 (by rw [same];exact inner)
    unfold liveMass at out ⊢
    rwa [same] at out
  right
  exact archiveDormantWitness_complete (Bool.eq_false_iff.mpr good)

/-- Any infinite paid trace in arbitrary width needs
archive-only activations arbitrarily late. -/
theorem arbitrary_mass_chain_needs_archive_innovation
    (mass : ℕ→ℕ) (I : ℕ→Prop)
    (step : ∀ n,mass (n+1)<mass n ∨ I n) :
    ∀ N,∃ n≥N,I n := by
  exact live_chain_needs_recurring_innovation mass (fun _=>0) I
    (fun n=>(step n).imp_left Or.inl)

#print axioms native_inputs_before_source
#print axioms native_rewind_strict_mass_for
#print axioms native_charged_strict_mass_unbounded
#print axioms Obstruction.full_paid_strict_mass_or_archive
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

import LogicUnity.CrossRepo.HardyVisibilityGamma0
import LogicUnity.CrossRepo.DeepItemsRank
import LogicUnity.CrossRepo.RawMinimalBadSpine
import LogicUnity.CrossRepo.RawZeroPrefixRecovery
import LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal

namespace LogicUnity.CrossRepo.UnitForestLiteralRawLift

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Tag Word emptyRegs)
open DeepItems (Term Items Roots Forest Cursor Placed)
open RawBLPWellFormed RawCallOrder RawMinimalBadSpine
open Relation

/-- Forest mode (false) has only node roots; item mode (true) may
contain a unit. Forest bodies and node item lists are checked recursively. -/
inductive PlacedU : Bool → U → Prop
  | nil {mode} : PlacedU mode .nil
  | child {mode i k} : PlacedU mode i → PlacedU true k → PlacedU mode (.child i k)
  | unit {i l} : PlacedU true i → PlacedU false l → PlacedU true (.unit i l)

theorem placed_items {u : U} (h : PlacedU false u) : PlacedU true u := by
  induction u with
  | nil => exact .nil
  | child i k ih _ => cases h with | child hi hk => exact .child (ih hi) hk
  | unit i l => cases h

mutual
def item : U → Items
  | .nil => .nil
  | .child i k => .node (item i) (item k)
  | .unit i l => .unit (item i) (forest l)

def forest : U → Forest
  | .nil => .nil
  | .child i k => .node (forest i) (item k)
  | .unit _ _ => .nil
end

theorem rep_placed {b : Bool} {i c : U} (hi : PlacedU b i) (hc : PlacedU true c) :
    ∀ n, PlacedU b (U.rep n i c)
  | 0 => hi
  | n+1 => .child (rep_placed hi hc n) hc

theorem repUnit_placed {i l : U} (hi : PlacedU true i) (hl : PlacedU false l) :
    ∀ n, PlacedU true (U.repUnit n i l)
  | 0 => hi
  | n+1 => .unit (repUnit_placed hi hl n) hl

theorem item_rep (i c : U) : ∀ n, item (U.rep n i c) = Term.rep (fun (x : Items) => .node x (item c)) n (item i)
  | 0 => rfl
  | n+1 => by rw [U.rep,item,Term.rep_succ,item_rep]

theorem forest_rep (i c : U) : ∀ n, forest (U.rep n i c) = Term.rep (fun (x : Forest) => .node x (item c)) n (forest i)
  | 0 => rfl
  | n+1 => by rw [U.rep,forest,Term.rep_succ,forest_rep]

theorem item_repUnit (i l : U) : ∀ n, item (U.repUnit n i l) = Term.rep (fun x => .unit x (forest l)) n (item i)
  | 0 => rfl
  | n+1 => by rw [U.repUnit,item,Term.rep_succ,item_repUnit]

mutual
theorem item_M (u : U) (h : PlacedU true u) (nz : u.steps≠0) (s : Items) :
    PlacedU true u.M ∧ Term.Move s (item u) (item u.M) := by
  cases h with
  | nil => exact (nz rfl).elim
  | @child _ i k hi hk =>
    have p := item_M k hk nz .nil
    exact ⟨.child hi p.1,.node p.2⟩
  | @unit i l hi hl =>
    cases l with
    | nil => exact ⟨.child hi hi,.unit0⟩
    | child a b =>
      have p := forest_M (.child a b) hl nz (item i)
      exact ⟨.unit hi p.1,.unit p.2⟩
    | unit a b =>
      cases hl

theorem forest_M (u : U) (h : PlacedU false u) (nz : u.steps≠0) (s : Items) :
    PlacedU false u.M ∧ Term.Move s (forest u) (forest u.M) := by
  cases h with
  | nil => exact (nz rfl).elim
  | @child _ i k hi hk =>
    have p := item_M k hk nz .nil
    exact ⟨.child hi p.1,.node p.2⟩
end

mutual
theorem item_E (u : U) (h : PlacedU true u) (lim : u.Lim) :
    (∀ m, PlacedU true (u.E m)) ∧ Term.Lim (item u) (fun m=>item (u.E m)) := by
  cases h with
  | nil => exact lim.elim
  | @child _ i k hi hk =>
    rcases U.leaf_or_lim lim.1 lim.2 with ⟨e,rfl⟩|lk
    · cases hk with
      | child hv _ =>
        refine ⟨fun m=>rep_placed hi hv _,?_⟩
        change Term.Lim (.node (item i) (.node (item e) .nil)) (fun m=>item (U.rep (2^m) i e))
        simp only [item_rep]
        exact .nodeLeaf ..
    · obtain ⟨r,e⟩ := item_E k hk lk
      simp only [U.E_child_of_lim _ _ lk,item]
      exact ⟨fun m=>.child hi (r m),.node e⟩
  | @unit i l hi hl =>
    rcases U.leaf_or_lim lim.1 lim.2 with ⟨e,rfl⟩|ll
    · cases hl with
      | child hv _ =>
        refine ⟨fun m=>repUnit_placed hi hv _,?_⟩
        change Term.Lim (.unit (item i) (.node (forest e) .nil)) (fun m=>item (U.repUnit (2^m) i e))
        simp only [item_repUnit]
        exact .unitLeaf ..
    · obtain ⟨r,e⟩ := forest_E l hl ll
      simp only [U.E_unit_of_lim _ _ ll,item]
      exact ⟨fun m=>.unit hi (r m),.unit e⟩

theorem forest_E (u : U) (h : PlacedU false u) (lim : u.Lim) :
    (∀ m, PlacedU false (u.E m)) ∧ Term.Lim (forest u) (fun m=>forest (u.E m)) := by
  cases h with
  | nil => exact lim.elim
  | @child _ i k hi hk =>
    rcases U.leaf_or_lim lim.1 lim.2 with ⟨e,rfl⟩|lk
    · cases hk with
      | child hv _ =>
        refine ⟨fun m=>rep_placed hi hv _,?_⟩
        change Term.Lim (.node (forest i) (.node (item e) .nil)) (fun m=>forest (U.rep (2^m) i e))
        simp only [forest_rep]
        exact .nodeLeaf ..
    · obtain ⟨r,e⟩ := item_E k hk lk
      simp only [U.E_child_of_lim _ _ lk,forest]
      exact ⟨fun m=>.child hi (r m),.node e⟩
end

def parentWrap (i : Items) : Term .kids := .node .nil i
def rootsWrap (i : Items) : Roots := .node .nil (parentWrap i)
def emit (u : U) : Pat := Cursor.root.read (rootsWrap (item u))

theorem emit_eq_rows (u : U) : emit u = (rootsWrap (item u)).rows := rfl

mutual
theorem item_inF3 (u : U) (h : PlacedU true u) : DeepTermCompare3.InF3 (item u)=true := by
  cases h with
  | nil => rfl
  | @child _ i k hi hk =>
    change (DeepTermCompare3.InF3 (item i) && DeepTermCompare3.InF3 (item k))=true
    rw [item_inF3 i hi,item_inF3 k hk]; rfl
  | @unit i l hi hl => simp [item,DeepTermCompare3.InF3,item_inF3 i hi,forest_inF3 l hl]

theorem forest_inF3 (u : U) (h : PlacedU false u) : DeepTermCompare3.InF3 (forest u)=true := by
  cases h with
  | nil => rfl
  | @child _ i k hi hk =>
    change (DeepTermCompare3.InF3 (forest i) && DeepTermCompare3.InF3 (item k))=true
    rw [forest_inF3 i hi,item_inF3 k hk]; rfl
end

theorem emit_valid {u : U} (h : PlacedU true u) : Valid (emit u) := by
  rw [emit_eq_rows]
  apply HardyVisibilityGamma0.valid_rows_inF3
  change (true && (true && DeepTermCompare3.InF3 (item u)))=true
  rw [item_inF3 u h]; rfl

theorem root_stable : Stable Cursor.root.front := stable_of_local (by decide)

theorem emit_stable (u : U) : Stable (emit u) :=
  (rootsWrap (item u)).stable Placed.root root_stable

theorem wrap_M {u v : U} (h : Term.Move .nil (item u) (item v)) :
    Term.Move .nil (rootsWrap (item u)) (rootsWrap (item v)) :=
  .node (.node h)

theorem wrap_E {u : U} {f : ℕ → Items} (h : Term.Lim (item u) f) :
    Term.Lim (rootsWrap (item u)) (fun m=>rootsWrap (f m)) :=
  .node (.node h)

theorem read_node_prefix (c : Cursor) (i : Term z) (k : Term z.under) :
    c.read i <+: c.read (.node i k) := by
  rw [Cursor.read_node,(c.enter .node i.word).read_eq,Cursor.enter_front]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem delete_prefix (i : U) :
    emit i <+: Cursor.root.read (.node .nil
      (Term.rep (fun (j : Term .kids) => .node j (item i)) (2^1) .nil) : Roots) := by
  unfold emit rootsWrap parentWrap
  rw [Cursor.read_node,Cursor.read_node]
  change (Cursor.root.enter .node (Term.nil : Roots).word).read (.node (Term.nil : Term .kids) (item i)) <+: _
  rw [pow_one]
  exact read_node_prefix _ _ _

theorem moves_path {p q : Pat} {n : ℕ} (vp : Valid p) (run : moves n p=some q) :
    (n=0 ∧ q=p) ∨ TransGen CutMove q p := by
  induction n generalizing p with
  | zero => exact .inl ⟨rfl,(Option.some.inj run).symm⟩
  | succ n ih =>
    simp only [moves] at run
    split at run
    next tag =>
      obtain ⟨t,go,rest⟩ := Option.bind_eq_some_iff.mp run
      have call : rawStep p 0=some t := by simp [rawStep,tag,go]
      have vt := raw_call_valid vp call
      have step : CutMove t p := ⟨t,⟨0,call⟩,List.prefix_rfl,vt.base_len⟩
      rcases ih vt rest with ⟨_,rfl⟩|p
      · exact .inr (.single step)
      · exact .inr (p.tail step)
    next => contradiction

theorem moves_then_cut {p q child out : Pat} {n j : ℕ}
    (vp : Valid p) (run : moves n p=some q) (step : rawStep q j=some child)
    (pre : out <+: child) (len : 2≤out.length) : TransGen CutMove out p := by
  have tail : CutMove out q := ⟨child,⟨j,step⟩,pre,len⟩
  rcases moves_path vp run with ⟨_,rfl⟩|path
  · exact .single tail
  · exact path.head tail

theorem delete_raw (i : U) (h : PlacedU true i) : TransGen CutMove (emit i) (emit (.child i .nil)) := by
  have L : Term.Lim (rootsWrap (item (.child i .nil))) (fun m =>
      .node .nil (Term.rep (fun (j : Term .kids) => .node j (item i)) (2^m) .nil)) := by
    exact .node (.nodeLeaf (Term.nil : Term .kids) (item i))
  obtain ⟨n,q,run,tag,hE⟩ := L.raw Cursor.root Placed.root root_stable
  have step : rawStep q 0=some (Cursor.root.read (.node .nil
      (Term.rep (fun (j : Term .kids) => .node j (item i)) (2^1) .nil) : Roots)) := by
    simpa [rawStep,tag] using hE 1
  exact moves_then_cut (emit_valid (.child h .nil)) run step (delete_prefix i) (emit_valid h).base_len

theorem M_raw {u : U} (h : PlacedU true u) (nz : u.steps≠0) :
    PlacedU true u.M ∧ TransGen CutMove (emit u.M) (emit u) := by
  obtain ⟨hv,m⟩ := item_M u h nz .nil
  obtain ⟨n,hn,run⟩ := (wrap_M m).raw Placed.root root_stable
  rcases moves_path (emit_valid h) run with ⟨h0,_⟩|path
  · omega
  · exact ⟨hv,path⟩

theorem E_raw {u : U} (h : PlacedU true u) (lim : u.Lim) (j : ℕ) :
    PlacedU true (u.E (j+1)) ∧ TransGen CutMove (emit (u.E (j+1))) (emit u) := by
  obtain ⟨well,L⟩ := item_E u h lim
  obtain ⟨n,q,run,tag,hE⟩ := (wrap_E L).raw Cursor.root Placed.root root_stable
  have step : rawStep q j=some (emit (u.E (j+1))) := by simpa [rawStep,tag,emit] using hE (j+1)
  exact ⟨well _,moves_then_cut (emit_valid h) run step List.prefix_rfl (emit_valid (well _)).base_len⟩

open UnitForestNumericCalls (unitCall)

theorem lift_call {u v : U} {j : ℕ} (h : PlacedU true u) (run : unitCall u j=some v) :
    PlacedU true v ∧ TransGen CutMove (emit v) (emit u) := by
  by_cases st : u.steps=0
  · have atLimit (lim : u.Lim) (r : unitCall u j = some (u.E (j+1))) :
        PlacedU true v ∧ TransGen CutMove (emit v) (emit u) := by
      have eq := Option.some.inj (r.symm.trans run)
      rw [←eq]
      exact E_raw h lim j
    cases u with
    | nil => simp [unitCall,U.steps] at run
    | child i k =>
      cases k with
      | nil =>
        obtain ⟨_,eq⟩ : j=0 ∧ i=v := by simpa [unitCall,U.steps] using run
        subst v
        cases h with | child hi _ => exact ⟨hi,delete_raw i hi⟩
      | child e r => exact atLimit ⟨by simp,st⟩ (by simp [unitCall,st])
      | unit e r => exact atLimit ⟨by simp,st⟩ (by simp [unitCall,st])
    | unit i l =>
      have n : l≠.nil := by rintro rfl; simp [U.steps] at st
      exact atLimit ⟨n,(U.steps_unit_of_ne n).symm.trans st⟩ (by simp [unitCall,st])
  · obtain ⟨_,eq⟩ : j=0 ∧ u.M=v := by simpa [unitCall,st] using run
    subst v
    exact M_raw h st

open UnitForestReifier (oneU startEps appendCompactValue appendCompactIndex decodeCompact)
open EffectiveSelfIndexedEpsilon (Code)

theorem one_placed (b : Bool) : PlacedU b oneU := .child .nil .nil
theorem start_placed : PlacedU true startEps := .unit .nil (one_placed false)

mutual
theorem compact_value_placed (a : Code) (u : U) {b : Bool} (h : PlacedU b u) :
    PlacedU b (appendCompactValue a u) := by
  cases a with
  | zero => exact h
  | eps i => exact .child h (compact_index_placed i startEps start_placed)
  | node e n r =>
    exact compact_value_placed r _ (rep_placed h (compact_value_placed e .nil .nil) n)

theorem compact_index_placed (a : Code) (u : U) (h : PlacedU true u) :
    PlacedU true (appendCompactIndex a u) := by
  cases a with
  | zero => exact h
  | eps i => exact .unit h (.child (one_placed false) (compact_index_placed i startEps start_placed))
  | node e n r =>
    exact compact_index_placed r _ (repUnit_placed h (compact_value_placed e oneU (one_placed false)) n)
end

theorem compact_placed (a : Code) : PlacedU true (decodeCompact a) := compact_value_placed _ _ .nil

open UnitForestCompressedPrimitive (admissibleC_exact reifC_exact)
open UnitForestOrdinalFreeReversal (Desc NoteLess pull pullLabel pull_labels)
open UnitForestNumericCalls (encode encode_injective edgeCode_spec)

def EncPlaced (p : ℕ) : Prop := ∃ u, PlacedU true u ∧ encode u=p

theorem pull_placed {a : ℕ → ℕ} (h : Desc NoteLess a) (n : ℕ) : EncPlaced (pull a n) := by
  induction n with
  | zero =>
    obtain ⟨c,_,eq⟩ := (admissibleC_exact (a 0)).1 ((h 0).2.1)
    refine ⟨decodeCompact c,compact_placed c,?_⟩
    change _ = UnitForestCompressedPrimitive.reifC (a 0)
    rw [←eq,reifC_exact]
  | succ n ih =>
    obtain ⟨u,hu,eq⟩ := ih
    obtain ⟨v,w,ev,ew,run⟩ := (edgeCode_spec ..).1 (pull_labels h n)
    have e := encode_injective (eq.trans ev.symm)
    subst v
    exact ⟨w,(lift_call hu run).1,ew⟩

/-- Extraction of the unit forest is unique on each point of the
produced numeric chain. The reductions above use literal call rules. -/
theorem descending_notation_raw_path {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∃ w : ℕ → Pat, (∀ n, Valid (w n) ∧ Stable (w n)) ∧
      ∀ n, TransGen CutMove (w (n+1)) (w n) := by
  choose u hu eq using pull_placed h
  refine ⟨fun n=>emit (u n),fun n=>⟨emit_valid (hu n),emit_stable _⟩,?_⟩
  intro n
  obtain ⟨v,w,ev,ew,run⟩ := (edgeCode_spec ..).1 (pull_labels h n)
  have e := encode_injective (ev.trans (eq n).symm)
  have f := encode_injective (ew.trans (eq (n+1)).symm)
  subst v w
  exact (lift_call (hu n) run).2

theorem general_rank_implies_no_descending_notation
    (all : ∀ P, Valid P → RawMacroLeaves.Ranked P) :
    ¬∃ a, Desc NoteLess a := by
  rintro ⟨a,h⟩
  obtain ⟨w,good,step⟩ := descending_notation_raw_path h
  have v := good 0
  have wf := ((ranked_iff_cut_accessible v.1 v.2).1 (all _ v.1)).transGen
  exact (not_acc_iff_exists_descending_chain.mpr ⟨w,rfl,step⟩) wf

theorem cut_good {P R : Pat} (v : Valid P) (s : Stable P) (h : CutMove R P) : Valid R ∧ Stable R := by
  obtain ⟨Q,⟨j,run⟩,pre,len⟩ := h
  have good := raw_call_valid v run
  have st := RawStableFrontier.raw_stable v s ⟨j,run⟩
  have basePre : base <+: R :=
    List.prefix_of_prefix_length_le good.starts pre (by simpa [base] using len)
  exact ⟨good.prefix basePre pre,RawStableFrontier.stable_prefix good st pre⟩

theorem realize_cut_path (H : RawZeroPrefixRecovery.TotalF) {P R : Pat}
    (v : Valid P) (s : Stable P) (path : TransGen CutMove R P) :
    TransGen (StepR rawStep) R P := by
  have actual {p r : Pat} (vp : Valid p) (sp : Stable p) (one : CutMove r p) :
      TransGen (StepR rawStep) r p := by
    obtain ⟨j,q,n,go,path,_⟩ := RawZeroPrefixRecovery.cut_realizes H vp sp one
    have right : ReflTransGen (StepR rawStep) r q := path.reaches
    rcases reflTransGen_iff_eq_or_transGen.mp right with e|h
    · subst r; exact .single ⟨j,go⟩
    · exact h.tail ⟨j,go⟩
  induction path with
  | single one => exact actual v s one
  | tail pre one ih =>
    obtain ⟨vv,ss⟩ := cut_good v s one
    exact (ih vv ss).trans (actual v s one)

theorem notation_raw_literal_segments (H : RawZeroPrefixRecovery.TotalF)
    {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∃ w : ℕ → Pat, (∀ n, Valid (w n) ∧ Stable (w n)) ∧
      ∀ n, TransGen (StepR rawStep) (w (n+1)) (w n) := by
  obtain ⟨w,good,path⟩ := descending_notation_raw_path h
  exact ⟨w,good,fun n => realize_cut_path H (good n).1 (good n).2 (path n)⟩

end LogicUnity.CrossRepo.UnitForestLiteralRawLift
#print axioms LogicUnity.CrossRepo.UnitForestLiteralRawLift.lift_call
#print axioms LogicUnity.CrossRepo.UnitForestLiteralRawLift.compact_placed
#print axioms LogicUnity.CrossRepo.UnitForestLiteralRawLift.descending_notation_raw_path
#print axioms LogicUnity.CrossRepo.UnitForestLiteralRawLift.general_rank_implies_no_descending_notation
#print axioms LogicUnity.CrossRepo.UnitForestLiteralRawLift.notation_raw_literal_segments

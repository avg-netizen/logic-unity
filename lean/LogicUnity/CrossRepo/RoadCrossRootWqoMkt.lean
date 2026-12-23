import LogicUnity.CrossRepo.RoadCrossRootWqoMkw
import LogicUnity.CrossRepo.RoadCrossRootWqoAsk
/-!
# CROSS-ROOT: the tree of a tape, as a program

`treeOf U` fills the table of `WqoAsk` for `U`, with the fast tests for small blocks and for literal leaves (`smM0`, `lfM0`), and then
builds a tree from the normal form: for each tape one bottom or one row, the base, the parts and the letters. No trees or words are
enumerated, and nothing is tried twice: the table says before each construction that it succeeds.
* **`treeOf_spec`**: the tree has the rows of the tape, and it is described. `treeOf_desc`: its description is the answer of `readD`.
* **`treeOf_iff`**: there is an answer exactly on the recursive class.
* **`treeOf_calls`**: the table needs at most `2*(rows+1)^3` levels, with one call of the literal test in each.
* `treeR`: the same over the memory of the reader `runT`; `treeR_desc`, `treeR_isSome`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x L : ℕ} {c d : Cnf} {u v w : Expr} {k k' : SKey} {f h : NONote}
variable {g : Rdr} {B : Pat → Option Desc}

/-! ## A row -/

/-- A tree with the given rows and description. -/
abbrev TreeW (U : Pat) (D : Desc) : Type := {s : Tr // s.rows = U ∧ s.desc = some D}

/-- Two good expressions, compared. -/
theorem same_expr {D E : Desc} (ok : D.Ok) (ok' : E.Ok) (h : asExpr D = some u) (h' : asExpr E = some v) (c : cmpExpr u v = .eq) : u = v :=
  have g := (ok.expr h).1
  have g' := (ok'.expr h').1
  expr_unique g g' (cmp_eq_val epsilon_jump g.wf g'.wf c)
theorem same_refl {D : Desc} (ok : D.Ok) (h : asExpr D = some u) : cmpExpr u u = .eq := cmp_refl epsilon_jump (ok.expr h).1.wf

/-- The test of a letter: the tree has the expression `x`. -/
def isLet (g : Rdr) (x : Expr) (X : Tr) : Bool := match (g.tp X.rows).bind asExpr with
  | some y => cmpExpr y x == .eq
  | none => false

/-- **The row that `rowN` finds.** -/
def rowW (G : Got g) {W : Tr} {C : Co} (hW : W.desc = some D) (h : rowN g D C (slot W.rows) = some E) :
    TreeW (W.rows ++ C.den (slot W.rows)) E :=
  have r := W.reads hW
  have hj : 4 < slot W.rows := slot_gt r.len
  let ⟨k,hk,h⟩ := bindE h
  have sk := Co.last_step G.snd C hj hk
  match orS h with
  | .inl h =>
    let ⟨c,hc,h⟩ := bindE h
    let P := Co.amW G r.ok C hj sk hc
    let s := P.la k hk
    ⟨.row .opn W s.1 P.e,by rw [Tr.rows,opRows,P.den],by
      rw [Tr.desc,hW,Option.bind_some,s.2,Option.bind_some,P.inc,Option.bind_some,if_neg (by rw [P.fin hk]; simp)]
      exact h⟩
  | .inr ⟨_,h⟩ =>
    if sh : Co.shC (letG g) C (slot W.rows) = true then
      have h2 : (Co.prt (keyG g) (letG g) C (slot W.rows)).findSome? (fun x => if (cmpG D (pureD x) != Ordering.gt) = true then
        (Co.am (keyG g) (letG g) (pureD x) C (slot W.rows) k).bind (finS .opn k (pureD x)) else none) = some E := by rw [if_pos sh] at h; exact h
      let ⟨x,hx,h⟩ := fsE _ h2
      if cm : (cmpG D (pureD x) != Ordering.gt) = true then
        have h2 : (Co.am (keyG g) (letG g) (pureD x) C (slot W.rows) k).bind (finS .opn k (pureD x)) = some E := by rw [if_pos cm] at h; exact h
        let ⟨c,hc,h⟩ := bindE h2
        have ok : (pureD x).Ok := by
          obtain ⟨X0,ax⟩ := Co.prt_tree G.snd C hj x hx
          obtain ⟨F,hF,ax'⟩ := Option.bind_eq_some_iff.mp ax
          obtain rfl := asExpr_some ax'
          exact (X0.reads hF).ok
        let P := Co.amW G ok C hj sk hc
        let s := P.la k hk
        let X := fnE (p:=isLet g x) P.e.kids (by
          obtain ⟨X,m,hX⟩ := P.has x hx
          obtain ⟨F,a,b⟩ := P.kd X m
          rw [a,Option.bind_some] at hX
          exact ⟨X,m,by unfold isLet; rw [b,Option.bind_some,hX]; dsimp only; rw [same_refl (X.reads a).ok hX]; rfl⟩)
        have ax : X.1.desc.bind asExpr = some x := by
          obtain ⟨F,a,b⟩ := P.kd X.1 X.2.1
          obtain ⟨Y,m,hY⟩ := P.has x hx
          obtain ⟨F',a',_⟩ := P.kd Y m
          rw [a',Option.bind_some] at hY
          have q := X.2.2
          unfold isLet at q
          rw [b,Option.bind_some] at q
          rw [a,Option.bind_some]
          split at q
          next y hy => rw [hy,same_expr (X.1.reads a).ok (Y.reads a').ok hy hY (eq_of_beq q)]
          next => cases q
        ⟨.big .opn W X.1 s.1 P.e,by rw [Tr.rows,opRows,P.den],by
          rw [Tr.desc,hW,Option.bind_some,ax,Option.bind_some,s.2,Option.bind_some,P.inc,Option.bind_some,
            if_pos ⟨.inr ⟨P.shut sh,P.fin hk⟩,P.e.kid_has X.2.1,cm⟩]
          exact h⟩
      else absurd h (by rw [if_neg cm]; simp)
    else absurd h (by rw [if_neg sh]; simp)

/-- A bottom. -/
def botW (hB : ∀ U D, B U = some D → {n // leafG n U = some D}) (h : botT B U = some D) : TreeW U D :=
  match orS h with
  | .inl h => let ⟨n,h⟩ := hB _ _ h
    ⟨.leaf U n,by rw [Tr.rows],by rw [Tr.desc]; exact h⟩
  | .inr ⟨_,h⟩ =>
    let ⟨r,_,h⟩ := bindE h
    if e : Src.im4 epsStep r.1 = U ∧ r.1.lv4.isSome = true then
      ⟨.src r.1,by rw [Tr.rows]; exact e.1,by rw [Tr.desc,if_pos e.2]; rw [if_pos e] at h; exact h⟩
    else absurd h (by rw [if_neg e]; simp)

/-- **One level**: the tree of an answer of `lev`. -/
def levW (hB : ∀ U D, B U = some D → {n // leafG n U = some D}) (G : Got g) (h : lev B g (nfT U) = some D) : TreeW U D := by
  unfold lev at h
  rw [nf_rows] at h
  rcases orS h with h|⟨_,h⟩
  · exact botW hB h
  cases q : peelT U with
  | none =>
    rw [nf_none q] at h
    by_cases e1 : U = innRows (U.take (U.length-3))
    · have e : baF nfT U = .stub (nfT (U.take (U.length-3))) := by unfold baF; rw [if_pos e1]
      rw [e] at h
      obtain ⟨F,hF,e3⟩ := mapE h
      obtain ⟨s,e2,ds⟩ := G.tp _ _ hF
      exact ⟨.stub s,by rw [Tr.rows,e2,nf_rows]; exact e1.symm,by rw [Tr.desc,ds,← e3]; rfl⟩
    · have e : baF nfT U = .lit U := by unfold baF; rw [if_neg e1]
      rw [e] at h
      exact absurd h (by simp)
  | some y =>
    obtain ⟨m,d⟩ := y
    have h1 : (d.sfx (slot (baF nfT (U.take m)).rows)).findSome? (fun p => (g.tp (U.take (p.1-4))).bind fun D => rowN g D p.2 p.1) = some D := by
      obtain ⟨ps,ls,e⟩ := nf_some q
      rw [e] at h; exact h
    have wa := (peel_some.mp q).1
    obtain ⟨⟨q0,C⟩,mem,h2⟩ := fsE _ h1
    obtain ⟨F,hF,h3⟩ := bindE h2
    obtain ⟨W,e2,dW⟩ := G.tp _ _ hF
    have lm : (U.take m).length = m := by rw [List.length_take]; have := wa.1; omega
    have F1 : slot W.rows = q0 ∧ W.rows ++ C.den q0 = U := by
      rw [ba_rows,slot4,lm] at mem
      obtain ⟨o,l,dr⟩ := Co.sfx_den d wa.2.1.1 mem
      dsimp only at dr e2
      rw [wa.2.2,List.drop_drop] at dr
      have o := o.pos
      have lU : q0-4 < U.length := by rw [← dr,List.length_drop] at o; omega
      refine ⟨by rw [slot4,e2,List.length_take]; omega,?_⟩
      rw [← dr,e2,show m+(q0-(4+m)) = q0-4 by omega,List.take_append_drop]
    have R := rowW G (C:=C) dW (by rw [F1.1]; exact h3)
    exact ⟨R.1,by rw [R.2.1,F1.1]; exact F1.2,R.2.2⟩

/-! ## The whole tree -/

/-- The test for the shorter tapes only. -/
def shortR (g : Rdr) (L : ℕ) : Rdr := ⟨g.sm,fun V => if V.length < L then g.tp V else none⟩

theorem shortR_agree (g : Rdr) (L : ℕ) : Agree L g (shortR g L) := ⟨rfl,fun V l => by
  change _ = if V.length < L then _ else _; rw [if_pos l]⟩

/-- **The tree of every answer of a test `g`** whose answers come from a level over the shorter tapes. -/
def bldW (hS : ∀ X f, g.sm X = some f → {n // smallG n X = some f}) (hB : ∀ U D, B U = some D → {n // leafG n U = some D})
    (hg : ∀ U D, g.tp U = some D → lev B (shortR g U.length) (nfT U) = some D) :
    (n : ℕ) → (U : Pat) → (D : Desc) → U.length < n → g.tp U = some D → TreeW U D
  | 0, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | n+1, U, D, l, h => levW hB (g:=shortR g U.length) ⟨hS,fun V E e =>
      if q : V.length < U.length then bldW hS hB hg n V E (by omega) (by
        change (if V.length < U.length then _ else _) = _ at e; rw [if_pos q] at e; exact e)
      else absurd e (by change (if V.length < U.length then _ else _) = _ → False; rw [if_neg q]; simp)⟩ (hg U D h)

/-- An exact test for tapes satisfies the equation of the level. -/
theorem lev_eq (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) (hg : ExaR g) (U : Pat) (D : Desc) (h : g.tp U = some D) :
    lev B (shortR g U.length) (nfT U) = some D := by
  rw [← lev_agree (shortR_agree g U.length)]; exact (lev_iff hB hg).mpr ((hg.2 U D).mp h)

/-- A right table satisfies it too. -/
theorem lev_tab {S : Pat → Option NONote} (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D)
    {t : Tb} (o : TbOk S B t) (U : Pat) (D : Desc) (h : (tabR S t).tp U = some D) : lev B (shortR (tabR S t) U.length) (nfT U) = some D := by
  change (t.look U).getD none = _ at h
  cases e : t.look U with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    obtain ⟨a,b⟩ := o U r e
    rw [← lev_agree (shortR_agree _ U.length),o.lev hS hB b,← a]; exact h

/-! ## The tests with the memory of one reading -/

/-- The fast test for small blocks with the computed budget. -/
def smM0 (X : Pat) : Option NONote := smallQ (rowsFuel X.length) X
/-- The fast test for literal leaves with the computed budget. -/
def lfM0 (U : Pat) : Option Desc := leafQ (rowsFuel U.length) U
theorem smM0_eq : smM0 = smT := by funext X; rw [smM0,smallQ_eq,smT]
theorem lfM0_eq : lfM0 = lfT := by funext X; rw [lfM0,leafQ_eq,lfT]

/-- The two tests that look into the memory `M` of a reading with the budget of `L` rows. -/
def memR (L : ℕ) (M : Mem) : Rdr where
  sm X := if X.length ≤ L then (smM (smallQ (rowsFuel L)) X M).1 else smM0 X
  tp V := if V.length ≤ L then (readM (leafQ (rowsFuel L)) (smallQ (rowsFuel L)) (V.length+1) V M).1 else readD V

theorem treeD_descT (l : U.length ≤ L) : treeD (rowsFuel L) U = descT U := Option.ext fun D =>
  ⟨descT_of,fun h => treeD_enough ((treeD_budget U D).mpr ((descT_iff U D).mp h)) l⟩

/-- With a right memory, both tests are exact. -/
theorem memR_exact {M : Mem} (a : RdOK (rowsFuel L) M) (b : SmOK (rowsFuel L) M) : ExaR (memR L M) := by
  constructor
  · intro X f
    change (if X.length ≤ L then _ else _) = _ ↔ _
    split
    next l =>
      have r := (run_smM (n:=rowsFuel L) (Q:=0) (R:=0) (fam:=∅) X M ⟨a,b⟩).1
      rw [smallQ_eq,r]
      exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => smallG_enough l h⟩
    next => rw [smM0_eq]; exact smT_iff X f
  · intro V D
    change (if V.length ≤ L then _ else _) = _ ↔ _
    split
    next l =>
      have r := (run_readM (rowsFuel L) V (V.length+1) V (V.length+1) (self_fam V) (Nat.lt_succ_self _) (Nat.lt_succ_self _) M ⟨a,b⟩).1
      rw [leafQ_eq,smallQ_eq,r,treeD_descT l,descT_iff]
    next => exact readD_iff V D

/-- The memory after the reading of a tape is right. -/
theorem runT_ok (U : Pat) : RdOK (rowsFuel U.length) (runT U).2 ∧ SmOK (rowsFuel U.length) (runT U).2 := by
  have i0 : (tapeSys (budget U) (famOf U) (4625*(U.length+1)^11) (U.length+1)).I .start :=
    ⟨fun _ _ h => (by cases h),fun _ _ h => (by cases h)⟩
  unfold runT
  rw [leafQ_eq,smallQ_eq]
  exact (run_readM (budget U) U (U.length+1) U (U.length+1) (self_fam U) (Nat.lt_succ_self _) (Nat.lt_succ_self _) .start i0).2.1

/-! ## The program -/

theorem smM0_iff (X : Pat) (f : NONote) : smM0 X = some f ↔ ∃ n, smallG n X = some f := by rw [smM0_eq]; exact smT_iff X f
theorem lfM0_iff (U : Pat) (D : Desc) : lfM0 U = some D ↔ ∃ n, leafG n U = some D := by rw [lfM0_eq]; exact lfT_iff U D

/-- The test of `WqoClass` with the fast tests is the reader. -/
theorem cl_readD (U : Pat) : cl smM0 lfM0 U = readD U := Option.ext fun D => (cl_iff smM0_iff lfM0_iff).trans (readD_iff U D).symm

/-- The tree of a tape, with its proof. -/
def treeQt (U : Pat) : Option {s : Tr // s.rows = U ∧ s.desc = readD U} :=
  let t := (tabOf smM0 lfM0 U).1
  match e : t.look U with
  | some (some D) =>
    have o := fill_calls smM0_iff lfM0_iff U
    let s := bldW (g:=tabR smM0 t) (B:=lfM0)
      (fun X f h => ⟨rowsFuel X.length,by change smM0 X = _ at h; rw [smM0_eq] at h; exact h⟩)
      (fun U D h => ⟨rowsFuel U.length,by rw [lfM0_eq] at h; exact h⟩)
      (lev_tab smM0_iff lfM0_iff o.1) (U.length+1) U D (Nat.lt_succ_self _)
      (show (t.look U).getD none = _ by rw [e]; rfl)
    some ⟨s.1,s.2.1,by
      rw [s.2.2,← cl_readD]; exact Option.some.inj (e.symm.trans o.2.1)⟩
  | _ => none

/-- **The tree of a tape.** -/
def treeOf (U : Pat) : Option Tr := (treeQt U).map Subtype.val

/-- **The tree has the rows of the tape and the description that the reader gives.** -/
theorem treeOf_desc {s : Tr} (h : treeOf U = some s) : s.rows = U ∧ s.desc = readD U := by
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp h; exact t.2

theorem treeOf_isSome (U : Pat) : (treeOf U).isSome = (readD U).isSome := by
  have o := (fill_calls smM0_iff lfM0_iff U).2.1
  rw [cl_readD] at o
  rw [treeOf,Option.isSome_map]
  unfold treeQt
  dsimp only
  split
  next D e =>
    have q : (readD U).isSome = true := by rw [Option.some.inj (o.symm.trans e)]; rfl
    exact q.symm
  next ne =>
    cases q : readD U with
    | none => rfl
    | some D => rw [q] at o; exact absurd o (ne D)

/-- **Part 1.** The tree has the rows of the tape, and it is described. -/
theorem treeOf_spec {s : Tr} (h : treeOf U = some s) : s.rows = U ∧ s.desc.isSome = true := by
  refine ⟨(treeOf_desc h).1,?_⟩
  rw [(treeOf_desc h).2,← treeOf_isSome,h]; rfl

/-- **Part 1.** There is an answer exactly on the recursive class. -/
theorem treeOf_iff (U : Pat) : (treeOf U).isSome = true ↔ TreeBase U := by rw [treeOf_isSome,readD_class]

/-- **Part 3.** The table of `treeOf` is filled with at most `2*(rows+1)^3` levels, on every tape, in the class or not. Each level calls
the literal test once. The number of small-block tests inside a level is not bounded here. -/
theorem treeOf_calls (U : Pat) : (tabOf smM0 lfM0 U).2 ≤ 2*(U.length+1)^3 := (fill_calls smM0_iff lfM0_iff U).2.2

/-! ## The program over the memory of the reader -/

/-- The tree of a tape, with its proof. -/
def treeRP (U : Pat) : Option {s : Tr // s.rows = U ∧ s.desc = readD U} :=
  let r := runT U
  match e : r.1 with
  | none => none
  | some D =>
    have ex : ExaR (memR U.length r.2) := memR_exact (runT_ok U).1 (runT_ok U).2
    let s := bldW (g:=memR U.length r.2) (B:=lfM0)
      (fun X f h => ⟨rowsFuel X.length,(smT_iff X f).mpr ((ex.1 X f).mp h)⟩)
      (fun U D h => ⟨rowsFuel U.length,by rw [lfM0_eq] at h; exact h⟩)
      (lev_eq (by rw [lfM0_eq]; exact lfT_iff) ex) (U.length+1) U D (Nat.lt_succ_self _)
      ((ex.2 U D).mpr ((readD_iff U D).mp e))
    some ⟨s.1,s.2.1,s.2.2.trans (show some D = readD U from e.symm)⟩

/-- **The tree of a tape.** -/
def treeR (U : Pat) : Option Tr := (treeRP U).map Subtype.val

theorem treeRP_isSome : (treeRP U).isSome = (readD U).isSome := by
  unfold treeRP
  dsimp only
  split
  next e => rw [show readD U = none from e]; rfl
  next D e =>
    have q : (readD U).isSome = true := by rw [show readD U = some D from e]; rfl
    exact q.symm

/-- **The tree has the rows of the tape and the description that the reader gives.** -/
theorem treeR_desc {s : Tr} (h : treeR U = some s) : s.rows = U ∧ s.desc = readD U := by
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp h; exact t.2

theorem treeR_isSome (U : Pat) : (treeR U).isSome = (readD U).isSome := by rw [treeR,Option.isSome_map,treeRP_isSome]


/-! ## The size of the tree -/

mutual
/-- The number of nodes without the marked letters (they are shared with the word) and without the steps of closing rows (they are shared
with the word below). The builder is called once for each of these nodes. -/
def Tr.cnt : Tr → ℕ
  | .leaf _ _ => 1
  | .src _ => 1
  | .stub U => U.cnt+1
  | .row _ U _ w => U.cnt+w.cnt+1
  | .big _ U _ _ w => U.cnt+w.cnt+1
def Sp.cnt : Sp → ℕ
  | .eps => 0
  | .ins _ p q => p.cnt+q.cnt
def Wd.cnt : Wd → ℕ
  | .one s => s.cnt
  | .put s X => s.cnt+X.cnt
  | .sm s _ _ => s.cnt
  | .cat a b => a.cnt+b.cnt
  | .cap _ a => a.cnt
  | .inn _ a => a.cnt
  | .ptr _ a b => a.cnt+b.cnt
  | .ovr _ a _ _ => a.cnt
  | .nst _ a b c => (a.cnt+b.cnt)+c.cnt
  | .hi _ w _ => w.cnt
  | .mk _ w _ _ => w.cnt
end

mutual
/-- **A described tree has at most as many nodes as rows.** -/
theorem Tr.cnt_le : ∀ {s : Tr} {D : Desc}, s.desc = some D → s.cnt ≤ s.rows.length
  | .leaf U n, D, h => by have := slot_gt ((Tr.leaf U n).reads h).len; rw [slot4] at this; rw [Tr.cnt]; omega
  | .src p, D, h => by have := slot_gt ((Tr.src p).reads h).len; rw [slot4] at this; rw [Tr.cnt]; omega
  | .stub U, D, h => by
    rw [Tr.desc] at h
    obtain ⟨F,hF,_⟩ := Option.map_eq_some_iff.mp h
    have := U.cnt_le hF
    rw [Tr.cnt,Tr.rows,stub_rows,List.length_append]
    simp only [List.length_cons]; omega
  | .row o U s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨F,hF,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    have a := U.cnt_le hF
    have b := w.cnt_lt hc (slot U.rows)
    rw [Tr.cnt,Tr.rows]
    cases o <;> simp only [opRows,closeAt,List.length_append,List.length_singleton] <;> omega
  | .big o U X s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨F,hF,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    have a := U.cnt_le hF
    have b := w.cnt_lt hc (slot U.rows)
    rw [Tr.cnt,Tr.rows]
    cases o <;> simp only [opRows,closeAt,List.length_append,List.length_singleton] <;> omega
theorem Sp.cnt_lt : ∀ {s : Sp} {k : SKey}, s.key = some k → ∀ j, s.cnt < (s.step j).length
  | .eps, _, _, j => by rw [Sp.cnt]; exact Sp.pos .eps j
  | .ins i p q, k, h, j => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨E,hE,_⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨F,hF,_⟩ := Option.bind_eq_some_iff.mp hv
    have a := p.cnt_le hE
    have b := q.cnt_le hF
    rw [Sp.cnt,Sp.step,stp_len]; omega
theorem Wd.cnt_lt : ∀ {w : Wd} {D : Desc} {k : SKey} {c : Cnf}, w.inc D k = some c → ∀ j, w.cnt < (w.den j).length
  | .one s, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,hs,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.cnt,Wd.den]; exact s.cnt_lt hs j
  | .put s X, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨E,hE,_⟩ := Option.bind_eq_some_iff.mp hx
    have a := s.cnt_lt hs j
    have b := X.cnt_le hE
    rw [Wd.cnt,Wd.den,Product.placed,List.length_append,Co.relabel_length]; omega
  | .sm s X n, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,hs,_⟩ := Option.bind_eq_some_iff.mp h
    have a := s.cnt_lt hs j
    rw [Wd.cnt,Wd.den,Product.placed,List.length_append]; omega
  | .cat a b, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hb,_⟩ := Option.map_eq_some_iff.mp h
    have p := a.cnt_lt ha j
    have q := b.cnt_lt hb (j+(a.den j).length)
    rw [Wd.cnt,Wd.den,two,List.length_append]; omega
  | .cap s a, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ha,_⟩ := Option.bind_eq_some_iff.mp h
    have p := a.cnt_lt ha j
    rw [Wd.cnt,Wd.den,capStep,List.length_append]; omega
  | .inn s a, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ha,_⟩ := Option.bind_eq_some_iff.mp h
    have p := a.cnt_lt ha j
    rw [Wd.cnt,Wd.den,innStep,capStep,List.length_append,List.length_append]; omega
  | .ptr s a b, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hb,_⟩ := Option.bind_eq_some_iff.mp h
    have p := a.cnt_lt ha j
    have q := b.cnt_lt hb (j+(a.den j).length)
    rw [Wd.cnt,Wd.den,ptrStep,capStep,Calc.two,List.length_append,List.length_append,List.length_append]; omega
  | .ovr s a X n, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ha,_⟩ := Option.bind_eq_some_iff.mp h
    have p := a.cnt_lt ha j
    rw [Wd.cnt,Wd.den,Product.placed,List.length_append]; omega
  | .nst s a b e, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,he,_⟩ := Option.bind_eq_some_iff.mp h
    have p := a.cnt_lt ha j
    have q := b.cnt_lt hb (j+(a.den j).length)
    have r := e.cnt_lt he (j+(a.den j).length+(b.den (j+(a.den j).length)).length)
    rw [Wd.cnt,Wd.den]; simp only [nestS,List.length_append]; omega
  | .hi s w N, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ha,_⟩ := Option.bind_eq_some_iff.mp h
    have p := w.cnt_lt ha j
    obtain ⟨Z,e⟩ := Wd.hi_ext s w N j
    rw [Wd.cnt,e,List.length_append]; omega
  | .mk s w p v, D, k, c, h, j => by
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ha,_⟩ := Option.bind_eq_some_iff.mp h
    have p := w.cnt_lt ha j
    rw [Wd.cnt,Wd.mk_den hm,List.length_append]; omega
end

theorem treeOf_cnt {s : Tr} (h : treeOf U = some s) : s.cnt ≤ U.length := by
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (treeOf_spec h).2
  have := Tr.cnt_le hD
  rwa [(treeOf_spec h).1] at this

/-- Every described tree is replaced by a tree with the same rows and the same description. -/
theorem treeOf_rows {s : Tr} (h : s.desc = some D) : ∃ t, treeOf s.rows = some t ∧ t.rows = s.rows ∧ t.desc = some D := by
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp ((treeOf_iff s.rows).mpr ⟨s,rfl,by rw [h]; rfl⟩)
  exact ⟨t,e,(treeOf_desc e).1,(treeOf_desc e).2.trans ((readD_iff _ _).mpr ⟨s,rfl,h⟩)⟩

/-! ## The embedding of the built trees -/

/-- The tapes are compared by their built trees; compare `own`, which uses `pickTr`. -/
def ownB (U V : Pat) : Bool := match treeOf U, treeOf V with
  | some s, some t => s.le t
  | _, _ => false

theorem ownB_some (h : ownB U V = true) : ∃ s t, treeOf U = some s ∧ treeOf V = some t ∧ s.le t = true := by
  unfold ownB at h
  split at h
  next s t a b => exact ⟨s,t,a,b,h⟩
  next => cases h

theorem ownB_eq {s t : Tr} (h : treeOf U = some s) (k : treeOf V = some t) : ownB U V = s.le t := by
  unfold ownB; simp only [h,k]

theorem ownB_tapes (h : ownB U V = true) : TapeLe U V := by
  obtain ⟨s,t,a,b,l⟩ := ownB_some h
  exact ⟨s,t,(treeOf_spec a).1,(treeOf_spec b).1,(treeOf_spec a).2,(treeOf_spec b).2,l⟩

theorem ownB_trans (h : ownB U V = true) (k : ownB V W = true) : ownB U W = true := by
  obtain ⟨s,t,a,b,l⟩ := ownB_some h
  obtain ⟨t',r,b',c,m⟩ := ownB_some k
  obtain rfl := Option.some.inj (b.symm.trans b')
  rw [ownB_eq a c]
  exact Tr.le_trans _ l m

/-- **A well-quasi-order on the class, compared without enumeration.** -/
theorem ownB_wqo (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) : ∃ i j, i < j ∧ ownB (f i) (f j) = true := by
  choose t ht using fun n => Option.isSome_iff_exists.mp ((treeOf_iff (f n)).mpr (h n))
  obtain ⟨i,j,l,q⟩ := Tr.le_wqo t
  exact ⟨i,j,l,by rw [ownB_eq (ht i) (ht j)]; exact q⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

import LogicUnity.CrossRepo.RoadCrossRootWqoEv
/-!
# CROSS-ROOT: all answers of the literal tests in one table

`fillB S B` is the filling of `WqoAsk` with three tables: small blocks, literal leaves, tapes. The two literal tests `S` and `B` are called
only here, and a call is made only for a tape that is not in the table; everything else reads the tables. The loops are those of `WqoSxd` and `WqoEv`.
* `lev_congrS`: a level depends on `S` only through its answers on `askS`.
* **`fillB_spec`**: the tables are right and complete for the tape; the number of calls of `S` and `B` together is at most `4*(rows+1)^3`.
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
variable {U V W X Y Z T : Pat} {D E : Desc} {i j n m x L : ℕ} {c d : Cnf} {k k' : SKey}
variable {S S' : Pat → Option NONote} {B B' : Pat → Option Desc} {t : Pat → Option Desc} {Λ Λ' : Lam} {K : ℕ → Pat → Option SKey}

/-! ## The placed blocks of a word -/

namespace Co

def blkC : Co → List Pat
  | .st _ => []
  | .cat a b => a.blkC ++ b.blkC
  | .ov a X => X::a.blkC
  | .mk a _ _ => a.blkC

/-- The same readings of the blocks in a list. -/
def LamAg (l : List Pat) (Λ Λ' : Lam) : Prop := ∀ X ∈ l, Λ.dig X = Λ'.dig X ∧ Λ.cls X = Λ'.cls X

theorem LamAg.left {l l' : List Pat} (h : LamAg (l ++ l') Λ Λ') : LamAg l Λ Λ' := fun X m => h X (List.mem_append_left _ m)
theorem LamAg.right {l l' : List Pat} (h : LamAg (l ++ l') Λ Λ') : LamAg l' Λ Λ' := fun X m => h X (List.mem_append_right _ m)
theorem LamAg.tail {l : List Pat} (h : LamAg (X::l) Λ Λ') : LamAg l Λ Λ' := fun X m => h X (List.mem_cons_of_mem _ m)

theorem prt_lam : ∀ (C : Co) {j : ℕ}, LamAg C.blkC Λ Λ' → prt K Λ C j = prt K Λ' C j
  | .st _, j, h => by rw [prt,prt]
  | .cat a b, j, h => by rw [blkC] at h; rw [prt,prt,a.prt_lam h.left,b.prt_lam h.right]
  | .ov a X, j, h => by rw [blkC] at h; rw [prt,prt,a.prt_lam h.tail,(h X List.mem_cons_self).1]
  | .mk a _ _, j, h => by rw [blkC] at h; rw [prt,prt,a.prt_lam h]

theorem shC_lam : ∀ (C : Co) {j : ℕ}, LamAg C.blkC Λ Λ' → shC Λ C j = shC Λ' C j
  | .st _, j, h => by rw [shC,shC]
  | .cat a b, j, h => by rw [shC,shC]
  | .ov a X, j, h => by rw [blkC] at h; rw [shC,shC,(h X List.mem_cons_self).1]
  | .mk a _ _, j, h => by rw [shC,shC]

theorem am_lam : ∀ (C : Co) {j : ℕ}, LamAg C.blkC Λ Λ' → (∀ k, am K Λ D C j k = am K Λ' D C j k) ∧ (∀ x, ds K Λ D C j x = ds K Λ' D C j x) ∧
    ∀ x k, fl K Λ D C j x k = fl K Λ' D C j x k
  | .st T, j, h => ⟨fun k => by rw [am,am],fun x => by rw [ds,ds],fun x k => by simp only [fl]⟩
  | .cat y z, j, h => by
    rw [blkC] at h
    obtain ⟨p1,p2,p3⟩ := y.am_lam (j:=j) h.left
    obtain ⟨q1,q2,q3⟩ := z.am_lam (j:=j+(y.den j).length) h.right
    exact ⟨fun k => by rw [am,am,p1,q1],fun x => by rw [ds,ds,p2],fun x k => by rw [fl,fl,p1,q1,q3]⟩
  | .ov y X, j, h => by
    rw [blkC] at h
    obtain ⟨p1,p2,p3⟩ := y.am_lam (j:=j) h.tail
    obtain ⟨a,b⟩ := h X List.mem_cons_self
    refine ⟨fun k => ?_,fun x => by rw [ds,ds,p2],fun x k => by rw [fl,fl,p3]⟩
    rw [am,am,a,b]; simp only [p1]
  | .mk y x v, j, h => by
    rw [blkC] at h
    obtain ⟨p1,p2,p3⟩ := y.am_lam (j:=j) h
    refine ⟨fun k => ?_,fun x => ?_,fun x k => by simp only [fl]⟩
    · rw [am,am]; simp only [p1,p2,p3]
    · rw [ds,ds]; simp only [p1,p2]

theorem blk_sfx : ∀ (C : Co) {j q : ℕ} {B : Co}, (q,B) ∈ C.sfx j → X ∈ B.blkC → X ∈ C.blkC
  | .cat a b, j, q, B, m, h => by
    rcases List.mem_cons.mp m with m|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj m; exact h
    · rw [blkC]; exact List.mem_append_right _ (blk_sfx b m h)
  | .st _, j, q, B, m, h => by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact h
  | .ov _ _, j, q, B, m, h => by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact h
  | .mk _ _ _, j, q, B, m, h => by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact h

/-- The tapes that a word asks for depend on its small blocks only through the answers. -/
theorem asks_lam {l : List Pat} (h : ∀ X ∈ l, askL S X = askL S' X) : ∀ (C : Co) {j : ℕ}, (∀ X ∈ C.blkC, X ∈ l) → C.asks S j = C.asks S' j
  | .st _, j, _ => by rw [asks,asks]
  | .cat a b, j, q => by
    rw [blkC] at q
    rw [asks,asks,asks_lam h a fun X m => q X (List.mem_append_left _ m),asks_lam h b fun X m => q X (List.mem_append_right _ m)]
  | .ov a X, j, q => by
    rw [blkC] at q
    rw [asks,asks,asks_lam h a fun X m => q X (List.mem_cons_of_mem _ m),h X (q X List.mem_cons_self)]
  | .mk a _ _, j, q => by rw [blkC] at q; rw [asks,asks,asks_lam h a q]

end Co

/-! ## The small blocks that a level asks for -/

def askS (F : Fm) : List Pat := match F with
  | .row _ C _ _ => C.blkC.flatMap pcs
  | _ => []
/-- `asks` from the normal form. -/
def asksF (S : Pat → Option NONote) (U : Pat) (F : Fm) : List Pat := match F with
  | .lit _ => []
  | .stub V => [V.rows]
  | .row W C _ _ => ((C.sfx (slot W.rows)).map fun p => U.take (p.1-4)) ++ C.asks S (slot W.rows)
theorem asksF_eq : asksF S U (nfT U) = asks S U := rfl

theorem asksF_congr {F : Fm} (h : ∀ Z ∈ askS F, S Z = S' Z) : asksF S U F = asksF S' U F := by
  cases F with
  | lit _ => rfl
  | stub _ => rfl
  | row W C ps ls =>
    unfold asksF
    dsimp only
    rw [C.asks_lam (l:=C.blkC) (S:=S) (S':=S') (fun X m => by
      unfold askL; rw [clM_congr fun Z z => h Z (List.mem_flatMap.mpr ⟨X,m,z⟩)]) fun X m => m]

/-- **A level depends on `S` only through its answers on `askS`.** -/
theorem lev_congrS {F : Fm} (h : ∀ Z ∈ askS F, S Z = S' Z) : lev B ⟨S,t⟩ F = lev B ⟨S',t⟩ F := by
  unfold lev
  congr 1
  funext _
  cases F with
  | lit _ => rfl
  | stub _ => rfl
  | row W C ps ls =>
    dsimp only
    refine findSome_eq fun p m => ?_
    congr 1
    funext D
    have a : Co.LamAg p.2.blkC (letG ⟨S,t⟩) (letG ⟨S',t⟩) := fun X q => letG_congr fun Z z =>
      h Z (List.mem_flatMap.mpr ⟨X,C.blk_sfx (q:=p.1) (B:=p.2) m q,z⟩)
    unfold rowN
    rw [p.2.shC_lam a,p.2.prt_lam a]
    simp only [fun D => (p.2.am_lam (D:=D) (K:=keyG ⟨S,t⟩) (j:=p.1) a).1]
    rfl

theorem Sub.into (h : Sub T V) (a : InU U T) : InU U V := by
  obtain ⟨p,A,hp,hA,l,b,c⟩ := h; exact a.sub hp hA l b c

theorem Co.blk_in : ∀ (C : Co) {j : ℕ}, 4 < j → C.Full → (T.drop (j-4)).take (C.den j).length = C.den j → j-4+(C.den j).length ≤ T.length →
    X ∈ C.blkC → Sub T X
  | .st R, j, hj, f, h, l, m => absurd m List.not_mem_nil
  | .cat a b, j, hj, f, h, l, m => by
    rw [den] at h l
    rw [List.length_append] at l
    obtain ⟨h1,h2⟩ := seg_split h
    rw [blkC] at m
    rcases List.mem_append.mp m with m|m
    · exact a.blk_in hj f.1 h1 (by omega) m
    · exact b.blk_in (j:=j+(a.den j).length) (by omega) f.2 (by rw [show j+(a.den j).length-4 = j-4+(a.den j).length by omega]; exact h2) (by omega) m
  | .mk a _ _, j, hj, f, h, l, m => by
    rw [den] at h l
    rw [List.length_append] at l
    rw [blkC] at m
    exact a.blk_in hj f (seg_split h).1 (by omega) m
  | .ov a X', j, hj, f, h, l, m => by
    have p := Full.pos (c:=a) f j
    rw [den] at h l
    rw [List.length_append,relabel_length] at l
    obtain ⟨h1,h2⟩ := seg_split h
    rw [blkC] at m
    rcases List.mem_cons.mp m with rfl|m
    · rw [relabel_length] at h2
      exact ⟨j-3,j-4+(a.den j).length,by omega,by omega,by omega,by omega,h2.symm⟩
    · exact a.blk_in hj f h1 (by omega) m

/-- The small blocks that are asked for stand in the tape. -/
theorem askS_in (a : InU T U) (m : Z ∈ askS (nfT U)) : InU T Z := by
  unfold askS at m
  cases q : peelT U with
  | none =>
    rw [nf_none q] at m
    rcases baF_shape nfT U with e|⟨e1,e⟩ <;> rw [e] at m <;> exact absurd m List.not_mem_nil
  | some y =>
    obtain ⟨m0,d⟩ := y
    obtain ⟨ps,ls,e⟩ := nf_some q
    obtain ⟨wa,_,_⟩ := peel_some.mp q
    rw [e] at m
    obtain ⟨X,hX,m⟩ := List.mem_flatMap.mp m
    have hd := wa.2.2
    have := wa.1
    exact pcs_in ((d.blk_in (T:=U) (j:=4+m0) (by omega) wa.2.1.1.full (by rw [hd,show 4+m0-4 = m0 by omega,List.take_length])
      (by rw [hd,List.length_drop]; omega) hX).into a) m

/-! ## The filling -/

/-- The answers for small blocks, for literal leaves and for tapes; and the number of calls of the two literal tests. -/
structure Tbs where
  sm : Tab Pat (Option NONote)
  lf : Tab Pat (Option Desc)
  tp : Tab Pat (Option Desc)
  tk : ℕ
def Tbs.start : Tbs := ⟨.nil,.nil,.nil,0⟩
def Tbs.sOf (s : Tbs) (X : Pat) : Option NONote := (s.sm.look X).getD none
def Tbs.bOf (s : Tbs) (U : Pat) : Option Desc := (s.lf.look U).getD none
/-- The two tests of a level, from the tables. -/
def Tbs.rOf (s : Tbs) : Rdr := ⟨s.sOf,fun V => (s.tp.look V).getD none⟩

def addS (S : Pat → Option NONote) (s : Tbs) (Z : Pat) : Tbs := match s.sm.look Z with
  | some _ => s
  | none => {s with sm := s.sm.add Z (S Z), tk := s.tk+1}

def fillB (S : Pat → Option NONote) (B : Pat → Option Desc) : ℕ → Pat → Tbs → Tbs
  | 0, _, s => s
  | n+1, U, s => match s.tp.look U with
    | some _ => s
    | none =>
      let b := B U
      let s : Tbs := {s with lf := s.lf.add U b, tk := s.tk+1}
      match b.orElse fun _ => srcG U with
      | some D => {s with tp := s.tp.add U (some D)}
      | none =>
        let F := nfT U
        let s := (askS F).foldl (addS S) s
        let s := (asksF s.sOf U F).foldl (fun s V => fillB S B n V s) s
        {s with tp := s.tp.add U (rowsE s.rOf F)}

/-- The tables are right, and complete for every tape in the table of tapes. `f`: what a call costs, at most `C`. -/
structure TbsOk (S : Pat → Option NONote) (B : Pat → Option Desc) (f : Pat → ℕ) (C : ℕ) (s : Tbs) : Prop where
  sm : ∀ Z r, s.sm.look Z = some r → r = S Z
  lf : ∀ V r, s.lf.look V = some r → r = B V
  tp : ∀ V r, s.tp.look V = some r → r = cl S B V ∧ (s.lf.look V).isSome = true ∧
    (botT B V = none → (∀ Z ∈ askS (nfT V), (s.sm.look Z).isSome = true) ∧ ∀ W ∈ asks S V, (s.tp.look W).isSome = true)
  cost : s.sm.cost f + s.lf.cost f ≤ C*s.tk

/-- What a program on the tables does. -/
structure Fb (S : Pat → Option NONote) (B : Pat → Option Desc) (f : Pat → ℕ) (C : ℕ) (K : Finset Pat) (l : ℕ) (s s' : Tbs) : Prop where
  ok : TbsOk S B f C s'
  kS : ∀ Z r, s.sm.look Z = some r → s'.sm.look Z = some r
  kL : ∀ Z r, s.lf.look Z = some r → s'.lf.look Z = some r
  kT : ∀ Z r, s.tp.look Z = some r → s'.tp.look Z = some r
  new : ∀ V, l ≤ V.length → s'.tp.look V = s.tp.look V
  cnt : s'.tk + miss K s'.sm + miss K s'.tp ≤ s.tk + miss K s.sm + miss K s.tp

section
variable {f : Pat → ℕ} {C : ℕ} {K : Finset Pat} {s s' s'' : Tbs}

theorem Fb.refl (o : TbsOk S B f C s) : Fb S B f C K L s s := ⟨o,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ => rfl,le_rfl⟩
theorem Fb.trans (a : Fb S B f C K L s s') (b : Fb S B f C K L s' s'') : Fb S B f C K L s s'' :=
  ⟨b.ok,fun V r h => b.kS V r (a.kS V r h),fun V r h => b.kL V r (a.kL V r h),fun V r h => b.kT V r (a.kT V r h),
    fun V h => (b.new V h).trans (a.new V h),b.cnt.trans a.cnt⟩

theorem keep_some {ν : Type} {t t' : Tab Pat ν} (h : ∀ Z r, t.look Z = some r → t'.look Z = some r) (q : (t.look V).isSome = true) :
    (t'.look V).isSome = true := by
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp q; rw [h _ _ e]; rfl

theorem keep_add {ν : Type} {t : Tab Pat ν} {v : ν} (h : ∀ r, t.look U = some r → r = v) (Z : Pat) (r : ν) (q : t.look Z = some r) :
    (t.add U v).look Z = some r := by
  rw [Tab.look_add]
  split
  next e => subst e; rw [h r q]
  next => exact q

/-- A fold of programs that each put their tape into a table. -/
theorem fb_fold {step : Tbs → Pat → Tbs} {P : Tbs → Pat → Prop} (hP : ∀ {s s' : Tbs} {V : Pat}, Fb S B f C K L s s' → P s V → P s' V) :
    ∀ (l : List Pat) (s : Tbs), TbsOk S B f C s → (∀ V ∈ l, ∀ s, TbsOk S B f C s → Fb S B f C K L s (step s V) ∧ P (step s V) V) →
      Fb S B f C K L s (l.foldl step s) ∧ ∀ V ∈ l, P (l.foldl step s) V
  | [], s, o, _ => ⟨.refl o,fun _ m => absurd m List.not_mem_nil⟩
  | V::l, s, o, h => by
    obtain ⟨a,b⟩ := h V List.mem_cons_self s o
    obtain ⟨a',b'⟩ := fb_fold (step:=step) (P:=P) hP l (step s V) a.ok fun W m => h W (List.mem_cons_of_mem _ m)
    refine ⟨a.trans a',fun W m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact hP a' b
    · exact b' W m

theorem addS_spec (hf : f Z ≤ C) (m : Z ∈ K) (o : TbsOk S B f C s) : Fb S B f C K L s (addS S s Z) ∧ ((addS S s Z).sm.look Z).isSome = true := by
  unfold addS
  cases e : s.sm.look Z with
  | some r => exact ⟨.refl o,by rw [e]; rfl⟩
  | none =>
    dsimp only
    have kp : ∀ Z' r, s.sm.look Z' = some r → (s.sm.add Z (S Z)).look Z' = some r := keep_add fun r h => by rw [e] at h; cases h
    refine ⟨⟨⟨fun Z' r h => ?_,o.lf,fun V r h => ?_,?_⟩,kp,fun _ _ h => h,fun _ _ h => h,fun _ _ => rfl,?_⟩,by rw [Tab.look_add,if_pos rfl]; rfl⟩
    · dsimp only at h
      rw [Tab.look_add] at h
      split at h
      next q => rw [← q]; exact (Option.some.inj h).symm
      next => exact o.sm _ _ h
    · obtain ⟨a,b,c⟩ := o.tp V r h
      exact ⟨a,b,fun q => ⟨fun Z' z => keep_some kp ((c q).1 Z' z),(c q).2⟩⟩
    · dsimp only
      rw [Tab.cost_add]
      have := o.cost
      rw [Nat.mul_add,Nat.mul_one]; omega
    · dsimp only
      have := miss_add (v:=S Z) m e
      omega

/-- With complete tables, a level gives the answer of the test. -/
theorem TbsOk.lev (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D)
    (o : TbsOk S B f C s) (h : ∀ Z ∈ askS (nfT U), (s.sm.look Z).isSome = true) (h' : ∀ W ∈ asks S U, (s.tp.look W).isSome = true) :
    lev B s.rOf (nfT U) = cl S B U := by
  rw [cl_nf hS hB]
  refine (lev_congrS (S':=S) fun Z m => ?_).trans (lev_congr rfl fun V m => ?_)
  · obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp (h Z m)
    rw [Tbs.sOf,e]; exact o.sm _ _ e
  · obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp (h' V m)
    change (s.tp.look V).getD none = _
    rw [e]; exact (o.tp _ _ e).1

theorem cl_bot (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D)
    (h : botT B U = some D) : cl S B U = some D := by rw [cl_nf hS hB]; unfold Gen.lev; rw [nf_rows,h]; rfl

/-- **The filling is right, and calls the literal tests at most once for a tape.** -/
theorem fillB_spec (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) (U0 : Pat)
    (hf : ∀ X, InU U0 X → f X ≤ C) : ∀ (n : ℕ) (U : Pat) (s : Tbs), U.length < n → InU U0 U → TbsOk S B f C s →
      Fb S B f C (famOf U0) (U.length+1) s (fillB S B n U s) ∧ ((fillB S B n U s).tp.look U).isSome = true
  | 0, _, _, l, _, _ => absurd l (Nat.not_lt_zero _)
  | n+1, U, s, l, i, o => by
    rw [fillB]
    cases e : s.tp.look U with
    | some r => exact ⟨.refl o,by rw [e]; rfl⟩
    | none =>
      dsimp only
      have iK := fam_iff.mpr i
      -- the leaf
      generalize hs1 : ({s with lf := s.lf.add U (B U), tk := s.tk+1} : Tbs) = s1
      have sm1 : s1.sm = s.sm := by rw [← hs1]
      have tp1 : s1.tp = s.tp := by rw [← hs1]
      have lf1 : s1.lf = s.lf.add U (B U) := by rw [← hs1]
      have tk1 : s1.tk = s.tk+1 := by rw [← hs1]
      have kl : ∀ V r, s.lf.look V = some r → s1.lf.look V = some r := by
        rw [lf1]; exact keep_add fun r h => o.lf _ _ h
      have lU : (s1.lf.look U).isSome = true := by rw [lf1,Tab.look_add,if_pos rfl]; rfl
      have o1 : TbsOk S B f C s1 := by
        refine ⟨by rw [sm1]; exact o.sm,fun V r h => ?_,fun V r h => ?_,?_⟩
        · rw [lf1,Tab.look_add] at h
          split at h
          next q => rw [← q]; exact (Option.some.inj h).symm
          next => exact o.lf _ _ h
        · rw [tp1] at h
          obtain ⟨a,b,c⟩ := o.tp V r h
          exact ⟨a,keep_some kl b,by rw [sm1,tp1]; exact c⟩
        · rw [sm1,lf1,tk1,Tab.cost_add]
          have a := o.cost
          have b := hf U i
          rw [Nat.mul_add,Nat.mul_one]; omega
      -- the last step: the answer is put into the table of tapes
      have last : ∀ (s2 : Tbs) (v : Option Desc), Fb S B f C (famOf U0) U.length s1 s2 → v = cl S B U →
          (botT B U = none → (∀ Z ∈ askS (nfT U), (s2.sm.look Z).isSome = true) ∧ ∀ W ∈ asks S U, (s2.tp.look W).isSome = true) →
          Fb S B f C (famOf U0) (U.length+1) s {s2 with tp := s2.tp.add U v} ∧ ((s2.tp.add U v).look U).isSome = true := by
        intro s2 v F hv cp
        have e2 : s2.tp.look U = none := by rw [F.new U le_rfl,tp1]; exact e
        have kp : ∀ V r, s2.tp.look V = some r → (s2.tp.add U v).look V = some r := keep_add fun r h => by rw [e2] at h; cases h
        refine ⟨⟨⟨F.ok.sm,F.ok.lf,fun V r h => ?_,F.ok.cost⟩,fun V r h => F.kS V r (by rw [sm1]; exact h),fun V r h => F.kL V r (kl V r h),
          fun V r h => kp V r (F.kT V r (by rw [tp1]; exact h)),fun V h => ?_,?_⟩,by rw [Tab.look_add,if_pos rfl]; rfl⟩
        · dsimp only at h ⊢
          rw [Tab.look_add] at h
          split at h
          next q =>
            subst q
            obtain rfl := Option.some.inj h
            exact ⟨hv,keep_some F.kL lU,fun q => ⟨(cp q).1,fun W m => keep_some kp ((cp q).2 W m)⟩⟩
          next =>
            obtain ⟨a,b,c⟩ := F.ok.tp V r h
            exact ⟨a,b,fun q => ⟨(c q).1,fun W m => keep_some kp ((c q).2 W m)⟩⟩
        · dsimp only
          rw [Tab.look_add,if_neg (by rintro rfl; omega),F.new V (by omega),tp1]
        · have a := miss_add (v:=v) iK e2
          have b := F.cnt
          rw [sm1,tp1,tk1] at b
          dsimp only
          omega
      change Fb S B f C _ _ s (match botT B U with
        | some D => _
        | none => _) ∧ ((match botT B U with
        | some D => _
        | none => _ : Tbs).tp.look U).isSome = true
      cases hb : botT B U with
      | some D =>
        have r := last s1 (some D) (.refl o1) (cl_bot hS hB hb).symm fun q => by rw [hb] at q; cases q
        subst hs1; exact r
      | none =>
        dsimp only
        obtain ⟨F2,al2⟩ := fb_fold (L:=U.length) (K:=famOf U0) (step:=addS S) (P:=fun s Z => (s.sm.look Z).isSome = true)
          (fun F h => keep_some F.kS h) (askS (nfT U)) s1 o1 fun Z m s o => addS_spec (hf Z (askS_in i m)) (fam_iff.mpr (askS_in i m)) o
        generalize (askS (nfT U)).foldl (addS S) s1 = s2 at F2 al2
        have eA : asksF s2.sOf U (nfT U) = asks S U := (asksF_congr fun Z m => by
          obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp (al2 Z m)
          rw [Tbs.sOf,e]; exact F2.ok.sm _ _ e).trans asksF_eq
        rw [eA]
        obtain ⟨F3,al3⟩ := fb_fold (L:=U.length) (K:=famOf U0) (step:=fun s V => fillB S B n V s) (P:=fun s Z => (s.tp.look Z).isSome = true)
          (fun F h => keep_some F.kT h) (asks S U) s2 F2.ok fun V m s o => by
            have q := asks_in m
            obtain ⟨a,b⟩ := fillB_spec hS hB U0 hf n V s (by have := q.2; omega) (q.into i) o
            exact ⟨⟨a.ok,a.kS,a.kL,a.kT,fun W h => a.new W (by have := q.2; omega),a.cnt⟩,b⟩
        generalize (asks S U).foldl (fun s V => fillB S B n V s) s2 = s3 at F3 al3
        have al2' := fun Z m => keep_some F3.kS (al2 Z m)
        refine last s3 _ (F2.trans F3) ?_ fun _ => ⟨al2',al3⟩
        have q := F3.ok.lev hS hB al2' al3
        rw [← levE_eq,levE,nf_rows,hb] at q
        exact q

theorem Tbs.start_ok : TbsOk S B f C .start := ⟨fun _ _ h => (by cases h),fun _ _ h => (by cases h),fun _ _ h => (by cases h),by
  change 0+0 ≤ _; omega⟩
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

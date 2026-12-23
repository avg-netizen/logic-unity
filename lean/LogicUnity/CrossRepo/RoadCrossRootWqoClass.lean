import LogicUnity.CrossRepo.RoadCrossRootWqoCls
/-!
# CROSS-ROOT: a test for the recursive class that reads the normal form

`cl S B U` reads the normal form `nfT U` and calls itself for the parts of the steps, for first pieces of the placed blocks, and for the
shorter bases; all these tapes are shorter than `U`. No trees or words are enumerated. Two tests are left open: `S` for small blocks
(compare `smallG`) and `B` for literal leaves (compare `leafG`).
* **`cl_tree`**: if the answers of `S` and `B` are right, every answer of `cl S B` is the description of a tree with the given rows.
* **`cl_iff`**: if `S` and `B` are exact, `cl S B U = some D` exactly if some tree with the rows `U` has the description `D`.
* **`clT_iff`, `class_iff`**: the same without hypotheses, with the budgets computed from the rows. `clT` is a program, but its budgets
  are too large to run it where a literal test fails. `clQ N` has the budget `N` in the two tests; its answers are right (`clQ_tree`).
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
variable {g g' : Rdr} {S : Pat → Option NONote} {B : Pat → Option Desc}

/-- What a bottom has: a literal leaf, by the test `B`, or a source. -/
def botT (B : Pat → Option Desc) (U : Pat) : Option Desc := (B U).orElse fun _ => srcG U

/-- **One level of the test**, from the normal form. -/
def lev (B : Pat → Option Desc) (g : Rdr) (F : Fm) : Option Desc := (botT B F.rows).orElse fun _ => match F with
  | .lit _ => none
  | .stub V => (g.tp V.rows).map fun D => D.add [(none,omegaNote)]
  | .row W C _ _ => (C.sfx (slot W.rows)).findSome? fun p => (g.tp (F.rows.take (p.1-4))).bind fun D => rowN g D p.2 p.1

def clF (S : Pat → Option NONote) (B : Pat → Option Desc) : ℕ → Pat → Option Desc
  | 0, _ => none
  | n+1, U => lev B ⟨S,clF S B n⟩ (nfT U)

/-- **The test**, with the test `S` for small blocks and `B` for literal leaves. -/
def cl (S : Pat → Option NONote) (B : Pat → Option Desc) (U : Pat) : Option Desc := clF S B (U.length+1) U

theorem botT_tree (hB : ∀ U D, B U = some D → ∃ n, leafG n U = some D) (h : botT B U = some D) : ∃ s : Tr, s.rows = U ∧ s.desc = some D := by
  rcases orElse_split h with h|h
  · obtain ⟨n,h⟩ := hB _ _ h
    exact ⟨.leaf U n,by rw [Tr.rows],by rw [Tr.desc]; exact h⟩
  · obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next e => exact ⟨.src r.1,by rw [Tr.rows]; exact e.1,by rw [Tr.desc,if_pos e.2]; exact h⟩
    next => cases h

theorem baF_shape (g : Pat → Fm) (U : Pat) : baF g U = .lit U ∨ U = innRows (U.take (U.length-3)) ∧ baF g U = .stub (g (U.take (U.length-3))) := by
  unfold baF; split_ifs with q
  · exact .inr ⟨q,rfl⟩
  · exact .inl rfl

/-- The normal form of a tape without a word, and with one. -/
theorem nf_none (h : peelT U = none) : nfT U = baF nfT U := by rw [nf_eq,nf1,h]
theorem nf_some {d : Co} (h : peelT U = some (m,d)) : ∃ ps ls, nfT U = .row (baF nfT (U.take m)) d ps ls :=
  ⟨_,_,by rw [nf_eq,nf1,h]⟩

theorem ba_rows (U : Pat) : (baF nfT U).rows = U := baF_rows fun V _ => nf_rows V

/-- What `lev` finds has a tree. -/
theorem lev_tree (hB : ∀ U D, B U = some D → ∃ n, leafG n U = some D) (hg : SndR g) (h : lev B g (nfT U) = some D) : ∃ s : Tr, s.rows = U ∧ s.desc = some D := by
  unfold lev at h
  rw [nf_rows] at h
  rcases orElse_split h with h|h
  · exact botT_tree hB h
  cases q : peelT U with
  | none =>
    rw [nf_none q] at h
    rcases baF_shape nfT U with e|⟨e1,e⟩ <;> rw [e] at h
    · cases h
    · obtain ⟨F,hF,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s,e2,ds⟩ := hg.2 _ _ hF
      rw [nf_rows] at e2
      exact ⟨.stub s,by rw [Tr.rows,e2]; exact e1.symm,by rw [Tr.desc,ds]; rfl⟩
  | some y =>
    obtain ⟨m,d⟩ := y
    obtain ⟨ps,ls,e⟩ := nf_some q
    obtain ⟨wa,_,_⟩ := peel_some.mp q
    rw [e] at h
    obtain ⟨⟨q0,C⟩,mem,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨F,hF,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W,e2,dW⟩ := hg.2 _ _ hF
    have lm : (U.take m).length = m := by rw [List.length_take]; have := wa.1; omega
    rw [ba_rows,slot4,lm] at mem
    obtain ⟨_,l,dr⟩ := Co.sfx_den d wa.2.1.1 mem
    dsimp only at dr e2 h
    rw [wa.2.2,List.drop_drop] at dr
    have p := C.den q0
    have lq : q0-4 < U.length ∨ U.length ≤ q0-4 := Nat.lt_or_ge _ _
    have o := (Co.sfx_den d wa.2.1.1 mem).1.pos
    have lU : q0-4 < U.length := by
      rw [← dr,List.length_drop] at o; omega
    have sl : slot W.rows = q0 := by rw [slot4,e2,List.length_take]; omega
    rw [← sl] at h
    obtain ⟨s,e3,ds⟩ := rowN_tree hg dW h
    refine ⟨s,?_,ds⟩
    rw [e3,sl,← dr,e2,show m+(q0-(4+m)) = q0-4 by omega,List.take_append_drop]

/-- A described row over a described base is found. -/
theorem lev_row (hg : ExaR g) {W : Tr} {o : Op} {a : Wd} {s : Sp} {D0 : Desc} (hW : W.desc = some D) (r : Reads V D0) (sk : s.key = some k)
    (h : a.inc D0 k = some c) (e : finS o k D0 c = some E) (hf : o = .opn → a.fin k = true)
    (hD : D0 = D ∨ ∃ (X : Tr) (x : Expr), D0 = pureD x ∧ X.desc.bind asExpr = some x ∧ a.has X.rows = true ∧
      (cmpG D (pureD x) != .gt) = true ∧ (o ≠ .opn ∨ a.shut = true)) (eU : U = opRows o W.rows (a.den (slot W.rows))) :
    (lev B g (nfT U)).isSome = true := by
  have lW := (W.reads hW).len
  have hj : 4 < slot W.rows := slot_gt lW
  obtain ⟨C,oC,cC,dC,fC⟩ := rowN_of hg hW r sk h e hf hD
  obtain ⟨o1,r1,d1⟩ := opW_ok (o:=o) hj h
  rw [opW_rows] at eU
  have lC := oC.pos
  have wa : WordAt U W.rows.length ((opW o a).nf (slot W.rows)) := by
    refine ⟨⟨lW,by rw [eU,List.length_append,← dC]; omega⟩,by rw [← slot4]; exact ⟨o1,r1.code⟩,?_⟩
    rw [← slot4,d1,eU,List.drop_left]
  unfold lev
  refine isSome_orElse ?_
  cases q : peelT U with
  | none => exact absurd wa (peel_none.mp q _ _)
  | some y =>
    obtain ⟨m,d⟩ := y
    obtain ⟨ps,ls,e⟩ := nf_some q
    obtain ⟨wd,cd,mn⟩ := peel_some.mp q
    have ml : m ≤ W.rows.length := by
      by_contra l
      exact mn _ (by omega) _ wa
    have lm : (U.take m).length = m := by rw [List.length_take]; have := wd.1; omega
    rw [e]
    dsimp only
    rw [← e,nf_rows,ba_rows,slot4,lm]
    have sl : 4+m+(W.rows.drop m).length = slot W.rows := by rw [slot4,List.length_drop]; omega
    have mem := Co.sfx_of (A:=W.rows.drop m) (B:=C) (by have := wd.1; omega) wd.2.1.1 cd (by rw [sl]; exact oC) cC (by
      rw [wd.2.2,sl,dC,eU,List.drop_append_of_le_length ml])
    rw [sl] at mem
    refine findSome_of mem ?_
    dsimp only
    rw [slot4,Nat.add_sub_cancel_left,eU,List.take_left,(hg.2 _ _).mpr ⟨W,rfl,hW⟩,Option.bind_some,← slot4]
    exact fC

/-- Every described tree is found. -/
theorem lev_of (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) (hg : ExaR g) : ∀ {s : Tr}, s.rows = U → s.desc = some D → (lev B g (nfT U)).isSome = true
  | .leaf V n, e, h => by
    rw [Tr.rows] at e; subst e; rw [Tr.desc] at h
    unfold lev; rw [nf_rows]
    exact isSome_orElse' (isSome_orElse' (by rw [(hB _ _).mpr ⟨_,h⟩]; rfl))
  | .src p, e, h => by
    rw [Tr.rows] at e; subst e; rw [Tr.desc] at h
    split at h
    next l =>
      unfold lev; rw [nf_rows]
      exact isSome_orElse' (isSome_orElse (srcG_complete l))
    next => cases h
  | .stub W, e, h => by
    rw [Tr.rows] at e; subst e; rw [Tr.desc] at h
    obtain ⟨F,hF,_⟩ := Option.map_eq_some_iff.mp h
    have q := nf_none (peel_stub W.rows)
    have l : (innRows W.rows).take ((innRows W.rows).length-3) = W.rows := by
      have r := stub_rows W.rows
      have l : (innRows W.rows).length = W.rows.length+3 := by rw [r,List.length_append]; rfl
      rw [l,Nat.add_sub_cancel,r,List.take_left]
    have b : baF nfT (innRows W.rows) = .stub (nfT W.rows) := by unfold baF; rw [l,if_pos rfl]
    unfold lev
    refine isSome_orElse ?_
    rw [q,b]
    dsimp only
    rw [nf_rows,(hg.2 _ _).mpr ⟨W,rfl,hF⟩]; rfl
  | .row o W s a, e, h => by
    rw [Tr.rows] at e; rw [Tr.desc] at h
    obtain ⟨F,hF,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    exact lev_row hg hF (W.reads hF) hk hc h (fun q => by
      cases r : a.fin k with
      | true => rfl
      | false => exact absurd ⟨q,r⟩ ne) (.inl rfl) e.symm
  | .big o W X s a, e, h => by
    rw [Tr.rows] at e; rw [Tr.desc] at h
    obtain ⟨F,hF,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next q =>
    obtain ⟨G,hG,ax⟩ := Option.bind_eq_some_iff.mp hx
    have r := X.reads hG
    rw [asExpr_some ax] at r
    exact lev_row hg hF r hk hc h (fun e => (q.1.resolve_left (fun n => n e)).2)
      (.inr ⟨X,x,rfl,hx,q.2.1,q.2.2,q.1.imp id And.left⟩) e.symm

/-- **One level of the test is exact**, if the test for the smaller tapes is. -/
theorem lev_iff (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) (hg : ExaR g) : lev B g (nfT U) = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D := by
  refine ⟨lev_tree (fun U D => (hB U D).mp) hg.snd,fun ⟨s,e,h⟩ => ?_⟩
  obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp (lev_of hB hg e h)
  obtain ⟨s',e',h'⟩ := lev_tree (fun U D => (hB U D).mp) hg.snd hF
  have r := s'.reads h'
  rw [e',← e] at r
  rw [hF,r.unique (s.reads h)]

/-! ## Only shorter tapes are used -/

theorem findSome_eq {α β : Type} {f f' : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = f' a) → l.findSome? f = l.findSome? f'
  | [], _ => rfl
  | a::l, h => by
    rw [List.findSome?_cons,List.findSome?_cons,h a List.mem_cons_self,findSome_eq fun b m => h b (List.mem_cons_of_mem _ m)]

/-- The two readers agree on the tapes with fewer than `L` rows. -/
def Agree (L : ℕ) (g g' : Rdr) : Prop := g.sm = g'.sm ∧ ∀ V : Pat, V.length < L → g.tp V = g'.tp V

theorem keyG_agree (a : Agree L g g') (hj : 4 < j) (l : T.length ≤ L) : keyG g j T = keyG g' j T := by
  unfold keyG
  cases h : stepOf j T with
  | none => rfl
  | some s =>
    rcases s with _|⟨i,P,Q⟩
    · rfl
    · have q := congrArg List.length ((stepOf_iff hj).mp h).2
      rw [show Sc.step (some (i,P,Q)) j = stp i P Q j from rfl,stp_len] at q
      change (((g.tp P).bind asExpr).bind fun u => ((g.tp Q).bind asExpr).map fun v => some (i,u,v)) =
        (((g'.tp P).bind asExpr).bind fun u => ((g'.tp Q).bind asExpr).map fun v => some (i,u,v))
      rw [a.2 P (by omega),a.2 Q (by omega)]

theorem digG_agree (a : Agree L g g') (l : X.length < L) : (letG g).dig X = (letG g').dig X := by
  change digG g X = digG g' X
  unfold digG
  rw [a.1]
  congr 1
  funext _
  congr 1
  funext i
  rw [a.2 (X.take i) (by rw [List.length_take]; omega)]

theorem cls_agree (a : Agree L g g') : (letG g).cls = (letG g').cls := by
  change clM g.sm = clM g'.sm; rw [a.1]

namespace Co

theorem top_agree (a : Agree L g g') : ∀ (C : Co) {j : ℕ}, 4 < j → (C.den j).length ≤ L → top (keyG g) C j = top (keyG g') C j
  | .st T, j, hj, l => by rw [top,top]; exact keyG_agree a hj l
  | .cat x y, j, hj, l => by
    rw [den,List.length_append] at l
    rw [top,top,top_agree a x hj (by omega),top_agree a y (by omega) (by omega)]
  | .ov x _, j, hj, l => by rw [den,List.length_append] at l; exact top_agree a x hj (by omega)
  | .mk x _ _, j, hj, l => by rw [den,List.length_append] at l; exact top_agree a x hj (by omega)

theorem lastK_agree (a : Agree L g g') : ∀ (C : Co) {j : ℕ}, 4 < j → (C.den j).length ≤ L → lastK (keyG g) C j = lastK (keyG g') C j
  | .st T, j, hj, l => top_agree a (.st T) hj l
  | .cat x y, j, hj, l => by
    rw [den,List.length_append] at l
    rw [lastK,lastK,lastK_agree a y (by omega) (by omega)]
  | .ov x _, j, hj, l => by rw [den,List.length_append] at l; exact top_agree a x hj (by omega)
  | .mk x _ _, j, hj, l => by rw [den,List.length_append] at l; exact top_agree a x hj (by omega)

theorem prt_agree (a : Agree L g g') : ∀ (C : Co) {j : ℕ}, C.Full → 4 < j → (C.den j).length ≤ L →
    prt (keyG g) (letG g) C j = prt (keyG g') (letG g') C j
  | .st T, j, _, hj, l => by rw [prt,prt,keyG_agree a hj (T:=T) l]
  | .cat x y, j, f, hj, l => by
    rw [den,List.length_append] at l
    rw [prt,prt,prt_agree a x f.1 hj (by omega),prt_agree a y f.2 (by omega) (by omega)]
  | .ov x X, j, f, hj, l => by
    have p := Full.pos (c:=x) f j
    rw [den,List.length_append,relabel_length] at l
    rw [prt,prt,prt_agree a x f hj (by omega),digG_agree a (by omega)]
  | .mk x _ _, j, f, hj, l => by
    rw [den,List.length_append] at l
    rw [prt,prt,prt_agree a x f hj (by omega)]

theorem shC_agree (a : Agree L g g') : ∀ (C : Co) {j : ℕ}, C.Full → (C.den j).length ≤ L → shC (letG g) C j = shC (letG g') C j
  | .st T, j, _, l => by rw [shC,shC]
  | .cat x y, j, f, l => by rw [shC,shC]
  | .ov x X, j, f, l => by
    have p := Full.pos (c:=x) f j
    rw [den,List.length_append,relabel_length] at l
    rw [shC,shC,digG_agree a (by omega)]
  | .mk x _ _, j, f, l => by rw [shC,shC]

theorem am_agree (a : Agree L g g') : ∀ (C : Co) {j : ℕ}, C.Full → 4 < j → (C.den j).length ≤ L →
    (∀ k, am (keyG g) (letG g) D C j k = am (keyG g') (letG g') D C j k) ∧
    (∀ x, ds (keyG g) (letG g) D C j x = ds (keyG g') (letG g') D C j x) ∧
    ∀ x k, fl (keyG g) (letG g) D C j x k = fl (keyG g') (letG g') D C j x k
  | .st T, j, _, hj, l => ⟨fun k => by rw [am,am,keyG_agree a hj (T:=T) l],fun x => by rw [ds,ds],fun x k => by simp only [fl]⟩
  | .cat y z, j, f, hj, l => by
    rw [den,List.length_append] at l
    obtain ⟨p1,p2,p3⟩ := am_agree a y f.1 hj (by omega)
    obtain ⟨q1,q2,q3⟩ := am_agree a z (j:=j+(y.den j).length) f.2 (by omega) (by omega)
    exact ⟨fun k => by rw [am,am,p1,q1],fun x => by rw [ds,ds,p2],fun x k => by rw [fl,fl,p1,q1,q3]⟩
  | .ov y X, j, f, hj, l => by
    have p := Full.pos (c:=y) f j
    rw [den,List.length_append,relabel_length] at l
    obtain ⟨p1,p2,p3⟩ := am_agree a y f hj (by omega)
    refine ⟨fun k => ?_,fun x => by rw [ds,ds,p2],fun x k => by rw [fl,fl,p3]⟩
    rw [am,am,digG_agree a (X:=X) (by omega),cls_agree a,top_agree a y hj (by omega)]
    simp only [p1]
    split
    next T hT =>
      obtain rfl := asSt_some hT
      rw [keyG_agree a hj (T:=T) (by rw [den] at l; omega)]
    next => rfl
  | .mk y x v, j, f, hj, l => by
    rw [den,List.length_append] at l
    obtain ⟨p1,p2,p3⟩ := am_agree a y f hj (by omega)
    refine ⟨fun k => ?_,fun x => ?_,fun x k => by simp only [fl]⟩
    · rw [am,am,top_agree a y hj (by omega)]; simp only [p1,p2,p3]
    · rw [ds,ds,top_agree a y hj (by omega)]; simp only [p1,p2]

end Co

theorem rowN_agree (a : Agree L g g') {C : Co} (f : C.Full) (hj : 4 < j) (l : (C.den j).length ≤ L) : rowN g D C j = rowN g' D C j := by
  unfold rowN
  rw [C.lastK_agree a hj l,C.shC_agree a f l,C.prt_agree a f hj l]
  simp only [fun D => (C.am_agree (D:=D) a f hj l).1]

theorem lev_agree (a : Agree U.length g g') : lev B g (nfT U) = lev B g' (nfT U) := by
  unfold lev
  congr 1
  funext _
  rw [nf_rows]
  cases q : peelT U with
  | none =>
    rw [nf_none q]
    rcases baF_shape nfT U with e|⟨e1,e⟩ <;> rw [e]
    have := congrArg List.length e1
    rw [stub_rows,List.length_append] at this
    dsimp only
    rw [nf_rows,a.2 _ (by rw [this]; simp)]
  | some y =>
    obtain ⟨m,d⟩ := y
    obtain ⟨ps,ls,e⟩ := nf_some q
    obtain ⟨wa,_,_⟩ := peel_some.mp q
    rw [e]
    dsimp only
    have lm : (U.take m).length = m := by rw [List.length_take]; have := wa.1; omega
    rw [ba_rows,slot4,lm]
    refine findSome_eq fun p mem => ?_
    obtain ⟨o,l,dr⟩ := Co.sfx_den d wa.2.1.1 (B:=p.2) (q:=p.1) mem
    have o1 := o.pos
    rw [wa.2.2,List.drop_drop] at dr
    have e1 := congrArg List.length dr
    rw [List.length_drop] at e1
    have := wa.1
    rw [a.2 (U.take (p.1-4)) (by rw [List.length_take]; omega)]
    congr 1
    funext D
    exact rowN_agree a o.full (by omega) (by omega)

/-! ## The test -/

/-- For right tests: every answer is right. -/
theorem clF_tree (hS : ∀ X f, S X = some f → ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D → ∃ n, leafG n U = some D) :
    ∀ (n : ℕ) (U : Pat) (D : Desc), clF S B n U = some D → ∃ s : Tr, s.rows = U ∧ s.desc = some D
  | 0, _, _, h => by cases h
  | n+1, U, D, h => lev_tree hB (g:=⟨S,clF S B n⟩) ⟨hS,clF_tree hS hB n⟩ h

/-- **Every answer of the test is right**, if the answers of the two tests are. -/
theorem cl_tree (hS : ∀ X f, S X = some f → ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D → ∃ n, leafG n U = some D)
    (h : cl S B U = some D) : ∃ s : Tr, s.rows = U ∧ s.desc = some D := clF_tree hS hB _ _ _ h

theorem clF_eq (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) :
    ∀ (n : ℕ) (U : Pat), U.length < n → clF S B n U = descT U
  | 0, _, h => by omega
  | n+1, U, h => by
    have a : Agree U.length ⟨S,clF S B n⟩ ⟨S,descT⟩ := ⟨rfl,fun V l => clF_eq hS hB n V (by omega)⟩
    rw [clF,lev_agree a]
    ext D
    rw [lev_iff hB (g:=⟨S,descT⟩) ⟨hS,descT_iff⟩,descT_iff]

/-- **Part 3.** With exact tests for small blocks and for literal leaves, the test returns exactly the descriptions of the trees with the
given rows. -/
theorem cl_iff (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) :
    cl S B U = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D := by
  rw [cl,clF_eq hS hB _ U (Nat.lt_succ_self _),descT_iff]

/-- The test reads the normal form, and calls itself for shorter tapes only (`lev_agree`). -/
theorem cl_nf (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) :
    cl S B U = lev B ⟨S,cl S B⟩ (nfT U) := by
  have a : Agree U.length ⟨S,cl S B⟩ ⟨S,clF S B U.length⟩ :=
    ⟨rfl,fun V l => (clF_eq hS hB _ V (Nat.lt_succ_self _)).trans (clF_eq hS hB _ V l).symm⟩
  rw [lev_agree a]; rfl

/-! ## Tests with a budget -/

/-- The test for literal leaves with the budget computed from the rows. -/
def lfT (U : Pat) : Option Desc := leafG (rowsFuel U.length) U
theorem lfT_iff (U : Pat) (D : Desc) : lfT U = some D ↔ ∃ n, leafG n U = some D :=
  ⟨fun h => ⟨rowsFuel U.length,h⟩,fun ⟨_,h⟩ => leafG_enough le_rfl h⟩

/-- The test with the computed budgets. -/
def clT : Pat → Option Desc := cl smT lfT
/-- The test with the budget `N` for small blocks and literal leaves. -/
def clQ (N : ℕ) : Pat → Option Desc := cl (smallG N) (leafG N)

theorem clT_iff : clT U = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D := by unfold clT; exact cl_iff smT_iff lfT_iff

/-- So parts 1 and 2 can be used with `clT` as the reader of the parts, without `descT`. -/
theorem clT_exact : ExaR ⟨smT,clT⟩ := ⟨smT_iff,fun _ _ => clT_iff⟩

theorem clQ_tree {N : ℕ} (h : clQ N U = some D) : ∃ s : Tr, s.rows = U ∧ s.desc = some D :=
  cl_tree (S:=smallG N) (B:=leafG N) (fun _ _ h => ⟨N,h⟩) (fun _ _ h => ⟨N,h⟩) h

theorem clT_nf (U : Pat) : clT U = lev lfT ⟨smT,clT⟩ (nfT U) := by
  unfold clT; exact cl_nf smT_iff lfT_iff

/-- **The recursive class, from the normal form.** -/
theorem class_iff (U : Pat) : TreeBase U ↔ (lev lfT ⟨smT,clT⟩ (nfT U)).isSome = true := by
  rw [← clT_nf,Option.isSome_iff_exists]
  simp only [clT_iff]
  constructor
  · rintro ⟨s,e,h⟩
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨D,s,e,h⟩
  · rintro ⟨D,s,e,h⟩
    exact ⟨s,e,by rw [h]; rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

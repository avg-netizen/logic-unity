import LogicUnity.CrossRepo.RoadCrossRootWqoClass
import LogicUnity.CrossRepo.RoadCrossRootFastUse
/-!
# CROSS-ROOT: the test from the normal form, with a table

`asks S U`: the tapes that one level of the test `cl S B` asks for. `fill S B` reads each of them once and keeps the answers in a table.
* **`lev_congr`**: a level depends only on the answers for `asks S U`.
* **`asks_in`**: all these tapes stand in `U`, up to their labels.
* **`fill_spec`**: the table is right (its answers are those of `cl S B`), closed under `asks`, and contains the tape; and the number of
  levels, so of literal tests, is at most `2*(rows+1)^3` (`fill_calls`).
The number of small-block tests inside one level is not bounded here.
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
variable {g g' : Rdr} {S : Pat → Option NONote} {B : Pat → Option Desc}

/-! ## The tapes that are asked for -/

/-- The parts of a step. -/
def askK (j : ℕ) (T : Pat) : List Pat := match stepOf j T with
  | some (some (_,P,Q)) => [P,Q]
  | _ => []
/-- The first pieces of a letter, if the letter is not a small block. -/
def askL (S : Pat → Option NONote) (X : Pat) : List Pat :=
  if (clM S X [(none,0)]).isSome = true then [] else (List.range (X.length+1)).map fun i => X.take i
/-- The parts and letters of a word. -/
def Co.asks (S : Pat → Option NONote) : Co → ℕ → List Pat
  | .st T, j => askK j T
  | .cat a b, j => a.asks S j ++ b.asks S (j+(a.den j).length)
  | .ov a X, j => a.asks S j ++ if a.asSt = none then [] else askL S X
  | .mk a _ _, j => a.asks S j
/-- The tapes that one level asks for. -/
def asks (S : Pat → Option NONote) (U : Pat) : List Pat := match nfT U with
  | .lit _ => []
  | .stub V => [V.rows]
  | .row W C _ _ => ((C.sfx (slot W.rows)).map fun p => U.take (p.1-4)) ++ C.asks S (slot W.rows)

/-! ## A level depends on these tapes only -/

theorem keyG_congr (h : ∀ V ∈ askK j T, g.tp V = g'.tp V) : keyG g j T = keyG g' j T := by
  unfold keyG
  unfold askK at h
  cases e : stepOf j T with
  | none => rfl
  | some s =>
    rcases s with _|⟨i,P,Q⟩
    · rfl
    · rw [e] at h
      change (((g.tp P).bind asExpr).bind fun u => ((g.tp Q).bind asExpr).map fun v => some (i,u,v)) =
        (((g'.tp P).bind asExpr).bind fun u => ((g'.tp Q).bind asExpr).map fun v => some (i,u,v))
      rw [h P List.mem_cons_self,h Q (List.mem_cons_of_mem _ List.mem_cons_self)]

theorem digG_congr (a : g.sm = g'.sm) (h : ∀ V ∈ askL g.sm X, g.tp V = g'.tp V) : (letG g).dig X = (letG g').dig X := by
  change digG g X = digG g' X
  unfold digG
  rw [← a]
  unfold askL at h
  cases q : clM g.sm X [(none,0)] with
  | some y => rfl
  | none =>
    rw [q,if_neg (by simp)] at h
    change List.findSome? _ _ = List.findSome? _ _
    exact findSome_eq fun i m => by rw [h _ (List.mem_map_of_mem m)]

theorem cls_congr (a : g.sm = g'.sm) : (letG g).cls = (letG g').cls := by change clM g.sm = clM g'.sm; rw [a]

namespace Co

theorem top_congr : ∀ (C : Co) {j : ℕ}, (∀ V ∈ C.asks S j, g.tp V = g'.tp V) → top (keyG g) C j = top (keyG g') C j
  | .st T, j, h => by rw [top,top]; exact keyG_congr h
  | .cat x y, j, h => by
    rw [asks] at h
    rw [top,top,top_congr x fun V m => h V (List.mem_append_left _ m),top_congr y fun V m => h V (List.mem_append_right _ m)]
  | .ov x _, j, h => by rw [asks] at h; exact top_congr x fun V m => h V (List.mem_append_left _ m)
  | .mk x _ _, j, h => by rw [asks] at h; exact top_congr x h

theorem lastK_congr : ∀ (C : Co) {j : ℕ}, (∀ V ∈ C.asks S j, g.tp V = g'.tp V) → lastK (keyG g) C j = lastK (keyG g') C j
  | .st T, j, h => top_congr (.st T) h
  | .cat x y, j, h => by
    rw [asks] at h
    rw [lastK,lastK,lastK_congr y fun V m => h V (List.mem_append_right _ m)]
  | .ov x _, j, h => by rw [asks] at h; exact top_congr x fun V m => h V (List.mem_append_left _ m)
  | .mk x _ _, j, h => by rw [asks] at h; exact top_congr x h

theorem prt_congr (a : g.sm = g'.sm) : ∀ (C : Co) {j : ℕ}, (∀ V ∈ C.asks g.sm j, g.tp V = g'.tp V) →
    prt (keyG g) (letG g) C j = prt (keyG g') (letG g') C j
  | .st T, j, h => by rw [prt,prt,keyG_congr h]
  | .cat x y, j, h => by
    rw [asks] at h
    rw [prt,prt,prt_congr a x fun V m => h V (List.mem_append_left _ m),prt_congr a y fun V m => h V (List.mem_append_right _ m)]
  | .ov x X, j, h => by
    rw [asks] at h
    rw [prt,prt,prt_congr a x fun V m => h V (List.mem_append_left _ m)]
    split
    · rfl
    next q => rw [digG_congr a fun V m => h V (List.mem_append_right _ (by rw [if_neg q]; exact m))]
  | .mk x _ _, j, h => by rw [asks] at h; rw [prt,prt,prt_congr a x h]

theorem shC_congr (a : g.sm = g'.sm) : ∀ (C : Co) {j : ℕ}, (∀ V ∈ C.asks g.sm j, g.tp V = g'.tp V) → shC (letG g) C j = shC (letG g') C j
  | .st T, j, _ => by rw [shC,shC]
  | .cat x y, j, _ => by rw [shC,shC]
  | .ov x X, j, h => by
    rw [asks] at h
    rw [shC,shC]
    cases q : x.asSt with
    | none => rfl
    | some T =>
      dsimp only
      rw [digG_congr a fun V m => h V (List.mem_append_right _ (by rw [if_neg (by rw [q]; simp)]; exact m))]
  | .mk x _ _, j, _ => by rw [shC,shC]

theorem am_congr (a : g.sm = g'.sm) : ∀ (C : Co) {j : ℕ}, (∀ V ∈ C.asks g.sm j, g.tp V = g'.tp V) →
    (∀ k, am (keyG g) (letG g) D C j k = am (keyG g') (letG g') D C j k) ∧
    (∀ x, ds (keyG g) (letG g) D C j x = ds (keyG g') (letG g') D C j x) ∧
    ∀ x k, fl (keyG g) (letG g) D C j x k = fl (keyG g') (letG g') D C j x k
  | .st T, j, h => ⟨fun k => by rw [am,am,keyG_congr h],fun x => by rw [ds,ds],fun x k => by simp only [fl]⟩
  | .cat y z, j, h => by
    rw [asks] at h
    obtain ⟨p1,p2,p3⟩ := am_congr a y fun V m => h V (List.mem_append_left _ m)
    obtain ⟨q1,q2,q3⟩ := am_congr a z fun V m => h V (List.mem_append_right _ m)
    exact ⟨fun k => by rw [am,am,p1,q1],fun x => by rw [ds,ds,p2],fun x k => by rw [fl,fl,p1,q1,q3]⟩
  | .ov y X, j, h => by
    rw [asks] at h
    obtain ⟨p1,p2,p3⟩ := am_congr a y fun V m => h V (List.mem_append_left _ m)
    refine ⟨fun k => ?_,fun x => by rw [ds,ds,p2],fun x k => by rw [fl,fl,p3]⟩
    rw [am,am,cls_congr a,top_congr y fun V m => h V (List.mem_append_left _ m)]
    simp only [p1]
    cases q : y.asSt with
    | none => rfl
    | some T =>
      obtain rfl := asSt_some q
      dsimp only
      rw [digG_congr a fun V m => h V (List.mem_append_right _ (by rw [if_neg (by rw [q]; simp)]; exact m)),
        keyG_congr (T:=T) fun V m => h V (List.mem_append_left _ m)]
  | .mk y x v, j, h => by
    rw [asks] at h
    obtain ⟨p1,p2,p3⟩ := am_congr a y h
    refine ⟨fun k => ?_,fun x => ?_,fun x k => by simp only [fl]⟩
    · rw [am,am,top_congr y h]; simp only [p1,p2,p3]
    · rw [ds,ds,top_congr y h]; simp only [p1,p2]

/-- The last words ask for no more. -/
theorem asks_sfx : ∀ (C : Co) {j q : ℕ} {B : Co}, (q,B) ∈ C.sfx j → V ∈ B.asks S q → V ∈ C.asks S j
  | .cat a b, j, q, B, m, h => by
    rcases List.mem_cons.mp m with m|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj m; exact h
    · rw [asks]; exact List.mem_append_right _ (asks_sfx b m h)
  | .st _, j, q, B, m, h => by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact h
  | .ov _ _, j, q, B, m, h => by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact h
  | .mk _ _ _, j, q, B, m, h => by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact h

end Co

theorem rowN_congr (a : g.sm = g'.sm) {C : Co} (h : ∀ V ∈ C.asks g.sm j, g.tp V = g'.tp V) : rowN g D C j = rowN g' D C j := by
  unfold rowN
  rw [C.lastK_congr h,C.shC_congr a h,C.prt_congr a h]
  simp only [fun D => (C.am_congr (D:=D) a h).1]

/-- **A level depends only on the answers for `asks`.** -/
theorem lev_congr (a : g.sm = g'.sm) (h : ∀ V ∈ asks g.sm U, g.tp V = g'.tp V) : lev B g (nfT U) = lev B g' (nfT U) := by
  unfold lev
  congr 1
  funext _
  unfold asks at h
  rw [nf_rows]
  cases e : nfT U with
  | lit _ => rfl
  | stub V => rw [e] at h; dsimp only; rw [h _ (List.mem_singleton_self _)]
  | row W C ps ls =>
    rw [e] at h
    dsimp only at h ⊢
    refine findSome_eq fun p m => ?_
    rw [h _ (List.mem_append_left _ (List.mem_map_of_mem m))]
    congr 1
    funext D
    exact rowN_congr a fun V v => h V (List.mem_append_right _ (C.asks_sfx (q:=p.1) (B:=p.2) m v))

/-! ## The tapes stand in the tape -/

theorem seg_split {T A B : Pat} (h : (T.drop m).take (A++B).length = A++B) : (T.drop m).take A.length = A ∧ (T.drop (m+A.length)).take B.length = B := by
  constructor
  · have := congrArg (List.take A.length) h
    rw [List.take_take,List.take_left,List.length_append,show min A.length (A.length+B.length) = A.length by omega] at this
    exact this
  · have := congrArg (List.drop A.length) h
    rw [List.drop_take,List.drop_left,List.drop_drop,List.length_append,Nat.add_sub_cancel_left] at this
    exact this

/-- `V` stands in `T` after the first row, up to its labels. -/
def Sub (T V : Pat) : Prop := ∃ p A, 0 < p ∧ 0 < A ∧ p ≤ A+1 ∧ A+V.length ≤ T.length ∧ relabel p A V = (T.drop A).take V.length
/-- A shorter tape in `T`. -/
def Inn (T V : Pat) : Prop := ((∃ n, V = T.take n) ∨ Sub T V) ∧ V.length < T.length

theorem Sub.take (h : Sub T V) (m : ℕ) : Sub T (V.take m) := by
  obtain ⟨p,A,hp,hA,a,b,c⟩ := h
  have l : (V.take m).length = min m V.length := List.length_take
  refine ⟨p,A,hp,hA,a,by omega,?_⟩
  rw [show relabel p A (V.take m) = (relabel p A V).take m from List.map_take,c,List.take_take,l]

/-- What stands in `T` stands in every tape in which `T` stands. -/
theorem Inn.into (h : Inn T V) (a : InU U T) : InU U V := by
  rcases h.1 with ⟨n,rfl⟩|⟨p,A,hp,hA,l,b,c⟩
  · exact a.take n
  · exact a.sub hp hA l b c

theorem askK_in {R T : Pat} (hj : 4 < j) (h : (T.drop (j-4)).take R.length = R) (l : j-4+R.length ≤ T.length) (m : V ∈ askK j R) : Inn T V := by
  unfold askK at m
  split at m
  swap
  · exact absurd m List.not_mem_nil
  next i P Q e =>
  have e := ((stepOf_iff hj).mp e).2
  replace e : R = stp i P Q j := e
  obtain ⟨M,lM,row⟩ := inscribe_rows P Q (lifted epsStep i) j
  have lt := lifted_eq j i
  change stp i P Q j = _ at row
  generalize lifted epsStep i j = K at *
  rw [show j+K.length-2+2 = j+K.length by omega,show j+K.length-4+(4+P.length) = j+K.length+P.length by omega] at row
  rw [← e] at row
  have len := congrArg List.length row
  simp only [List.length_append,relabel_len,lM] at len
  have h1 := h
  rw [row] at h1
  have s3 := seg_split (seg_split (seg_split h1).2).2
  have sQ := s3.2
  have sP := s3.1
  simp only [relabel_len,lM] at sP sQ
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(.inr ⟨j+K.length-1,j+K.length,by omega,by omega,by omega,by omega,?_⟩),by omega⟩
    rw [← sP]; congr 2; omega
  · rw [List.mem_singleton.mp m]
    refine ⟨(.inr ⟨j+K.length-3,j+K.length+P.length,by omega,by omega,by omega,by omega,?_⟩),by omega⟩
    rw [← sQ]; congr 2; omega

theorem Co.asks_in : ∀ (C : Co) {j : ℕ}, 4 < j → C.Full → (T.drop (j-4)).take (C.den j).length = C.den j → j-4+(C.den j).length ≤ T.length →
    V ∈ C.asks S j → Inn T V
  | .st R, j, hj, f, h, l, m => askK_in hj h l m
  | .cat a b, j, hj, f, h, l, m => by
    rw [den] at h l
    rw [List.length_append] at l
    obtain ⟨h1,h2⟩ := seg_split h
    rw [asks] at m
    rcases List.mem_append.mp m with m|m
    · exact a.asks_in hj f.1 h1 (by omega) m
    · exact b.asks_in (by omega) f.2 (by rw [show j+(a.den j).length-4 = j-4+(a.den j).length by omega]; exact h2) (by omega) m
  | .mk a _ _, j, hj, f, h, l, m => by
    rw [den] at h l
    rw [List.length_append] at l
    rw [asks] at m
    exact a.asks_in hj f (seg_split h).1 (by omega) m
  | .ov a X, j, hj, f, h, l, m => by
    have p := Full.pos (c:=a) f j
    rw [den] at h l
    rw [List.length_append,relabel_length] at l
    obtain ⟨h1,h2⟩ := seg_split h
    rw [asks] at m
    rcases List.mem_append.mp m with m|m
    · exact a.asks_in hj f h1 (by omega) m
    split at m
    · exact absurd m List.not_mem_nil
    unfold askL at m
    split at m
    · exact absurd m List.not_mem_nil
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rw [relabel_length] at h2
    refine ⟨.inr (Sub.take (V:=X) ⟨j-3,j-4+(a.den j).length,by omega,by omega,by omega,by omega,h2.symm⟩ i),?_⟩
    rw [List.length_take]; omega

/-- **All tapes that are asked for are shorter, and stand in the tape.** -/
theorem asks_in (m : V ∈ asks S U) : Inn U V := by
  unfold asks at m
  cases q : peelT U with
  | none =>
    rw [nf_none q] at m
    rcases baF_shape nfT U with e|⟨e1,e⟩ <;> rw [e] at m
    · exact absurd m List.not_mem_nil
    · rw [List.mem_singleton.mp m,nf_rows]
      have := congrArg List.length e1
      rw [stub_rows,List.length_append] at this
      exact ⟨.inl ⟨_,rfl⟩,by rw [this]; simp⟩
  | some y =>
    obtain ⟨m0,d⟩ := y
    obtain ⟨ps,ls,e⟩ := nf_some q
    obtain ⟨wa,_,_⟩ := peel_some.mp q
    rw [e] at m
    dsimp only at m
    have lm : (U.take m0).length = m0 := by rw [List.length_take]; have := wa.1; omega
    rw [ba_rows,slot4,lm] at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp m
      obtain ⟨o,l,dr⟩ := Co.sfx_den d wa.2.1.1 (B:=p.2) (q:=p.1) mem
      have o1 := o.pos
      rw [wa.2.2,List.drop_drop] at dr
      have e1 := congrArg List.length dr
      rw [List.length_drop] at e1
      exact ⟨.inl ⟨_,rfl⟩,by rw [List.length_take]; omega⟩
    · have hd := wa.2.2
      have := wa.1
      exact d.asks_in (by omega) wa.2.1.1.full (by rw [hd,show 4+m0-4 = m0 by omega,List.take_length])
        (by rw [hd,List.length_drop]; omega) m

/-! ## The table -/

abbrev Tb := Tab Pat (Option Desc)
/-- The answers in a table. -/
def tabR (S : Pat → Option NONote) (t : Tb) : Rdr := ⟨S,fun V => (t.look V).getD none⟩

/-- Read `U` and all that it asks for, each tape once; the second component counts the levels. -/
def fill (S : Pat → Option NONote) (B : Pat → Option Desc) : ℕ → Pat → Tb × ℕ → Tb × ℕ
  | 0, _, s => s
  | n+1, U, s => match s.1.look U with
    | some _ => s
    | none =>
      let s := (asks S U).foldl (fun s V => fill S B n V s) s
      (s.1.add U (lev B (tabR S s.1) (nfT U)),s.2+1)

/-- The table is right, and it is closed under `asks`. -/
def TbOk (S : Pat → Option NONote) (B : Pat → Option Desc) (t : Tb) : Prop := ∀ V r, t.look V = some r → r = cl S B V ∧ ∀ W ∈ asks S V, (t.look W).isSome = true

/-- In a right table a level gives the answer of the test. -/
theorem TbOk.lev (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) {t : Tb}
    (o : TbOk S B t) (h : ∀ W ∈ asks S U, (t.look W).isSome = true) : lev B (tabR S t) (nfT U) = cl S B U := by
  rw [cl_nf hS hB]
  refine lev_congr rfl fun V m => ?_
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp (h V m)
  change (t.look V).getD none = _
  rw [e]; exact (o V r e).1

/-- What a filling does: `U` is there, nothing is lost, only tapes with at most `U.length` rows are new, and every level fills a place. -/
structure Fil (S : Pat → Option NONote) (B : Pat → Option Desc) (K : Finset Pat) (l : ℕ) (s s' : Tb × ℕ) : Prop where
  ok : TbOk S B s'.1
  keep : ∀ V r, s.1.look V = some r → s'.1.look V = some r
  new : ∀ V, l ≤ V.length → s'.1.look V = s.1.look V
  cnt : s'.2 + miss K s'.1 ≤ s.2 + miss K s.1

theorem Fil.trans {K : Finset Pat} {s s' s'' : Tb × ℕ} (a : Fil S B K L s s') (b : Fil S B K L s' s'') : Fil S B K L s s'' :=
  ⟨b.ok,fun V r h => b.keep V r (a.keep V r h),fun V h => (b.new V h).trans (a.new V h),b.cnt.trans a.cnt⟩

theorem fill_fold {K : Finset Pat} {f : Tb × ℕ → Pat → Tb × ℕ} : ∀ (l : List Pat) (s : Tb × ℕ), TbOk S B s.1 →
    (∀ V ∈ l, ∀ s, TbOk S B s.1 → Fil S B K L s (f s V) ∧ ((f s V).1.look V).isSome = true) →
    Fil S B K L s (l.foldl f s) ∧ ∀ V ∈ l, ((l.foldl f s).1.look V).isSome = true
  | [], s, o, _ => ⟨⟨o,fun _ _ h => h,fun _ _ => rfl,le_rfl⟩,fun _ m => absurd m List.not_mem_nil⟩
  | V::l, s, o, h => by
    obtain ⟨a,b⟩ := h V List.mem_cons_self s o
    obtain ⟨a',b'⟩ := fill_fold l (f s V) a.ok fun W m => h W (List.mem_cons_of_mem _ m)
    refine ⟨a.trans a',fun W m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp b
      rw [List.foldl_cons,a'.keep _ _ e]; rfl
    · exact b' W m

/-- **The filling is right, and reads every tape at most once.** -/
theorem fill_spec (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) (U0 : Pat) :
    ∀ (n : ℕ) (U : Pat) (s : Tb × ℕ), U.length < n → InU U0 U → TbOk S B s.1 →
      Fil S B (famOf U0) (U.length+1) s (fill S B n U s) ∧ ((fill S B n U s).1.look U).isSome = true
  | 0, _, _, l, _, _ => absurd l (Nat.not_lt_zero _)
  | n+1, U, s, l, i, o => by
    rw [fill]
    cases e : s.1.look U with
    | some r => exact ⟨⟨o,fun _ _ h => h,fun _ _ => rfl,le_rfl⟩,by rw [e]; rfl⟩
    | none =>
      dsimp only
      obtain ⟨F,al⟩ := fill_fold (L:=U.length) (K:=famOf U0) (f:=fun s V => fill S B n V s) (asks S U) s o fun V m s o => by
        have q := asks_in m
        obtain ⟨a,b⟩ := fill_spec hS hB U0 n V s (by have := q.2; omega) (q.into i) o
        exact ⟨⟨a.ok,a.keep,fun W h => a.new W (by have := q.2; omega),a.cnt⟩,b⟩
      generalize (asks S U).foldl (fun s V => fill S B n V s) s = s' at F al
      have e' : s'.1.look U = none := (F.new U le_rfl).trans e
      have mono : ∀ V r, s'.1.look V = some r → (s'.1.add U (lev B (tabR S s'.1) (nfT U))).look V = some r := fun V r h => by
        rw [Tab.look_add,if_neg (by rintro rfl; rw [e'] at h; cases h)]; exact h
      have mono' : ∀ V, (s'.1.look V).isSome = true → ((s'.1.add U (lev B (tabR S s'.1) (nfT U))).look V).isSome = true := fun V h => by
        obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp h; rw [mono V r h]; rfl
      refine ⟨⟨fun V r h => ?_,fun V r h => mono V r (F.keep V r h),fun V h => ?_,?_⟩,by rw [Tab.look_add,if_pos rfl]; rfl⟩
      · dsimp only at h ⊢
        rw [Tab.look_add] at h
        split at h
        next q =>
          subst q
          obtain rfl := Option.some.inj h
          exact ⟨F.ok.lev hS hB al,fun W m => mono' W (al W m)⟩
        next =>
          obtain ⟨a,b⟩ := F.ok V r h
          exact ⟨a,fun W m => mono' W (b W m)⟩
      · dsimp only
        rw [Tab.look_add,if_neg (by rintro rfl; omega)]; exact F.new V (by omega)
      · have a := miss_add (v:=lev B (tabR S s'.1) (nfT U)) (fam_iff.mpr i) e'
        have b := F.cnt
        dsimp only
        omega

/-- The table of a tape, and the number of levels. -/
def tabOf (S : Pat → Option NONote) (B : Pat → Option Desc) (U : Pat) : Tb × ℕ := fill S B (U.length+1) U (.nil,0)

/-- **Every tape that is needed is read once**: at most `2*(rows+1)^3` levels, so at most as many calls of the literal test. -/
theorem fill_calls (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (hB : ∀ U D, B U = some D ↔ ∃ n, leafG n U = some D) (U : Pat) :
    TbOk S B (tabOf S B U).1 ∧ (tabOf S B U).1.look U = some (cl S B U) ∧ (tabOf S B U).2 ≤ 2*(U.length+1)^3 := by
  obtain ⟨F,h⟩ := fill_spec hS hB U (U.length+1) U (.nil,0) (Nat.lt_succ_self _) (fam_iff.mp (self_fam U)) (fun V r h => by cases h)
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  refine ⟨F.ok,?_,?_⟩
  · change (fill S B (U.length+1) U (.nil,0)).1.look U = _
    rw [e,(F.ok U r e).1]
  · have a := F.cnt
    have b := (miss_le (famOf U) (Tab.nil : Tb)).trans (fam_card U)
    change (fill S B (U.length+1) U (.nil,0)).2 ≤ _
    dsimp only at a
    omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

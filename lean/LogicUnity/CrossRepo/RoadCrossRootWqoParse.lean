import LogicUnity.CrossRepo.RoadCrossRootWqoStep

/-!
# CROSS-ROOT: a program that reads a word off its rows

`rd` reads the rows once from left to right with their marks and keeps a list of pieces; `pw j S` returns the word of the rows `S`
at the slot `j`, after a check.
* `Co.pw_word`: on the rows of a good word it returns the canonical form of the word.
* `Co.pw_iff`: it returns `d` exactly if `d` is good, canonical and has the rows `S`.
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
variable {D D' : Desc} {k k' : SKey} {c c' : Cnf} {U X : Pat} {j n : ℕ}

/-- A piece with its start. -/
abbrev Pce := ℕ × Co

namespace Co

/-- A piece before a word that may be missing. -/
def con (p : Co) : Option Co → Co
  | none => p
  | some c => .cat p c

/-- The pieces from the start `a` on, as one word, and the pieces before. -/
def pop (a : ℕ) : Option Co → List Pce → Option (Co × List Pce)
  | _, [] => none
  | c, (s,p)::l =>
    if s = a then some (p.con c,l) else pop a (some (p.con c)) l

/-- Undo the relabelling of a placed row. -/
def unr (p d : ℕ) (r : Row × ℕ) : Row × ℕ := mapRow (fun x => if x < 3 then x else if x = 3 + min p d then 3 else x-d) r

/-- One row more in the placed block; `f` gets the number of rows that the block already has. -/
def ov1 : Co → (ℕ → Row × ℕ) → Co
  | .ov u X, f => .ov u (X ++ [f X.length])
  | w, f => .ov w [f 0]

/-- Close the word `w` that starts at `a` with the row `r` at `pos`. -/
def clo (isS : ℕ → Bool) (a pos : ℕ) (r : Row × ℕ) (w : Co) : Co :=
  let x := (tgt r).getD 0
  if a < x ∧ x < pos ∧ isS x = true then mkN w x 0 else w.ov1 fun n => unr (a-3) (a-4+(pos-a-n)) r

/-- One row with its mark. -/
def rd1 (isS : ℕ → Bool) (r : Row × ℕ) (t : Option ℕ) (pos : ℕ) (l : List Pce) : List Pce := match t with
  | none => if r = BOGainMultiplication.stub pos then (pos,.st [r])::l else match l with
    | (s,.st T)::l => (s,.st (T ++ [r]))::l
    | l => l
  | some a => match pop a none l with
    | some (w,l) => (a,clo isS a pos r w)::l
    | none => l

/-- The rows with their marks, from the slot `pos` on. -/
def rd (isS : ℕ → Bool) : Pat → List (Option ℕ) → ℕ → List Pce → List Pce
  | r::S, t::ts, pos, l => rd isS S ts (pos+1) (rd1 isS r t pos l)
  | _, _, _, l => l

/-- **The word of the rows `S` at the slot `j`.** -/
def pw (j : ℕ) (S : Pat) : Option Co :=
  match pop j none (rd (fun x => decide (S[x-j]? = some (BOGainMultiplication.stub x))) S (marks S j ⟨[],none⟩).1 j []) with
  | some (d,[]) => if d.chk j = true ∧ d.den j = S then some d else none
  | _ => none

theorem rd_append (isS : ℕ → Bool) : ∀ (A B : Pat) (s t : List (Option ℕ)) (pos : ℕ) (l : List Pce), s.length = A.length →
    rd isS (A ++ B) (s ++ t) pos l = rd isS B t (pos+A.length) (rd isS A s pos l)
  | [], _, [], _, _, _, _ => rfl
  | r::A, B, x::s, t, pos, l, h => by
    rw [List.cons_append,List.cons_append,rd,rd_append isS A B s t _ _ (by simpa using h),rd,List.length_cons,
      show pos+1+A.length = pos+(A.length+1) by omega]
  | [], _, _::_, _, _, _, h => by cases h
  | _::_, _, [], _, _, _, h => by cases h

/-! ## Steps -/

theorem marks_grow : ∀ (A : Pat) (pos : ℕ) (S : St), (marks A pos S).1 = List.replicate A.length none →
    S.st.length ≤ (marks A pos S).2.st.length
  | [], _, _, _ => le_rfl
  | r::A, pos, S, h => by
    rw [marks] at h ⊢
    dsimp only at h ⊢
    rw [List.length_cons,List.replicate_succ] at h
    obtain ⟨h1,h2⟩ := List.cons.inj h
    refine le_trans ?_ (marks_grow A _ _ h2)
    clear h2 h
    unfold scanR at h1 ⊢
    split_ifs at h1 ⊢
    · exact Nat.le_succ _
    · exact le_rfl

theorem rd_steps (isS : ℕ → Bool) : ∀ (A : Pat) (pos : ℕ) (S : St) (s : ℕ) (T : Pat) (l : List Pce),
    (marks A pos S).1 = List.replicate A.length none → (marks A pos S).2.st.length ≤ S.st.length →
      rd isS A (List.replicate A.length none) pos ((s,.st T)::l) = (s,.st (T ++ A))::l
  | [], _, _, _, _, _, _, _ => by simp [rd]
  | r::A, pos, S, s, T, l, h, g => by
    rw [marks] at h g
    dsimp only at h g
    rw [List.length_cons,List.replicate_succ] at h
    obtain ⟨h1,h2⟩ := List.cons.inj h
    have m := marks_grow A _ _ h2
    have ne : r ≠ BOGainMultiplication.stub pos := by
      rintro rfl
      have q : (scanR S pos (BOGainMultiplication.stub pos)).2.st.length = S.st.length+1 := by
        unfold scanR; rw [if_pos rfl]; rfl
      omega
    have st : (scanR S pos r).2.st = S.st := by
      unfold scanR at h1 ⊢
      rw [if_neg ne] at h1 ⊢
      split_ifs at h1 ⊢
      rfl
    rw [List.length_cons,List.replicate_succ,rd,rd1]
    simp only [if_neg ne]
    rw [rd_steps isS A (pos+1) (scanR S pos r).2 s _ l h2 (by rw [st]; exact g),List.append_assoc]
    rfl

theorem rd_st (isS : ℕ → Bool) {T : Pat} (hj : 4 < j) (h : (Co.st T).Good j) (l : List Pce) :
    rd isS T (List.replicate T.length none) j l = (j,.st T)::l := by
  have f := first_stubG _ hj h
  rw [den] at f
  cases T with
  | nil => cases f
  | cons r A =>
    obtain rfl : r = BOGainMultiplication.stub j := Option.some.inj f
    have m := h.1.2 ⟨[],none⟩
    rw [marks] at m
    dsimp only at m
    have s1 : scanR ⟨[],none⟩ j (BOGainMultiplication.stub j) = (none,⟨[j],some (j,true)⟩) := by unfold scanR; rw [if_pos rfl]
    rw [s1] at m
    dsimp only at m
    rw [List.length_cons,List.replicate_succ] at m
    obtain ⟨a,b⟩ := Prod.mk.inj m
    have a := (List.cons.inj a).2
    rw [List.length_cons,List.replicate_succ,rd,show rd1 isS (BOGainMultiplication.stub j) none j l = (j,.st [BOGainMultiplication.stub j])::l from if_pos rfl,
      rd_steps isS A (j+1) _ j _ l a (by rw [b])]
    rfl

/-! ## Pieces -/

/-- The first word of a `cat` is one piece. -/
def RN : Co → Prop
  | .cat a b => a.Piece ∧ b.RN
  | _ => True

theorem catN_piece {a : Co} (h : a.Piece) (b : Co) : catN a b = .cat a b := by
  cases a with
  | cat _ _ => exact h.elim
  | _ => rfl

theorem catN_RN : ∀ a b : Co, a.RN → b.RN → (catN a b).RN
  | .cat _ b, c, h, h' => ⟨h.1,catN_RN b c h.2 h'⟩
  | .st _, _, _, h => ⟨trivial,h⟩
  | .ov _ _, _, _, h => ⟨trivial,h⟩
  | .mk _ _ _, _, _, h => ⟨trivial,h⟩

theorem ovN_piece (a : Co) (X : Pat) : (ovN a X).Piece := by cases a <;> trivial
theorem mkN_piece (a : Co) (x v : ℕ) : (mkN a x v).Piece := by
  cases a with
  | mk _ _ _ => rw [mkN]; split_ifs <;> trivial
  | _ => trivial
theorem Piece.RN {a : Co} (h : a.Piece) : a.RN := by
  cases a with
  | cat _ _ => exact h.elim
  | _ => trivial

theorem canon_RN : ∀ a : Co, a.canon.RN
  | .st _ => trivial
  | .cat a b => catN_RN _ _ a.canon_RN b.canon_RN
  | .ov _ _ => (ovN_piece _ _).RN
  | .mk _ _ _ => (mkN_piece _ _ _).RN

/-- The pieces of a word, last first. -/
def pcs : Co → ℕ → List Pce
  | .cat a b, j => b.pcs (j+(a.den j).length) ++ [(j,a)]
  | p, j => [(j,p)]

theorem pcs_piece {a : Co} (h : a.Piece) (j : ℕ) : a.pcs j = [(j,a)] := by
  cases a with
  | cat _ _ => exact h.elim
  | _ => rfl

theorem pcs_catN : ∀ (a b : Co) (j : ℕ), (catN a b).pcs j = b.pcs (j+(a.den j).length) ++ a.pcs j
  | .cat a b, c, j => by
    rw [catN,pcs,pcs_catN b c,pcs,den,List.length_append,List.append_assoc,Nat.add_assoc]
  | .st _, _, _ => rfl
  | .ov _ _, _, _ => rfl
  | .mk _ _ _, _, _ => rfl

def app (a : Co) : Option Co → Co
  | none => a
  | some c => catN a c

theorem pop_skip {a : ℕ} : ∀ (b : Co) {j : ℕ} (c : Option Co) (l : List Pce), a < j → b.RN →
    pop a c (b.pcs j ++ l) = pop a (some (b.app c)) l
  | .cat p b, j, c, l, h, r => by
    rw [pcs,List.append_assoc,pop_skip b c _ (by omega) r.2,List.singleton_append,pop]
    rw [if_neg (by omega)]
    cases c with
    | none => rfl
    | some c => rfl
  | .st T, j, c, l, h, _ => by
    rw [pcs_piece (a:=.st T) trivial,List.singleton_append,pop,if_neg (by omega)]; cases c <;> rfl
  | .ov u X, j, c, l, h, _ => by
    rw [pcs_piece (a:=.ov u X) trivial,List.singleton_append,pop,if_neg (by omega)]; cases c <;> rfl
  | .mk u x v, j, c, l, h, _ => by
    rw [pcs_piece (a:=.mk u x v) trivial,List.singleton_append,pop,if_neg (by omega)]; cases c <;> rfl

theorem pop_word {w : Co} (r : w.RN) (f : w.Full) (l : List Pce) : pop j none (w.pcs j ++ l) = some (w,l) := by
  cases w with
  | cat a b =>
    have := Full.pos f.1 j
    rw [pcs,List.append_assoc,pop_skip b none _ (by omega) r.2,List.singleton_append,pop]
    simp [app,con]
  | _ => simp [pcs,pop,con]

/-! ## Closings -/

theorem unr_jump (p d : ℕ) (r : Row × ℕ) : unr p d (mapRow (jump p d) r) = r := by
  have := unl_relabel p d [r]
  exact (List.cons.inj this).1

theorem relabel_lift {j : ℕ} (hj : 4 ≤ j) (n m : ℕ) (Y : Pat) (hn : 0 < n) :
    relabel (j-3) (j-4+(n+m)) Y = relabel (j-3) (j-4+n) (liftAt 4 m Y) := by
  unfold relabel liftAt
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply,jump,sh]
  split_ifs <;> omega

/-- A placed row is not a row to a cut, if no row of its block starts a step. -/
theorem clo_ov {isS : ℕ → Bool} {j nu pos : ℕ} (hj : 4 < j) (hn : 0 < nu) (y : Row × ℕ)
    (hS : ∀ x, j+nu ≤ x → x < pos → isS x = false) (w : Co) :
    clo isS j pos (mapRow (jump (j-3) (j-4+nu)) y) w = w.ov1 fun n => unr (j-3) (j-4+(pos-j-n)) (mapRow (jump (j-3) (j-4+nu)) y) := by
  unfold clo
  dsimp only
  rw [if_neg]
  rintro ⟨a,b,s⟩
  cases q : tgt (mapRow (jump (j-3) (j-4+nu)) y) with
  | none => rw [q] at a; simp at a
  | some x =>
    rw [q,Option.getD_some] at a b s
    rcases relabel_tgt (a:=j) (d:=j-4+nu) (X:=[y]) (by omega) hj List.mem_cons_self x q with e|e
    · omega
    · rw [hS x (by omega) b] at s; cases s

theorem rd_block {isS : ℕ → Bool} {j nu : ℕ} (hj : 4 < j) (hn : 0 < nu) (u : Co) (l : List Pce) : ∀ (Y X : Pat) (pos : ℕ),
    pos = j+nu+X.length → (∀ x, j+nu ≤ x → x < pos+Y.length → isS x = false) →
      rd isS (relabel (j-3) (j-4+nu) Y) (List.replicate Y.length (some j)) pos ((j,.ov u X)::l) = (j,.ov u (X ++ Y))::l
  | [], X, _, _, _ => by simp [relabel,rd]
  | y::Y, X, pos, e, hS => by
    change rd isS (mapRow _ y :: relabel (j-3) (j-4+nu) Y) _ pos _ = _
    rw [List.length_cons] at hS
    rw [List.length_cons,List.replicate_succ,rd,rd1]
    simp only [pop,if_true,con]
    rw [clo_ov hj hn y (fun x a b => hS x a (by omega)),ov1]
    rw [show pos-j-X.length = nu by omega,unr_jump,rd_block hj hn u l Y (X ++ [y]) (pos+1)
      (by rw [List.length_append,List.length_singleton]; omega) (fun x a b => hS x a (by omega)),List.append_assoc]
    rfl

theorem rd_ov {isS : ℕ → Bool} {j : ℕ} (hj : 4 < j) {w : Co} (r : w.RN) (f : w.Full) (l : List Pce) {X : Pat} (ne : X ≠ [])
    (hS : ∀ x, j ≤ x → x < j+((Co.ov w X).den j).length → (isS x = true ↔ ((Co.ov w X).den j)[x-j]? = some (BOGainMultiplication.stub x))) :
    rd isS (relabel (j-3) (j-4+(w.den j).length) X) (List.replicate X.length (some j)) (j+(w.den j).length) (w.pcs j ++ l) =
      (ovN w X).pcs j ++ l := by
  -- rows of a placed block do not start a step
  have key : ∀ (u : Co) (Z : Pat), 0 < (u.den j).length → (Co.ov u Z).den j = (Co.ov w X).den j →
      ∀ x, j+(u.den j).length ≤ x → x < j+((Co.ov u Z).den j).length → isS x = false := by
    intro u Z p e x a b
    rw [Bool.eq_false_iff]
    intro s
    have := (hS x (by omega) (by rw [← e]; exact b)).mp s
    rw [← e,den,List.getElem?_append_right (by omega)] at this
    have t3 := tgt_stub x
    rcases relabel_tgt (by omega) hj (List.mem_of_getElem? this) 3 t3 with q|q <;> omega
  have p := f.pos j
  by_cases q : ∃ u Z, w = .ov u Z
  · obtain ⟨u,Z,rfl⟩ := q
    have pu := Full.pos (c:=u) f j
    have d : (Co.ov u (product Z X)).den j = (Co.ov (.ov u Z) X).den j :=
      ((Rw.ovov u Z X).rows.2 f j hj.le).symm
    have k := key u (product Z X) pu d
    have l1 : ((Co.ov u Z).den j).length = (u.den j).length+Z.length := by rw [den,List.length_append,relabel_length]
    have l2 : ((Co.ov u (product Z X)).den j).length = (u.den j).length+(Z.length+X.length) := by
      rw [den,List.length_append,relabel_length]; unfold Product.product; rw [List.length_append,Above.lift_len]
    rw [l1,relabel_lift hj.le _ _ _ pu,pcs_piece (a:=.ov u Z) trivial,pcs_piece (ovN_piece _ _),List.singleton_append,List.singleton_append]
    have := rd_block hj pu u l (liftAt 4 Z.length X) Z (j+((u.den j).length+Z.length)) (by omega) (isS:=isS)
      (fun x a b => k x a (by rw [l2]; rw [Above.lift_len] at b; omega))
    rw [Above.lift_len] at this
    rw [this]; rfl
  · have no : ovN w X = .ov w X := by
      cases w with
      | ov u Z => exact absurd ⟨u,Z,rfl⟩ q
      | _ => rfl
    have k := key w X p rfl
    rw [den,List.length_append,relabel_length] at k
    cases X with
    | nil => exact absurd rfl ne
    | cons y Y =>
      rw [no,pcs_piece (a:=.ov w (y::Y)) trivial]
      change rd isS (mapRow _ y :: relabel (j-3) (j-4+(w.den j).length) Y) _ _ _ = _
      rw [List.length_cons,List.replicate_succ,rd,rd1,pop_word r f l]
      dsimp only
      rw [clo_ov hj p y (fun x a b => k x a (by omega))]
      have : (w.ov1 fun n => unr (j-3) (j-4+(j+(w.den j).length-j-n)) (mapRow (jump (j-3) (j-4+(w.den j).length)) y)) =
          Co.ov w [y] := by
        cases w with
        | ov u Z => exact absurd ⟨u,Z,rfl⟩ q
        | _ => exact congrArg (fun r => Co.ov _ [r]) (by dsimp only; rw [Nat.sub_zero,Nat.add_sub_cancel_left,unr_jump])
      rw [this,rd_block hj p w l Y [y] _ (by simp) (fun x a b => k x a (by simp only [List.length_cons]; omega))]
      rfl

theorem rd_mk {isS : ℕ → Bool} {j x : ℕ} (hj : 4 < j) (jx : j < x) (s : isS x = true) (l : List Pce) : ∀ (v : ℕ) (w : Co) (pos : ℕ),
    w.RN → w.Full → x < pos →
    rd isS (rowsTo x pos (v+1)) (List.replicate (v+1) (some j)) pos (w.pcs j ++ l) = (mkN w x v).pcs j ++ l := by
  have full : ∀ {w : Co} {v : ℕ}, w.Full → (mkN w x v).Full := by
    intro w v f
    cases w with
    | mk _ _ _ => rw [mkN]; split_ifs <;> exact f
    | _ => exact f
  have one : ∀ (w : Co) (pos : ℕ), w.RN → w.Full → x < pos →
      rd1 isS (nodeRow x pos) (some j) pos (w.pcs j ++ l) = (mkN w x 0).pcs j ++ l := by
    intro w pos r f h
    rw [rd1,pop_word r f l]
    dsimp only
    unfold clo
    dsimp only
    rw [tgt_node (by omega),Option.getD_some,if_pos ⟨jx,h,s⟩,pcs_piece (mkN_piece _ _ _)]
    rfl
  intro v
  induction v with
  | zero =>
    intro w pos r f h
    rw [rowsTo,rowsTo,List.replicate_succ,List.replicate_zero,rd,rd,one w pos r f h]
    simp
  | succ v ih =>
    intro w pos r f h
    rw [rowsTo,List.replicate_succ,rd,one w pos r f h,ih _ _ (mkN_piece _ _ _).RN (full f) (by omega),mkN_mkN,
      show 0+v+1 = v+1 by omega]

/-! ## Words -/

theorem canon_full {a : Co} (h : a.Full) : a.canon.Full := a.canon_rw.rows.1.mp h

/-- **The rows of a good word give the pieces of its canonical form.** -/
theorem rd_word {isS : ℕ → Bool} : ∀ (e : Co) {j : ℕ}, 4 < j → e.Good j → (∀ x, j ≤ x → x < j+(e.den j).length →
    (isS x = true ↔ (e.den j)[x-j]? = some (BOGainMultiplication.stub x))) → ∀ l : List Pce,
      rd isS (e.den j) (e.tags j) j l = e.canon.pcs j ++ l
  | .st T, j, hj, h, _, l => rd_st isS hj h l
  | .cat a b, j, hj, h, hS, l => by
    have h := good_cat.mp h
    rw [den] at hS ⊢
    rw [tags,rd_append _ _ _ _ _ _ _ (tags_len a j),a.rd_word hj h.1 ?_ l,b.rd_word (by omega) h.2 ?_,canon,pcs_catN,
      (ok_canon hj h.1.1).2,List.append_assoc]
    · intro x p q
      rw [hS x (by omega) (by rw [List.length_append]; omega),List.getElem?_append_right (by omega),Nat.sub_sub]
    · intro x p q
      rw [hS x p (by rw [List.length_append]; omega),List.getElem?_append_left (by omega)]
  | .ov a X, j, hj, h, hS, l => by
    have ga : a.Good j := ⟨h.1.1,h.2⟩
    have e : (Co.ov a.canon X).den j = (Co.ov a X).den j := by rw [den,(ok_canon hj h.1.1).2,den]
    rw [den,tags,rd_append _ _ _ _ _ _ _ (tags_len a j),a.rd_word hj ga ?_ l,canon,← (ok_canon hj h.1.1).2]
    · exact rd_ov hj a.canon_RN (canon_full h.1.1.full) l h.1.2.2 (by rw [e]; exact hS)
    · intro x p q
      rw [den] at hS
      rw [hS x p (by rw [List.length_append]; omega),List.getElem?_append_left (by omega)]
  | .mk a x v, j, hj, h, hS, l => by
    have ga : a.Good j := ⟨h.1.1,h.2⟩
    have g := h.1.2.2.2.2
    have lx := (List.getElem?_eq_some_iff.mp g).1
    have jx := h.1.2.1
    rw [den] at hS ⊢
    have s : isS x = true := (hS x jx.le (by rw [List.length_append]; omega)).mpr (by rw [List.getElem?_append_left lx]; exact g)
    rw [tags,rd_append _ _ _ _ _ _ _ (tags_len a j),a.rd_word hj ga ?_ l,canon]
    · exact rd_mk hj jx s l v _ _ a.canon_RN (canon_full h.1.1.full) (by omega)
    · intro x p q
      rw [hS x p (by rw [List.length_append]; omega),List.getElem?_append_left (by omega)]

/-- **The program returns the canonical form of a good word from its rows.** -/
theorem pw_word {e : Co} (hj : 4 < j) (h : e.Good j) : pw j (e.den j) = some e.canon := by
  unfold pw
  obtain ⟨g,d⟩ := good_canon hj h
  have m := congrArg Prod.fst (e.marks_eq hj h.1 ⟨[],none⟩)
  dsimp only at m
  rw [m,e.rd_word hj h (fun x _ _ => decide_eq_true_iff) [],pop_word e.canon_RN (canon_full h.1.full)]
  dsimp only
  rw [if_pos ⟨(chk_iff _ hj).mpr g,d⟩]

/-- **The program answers exactly on the rows of good words**, with the canonical word. -/
theorem pw_iff {S : Pat} {d : Co} (hj : 4 < j) : pw j S = some d ↔ d.Good j ∧ d.den j = S ∧ d.canon = d := by
  constructor
  · intro h
    have g : d.Good j ∧ d.den j = S := by
      unfold pw at h
      split at h
      · split_ifs at h with q
        obtain rfl := Option.some.inj h
        exact ⟨(chk_iff _ hj).mp q.1,q.2⟩
      · cases h
    refine ⟨g.1,g.2,?_⟩
    have := pw_word hj g.1
    rw [g.2,h] at this
    exact (Option.some.inj this).symm
  · rintro ⟨g,rfl,e⟩
    rw [pw_word hj g,e]

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

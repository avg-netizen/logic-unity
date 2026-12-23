import LogicUnity.CrossRepo.RoadCrossRootWqoCanon

/-!
# CROSS-ROOT: reading a step and checking a word

`Sc`: the code of a step, `none` for the ε-step, or the stage and the rows of position and coefficient.
* `stepOf_iff`: `stepOf j T` finds the code of the rows `T` of a step at `j > 4`, and answers only on such rows.
* `Good c j`: a good word whose steps have codes. `chk_iff`: this is decided by `chk`.
* `Co.no_stubG`, `Co.first_stubG`: as in `WqoForm`, for steps without keys.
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

instance (j : ℕ) (r : Row × ℕ) : Decidable (LowR j r) := inferInstanceAs (Decidable (∀ x ∈ r.1, x < 3 ∨ j < x))
instance (X : Pat) : Decidable (Headed X) := inferInstanceAs (Decidable (_ ∨ _))

/-- The code of a step. -/
abbrev Sc := Option (ℕ × Pat × Pat)

def Sc.step : Sc → ℕ → Pat
  | none => epsStep
  | some (i,P,Q) => stp i P Q

/-- The coefficient starts with a row to its root. -/
def Sc.Ok : Sc → Prop
  | none => True
  | some (_,_,Q) => Headed Q ∧ Q ≠ []

instance : ∀ s : Sc, Decidable s.Ok
  | none => inferInstanceAs (Decidable True)
  | some (_,_,Q) => inferInstanceAs (Decidable (Headed Q ∧ Q ≠ []))

/-- The code as a step of the class, with literal parts. -/
def Sc.sp : Sc → Sp
  | none => .eps
  | some (i,P,Q) => .ins i (.leaf P 0) (.leaf Q 0)

theorem Sc.sp_step (s : Sc) : s.sp.step = s.step := by
  rcases s with _|⟨i,P,Q⟩
  · rw [Sc.sp,Sp.step]; rfl
  · rw [Sc.sp,Sp.step,Tr.rows,Tr.rows]; rfl

/-- The code of a step of the class. -/
def Sp.code : Sp → Sc
  | .eps => none
  | .ins i p q => some (i,p.rows,q.rows)

theorem Sp.code_step (s : Sp) : s.code.step = s.step := by
  cases s with
  | eps => rw [Sp.step]; rfl
  | ins i p q => rw [Sp.step]; rfl

theorem Sp.code_ok {s : Sp} (h : s.key = some k) : s.code.Ok := by
  cases s with
  | eps => trivial
  | ins i p q =>
    rw [Sp.key] at h
    obtain ⟨u,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    exact expr_headed hv

/-- The parts of the rows `T` at `j`, if the stage is `i`. -/
def partsOf (j i : ℕ) (T : Pat) : Pat × Pat :=
  let m := j+(lifted epsStep i j).length
  let R := T.drop ((lifted epsStep i j).length+4)
  let A := R.takeWhile fun r => decide (LowR m r)
  (unl (m+2-3) (m+2-4+2) A,unl (m-3) (m-4+(4+A.length)) (R.drop A.length))

/-- **The code of a step**, read off its rows. -/
def stepOf (j : ℕ) (T : Pat) : Option Sc :=
  if T = epsStep j then some none else
  let i := cnt T/3-1
  let x := partsOf j i T
  if (Headed x.2 ∧ x.2 ≠ []) ∧ T = stp i x.1 x.2 j then some (some (i,x.1,x.2)) else none

theorem atBlock_split (V : Pat) (j m : ℕ) : atBlock V j m = (pairAt j m ++ arityPair j m (m+2)) ++ relabel (m+2-3) (m+2-4+2) V := by
  rw [List.append_assoc]; rfl

theorem atBlock_len (V : Pat) (j m : ℕ) : (atBlock V j m).length = 4+V.length := by
  rw [atBlock_split,List.length_append,Co.relabel_length]; rfl

theorem stp_rows (i : ℕ) (P Q : Pat) (j : ℕ) : stp i P Q j = lifted epsStep i j ++
    ((pairAt j (j+(lifted epsStep i j).length) ++ arityPair j (j+(lifted epsStep i j).length) (j+(lifted epsStep i j).length+2)) ++
      (relabel (j+(lifted epsStep i j).length+2-3) (j+(lifted epsStep i j).length+2-4+2) P ++
        relabel (j+(lifted epsStep i j).length-3) (j+(lifted epsStep i j).length-4+(4+P.length)) Q)) := by
  have e := ins_rows i (.leaf P 0) (.leaf Q 0) j
  rw [Sp.step,Tr.rows,Tr.rows,atBlock_len,atBlock_split,List.append_assoc _ (relabel _ _ P)] at e
  exact e

theorem stp_len (i : ℕ) (P Q : Pat) (j : ℕ) : (stp i P Q j).length = (lifted epsStep i j).length+(4+(P.length+Q.length)) := by
  rw [stp_rows]; simp only [List.length_append,Co.relabel_length]; rfl

theorem takeWhile_split {f : Row × ℕ → Bool} : ∀ {A B : Pat}, (∀ r ∈ A, f r = true) → (∀ r, B.head? = some r → f r = false) →
    (A ++ B).takeWhile f = A
  | [], [], _, _ => rfl
  | [], b::B, _, h => by rw [List.nil_append,List.takeWhile_cons,h b rfl]; rfl
  | a::A, B, g, h => by
    rw [List.cons_append,List.takeWhile_cons,g a List.mem_cons_self,if_pos rfl,
      takeWhile_split (fun r m => g r (List.mem_cons_of_mem _ m)) h]

theorem partsOf_stp {i : ℕ} {P Q : Pat} (hj : 4 < j) (h : Headed Q) (ne : Q ≠ []) : partsOf j i (stp i P Q j) = (P,Q) := by
  have l := List.length_pos_iff.mpr ((stepM_lifted i).ne hj)
  unfold partsOf
  rw [stp_rows]
  generalize hm : j+(lifted epsStep i j).length = m
  have d : ∀ Y : Pat, (lifted epsStep i j ++ ((pairAt j m ++ arityPair j m (m+2)) ++ Y)).drop ((lifted epsStep i j).length+4) = Y := by
    intro Y
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append]; rfl)
  dsimp only
  rw [d,takeWhile_split]
  · rw [Co.relabel_length,unl_relabel,List.drop_left' (Co.relabel_length _ _ P),unl_relabel]
  · intro r mr
    exact decide_eq_true (relabel_low (by omega) (by omega) P r mr)
  · intro r q
    refine decide_eq_false fun z => ?_
    cases Q with
    | nil => exact absurd rfl ne
    | cons x Q =>
      have t : tgt x = some 3 := h.resolve_left ne
      obtain rfl := Option.some.inj q
      have g : tgt (mapRow (jump (m-3) (m-4+(4+P.length))) x) = some m := by
        rw [tgt_map,t]; refine congrArg some ?_; simp only [jump,if_true]; omega
      have := z m (List.mem_of_find?_eq_some g)
      omega

theorem cnt_stp (hj : 4 < j) (i : ℕ) (P Q : Pat) : cnt (stp i P Q j) = 3*i+3 := by
  have := cnt_ins hj i (.leaf P 0) (.leaf Q 0)
  rwa [Sp.step,Tr.rows,Tr.rows] at this

/-- **`stepOf` finds exactly the codes.** -/
theorem stepOf_iff {T : Pat} {s : Sc} (hj : 4 < j) : stepOf j T = some s ↔ s.Ok ∧ T = s.step j := by
  constructor
  · intro h
    unfold stepOf at h
    by_cases a : T = epsStep j
    · rw [if_pos a] at h
      obtain rfl := Option.some.inj h; exact ⟨trivial,a⟩
    · rw [if_neg a] at h
      dsimp only at h
      split_ifs at h with b
      obtain rfl := Option.some.inj h; exact b
  · rintro ⟨o,rfl⟩
    rcases s with _|⟨i,P,Q⟩
    · exact if_pos rfl
    · have ne : stp i P Q j ≠ epsStep j := by
        intro e
        have := congrArg List.length e
        rw [stp_len] at this
        simp only [epsStep,List.length_cons,List.length_nil] at this
        omega
      unfold stepOf Sc.step
      rw [if_neg ne]
      dsimp only
      rw [cnt_stp hj,show (3*i+3)/3-1 = i by omega,partsOf_stp hj o.1 o.2,if_pos ⟨o,rfl⟩]

namespace Co

/-- Every step has a code. -/
def Code (e : Co) (j : ℕ) : Prop := ∀ t ∈ e.steps j, ∃ s : Sc, s.Ok ∧ t.2 = s.step t.1

/-- A good word whose steps have codes. -/
def Good (e : Co) (j : ℕ) : Prop := e.Ok j ∧ e.Code j

theorem Real.code {e : Co} (h : e.Real j) : e.Code j := by
  intro t m
  obtain ⟨s,a,b⟩ := h t m
  obtain ⟨k,a⟩ := Option.isSome_iff_exists.mp a
  exact ⟨s.code,Sp.code_ok a,by rw [Sp.code_step]; exact b⟩

theorem code_cat {a b : Co} : (Co.cat a b).Code j ↔ a.Code j ∧ b.Code (j+(a.den j).length) :=
  ⟨fun h => ⟨fun t m => h t (List.mem_append_left _ m),fun t m => h t (List.mem_append_right _ m)⟩,
    fun h t m => (List.mem_append.mp m).elim (h.1 t) (h.2 t)⟩

theorem good_cat {a b : Co} : (Co.cat a b).Good j ↔ a.Good j ∧ b.Good (j+(a.den j).length) :=
  ⟨fun h => ⟨⟨h.1.1,(code_cat.mp h.2).1⟩,h.1.2,(code_cat.mp h.2).2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,code_cat.mpr ⟨h.1.2,h.2.2⟩⟩⟩

theorem Rw.code {a b : Co} (h : Rw a b) (hj : 4 ≤ j) (o : a.Ok j) (r : a.Code j) : b.Code j := by
  intro t m
  rw [← h.steps o.full j hj] at m
  exact r t m

/-- The check of a word. -/
def chk : Co → ℕ → Bool
  | .st T, j => (stepOf j T).isSome
  | .cat a b, j => a.chk j && b.chk (j+(a.den j).length)
  | .ov a X, j => a.chk j && decide (Headed X ∧ X ≠ [])
  | .mk a x _, j => a.chk j && (decide (j < x) && ((a.sts j).all fun y => decide (x < y)) &&
      (match a.md j with
        | none => true
        | some t => decide (x ≤ t.1)) && decide ((a.den j)[x-j]? = some (BOGainMultiplication.stub x)))

theorem st_good {s : Sc} (hj : 4 < j) (o : s.Ok) : (Co.st (s.step j)).Good j := by
  refine ⟨?_,fun t m => ⟨s,o,by rw [List.mem_singleton.mp m]⟩⟩
  have := s.sp.stepM.ok hj
  rwa [Sc.sp_step] at this

theorem chk_iff : ∀ (e : Co) {j : ℕ}, 4 < j → (e.chk j = true ↔ e.Good j)
  | .st T, j, hj => by
    rw [chk,Option.isSome_iff_exists]
    constructor
    · rintro ⟨s,h⟩
      obtain ⟨o,rfl⟩ := (stepOf_iff hj).mp h
      exact st_good hj o
    · intro h
      obtain ⟨s,o,e⟩ := h.2 (j,T) List.mem_cons_self
      exact ⟨s,(stepOf_iff hj).mpr ⟨o,e⟩⟩
  | .cat a b, j, hj => by
    rw [chk,Bool.and_eq_true,a.chk_iff hj,b.chk_iff (by omega),good_cat]
  | .ov a X, j, hj => by
    rw [chk,Bool.and_eq_true,a.chk_iff hj,decide_eq_true_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  | .mk a x v, j, hj => by
    rw [chk,Bool.and_eq_true,a.chk_iff hj]
    simp only [Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true]
    have m : (match a.md j with
        | none => true
        | some t => decide (x ≤ t.1)) = true ↔ ∀ u b, a.md j = some (u,b) → x ≤ u := by
      cases q : a.md j with
      | none => simp
      | some t =>
        rw [decide_eq_true_iff]
        exact ⟨fun h u b e => by obtain rfl := Option.some.inj e; exact h,fun h => h t.1 t.2 rfl⟩
    rw [m]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1.1.1,h.2.1.1.2,h.2.1.2,h.2.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,⟨⟨h.1.2.1,h.1.2.2.1⟩,h.1.2.2.2.1⟩,h.1.2.2.2.2⟩⟩

/-- A good word starts with the first row of a step. -/
theorem first_stubG : ∀ (e : Co) {j : ℕ}, 4 < j → e.Good j → (e.den j)[0]? = some (BOGainMultiplication.stub j)
  | .st T, j, hj, r => by
    obtain ⟨s,_,e⟩ := r.2 (j,T) List.mem_cons_self
    rw [den,show T = s.step j from e,← Sc.sp_step]; exact s.sp.head hj
  | .cat a b, j, hj, h => by
    have h := good_cat.mp h
    rw [den,List.getElem?_append_left h.1.1.pos]
    exact a.first_stubG hj h.1
  | .ov a X, j, hj, h => by rw [den,List.getElem?_append_left h.1.1.pos]; exact a.first_stubG hj ⟨h.1.1,h.2⟩
  | .mk a x v, j, hj, h => by rw [den,List.getElem?_append_left h.1.1.pos]; exact a.first_stubG hj ⟨h.1.1,h.2⟩

/-- The three rows of a `stub` are not the end of a good word. -/
theorem no_stubG {e : Co} {A : Pat} (hj : 4 < j) (h : e.Good j)
    (q : e.den j = A ++ [BOGainMultiplication.stub (j+A.length),nodeRow (j+A.length) (j+A.length+1),
      nodeRow (j+A.length+1) (j+A.length+2)]) : False := by
  have last : ∀ w : Co, w.sts (j+A.length) = [] → w.Good (j+A.length) → w.den (j+A.length) =
      [BOGainMultiplication.stub (j+A.length),nodeRow (j+A.length) (j+A.length+1),
        nodeRow (j+A.length+1) (j+A.length+2)] → False := by
    intro w s' wo wd
    have a := w.marks_eq (by omega) wo.1 ⟨[],none⟩
    rw [wd,stub_marks (by omega)] at a
    have t := (Prod.mk.inj a).1
    have bad : (w.tags (j+A.length)).getLast? = some (some (j+A.length)) → False := by
      rw [← t]; intro q; simp at q
    cases w with
    | cat a b => rw [sts] at s'; simp at s'
    | st T =>
      obtain ⟨s,_,e⟩ := wo.2 (j+A.length,T) List.mem_cons_self
      refine stub_step (p:=j+A.length) (by omega) s.sp ?_
      rw [Sc.sp_step]
      exact e.symm.trans wd
    | ov w X => exact bad (ov_last wo.1.2.2)
    | mk w x v => exact bad mk_last
  have a := e.marks_eq hj h.1 ⟨[],none⟩
  rw [q,marks_append,stub_marks (by omega)] at a
  have s := (St.mk.inj (Prod.mk.inj a).2).1
  by_cases ne : A = []
  · subst ne
    refine last e ?_ h q
    have := congrArg List.length s
    simp only [marks,List.length_cons,List.length_append,List.length_nil] at this
    exact List.length_eq_zero_iff.mp (show (e.sts j).length = 0 by omega)
  have m : j+A.length ∈ e.sts j := by
    have : j+A.length ∈ e.sts j ++ [j] := by rw [← s]; exact List.mem_cons_self
    rcases List.mem_append.mp this with m|m
    · exact m
    · have := List.mem_singleton.mp m
      have := List.length_pos_iff.mpr ne
      omega
  obtain ⟨u,w,g,l⟩ := cut_at e h.1 _ m
  have d := g.den.trans q
  rw [Co.den] at d
  obtain ⟨d1,d2⟩ := List.append_inj d (by omega)
  have o : w.Good (j+(u.den j).length) := (good_cat.mp ⟨g.ok,g.rw.code hj.le h.1 h.2⟩).2
  rw [l] at o d2
  have b := w.marks_eq (by omega) o.1 ⟨[],none⟩
  rw [d2,stub_marks (by omega)] at b
  refine last w ?_ o d2
  have := congrArg List.length (St.mk.inj (Prod.mk.inj b).2).1
  simp only [List.length_cons,List.length_append,List.length_nil] at this
  exact List.length_eq_zero_iff.mp (by omega)

/-- A good word that ends with the rows of another good word is a good word before that word. -/
theorem suffix_good {c d : Co} {A : Pat} (hj : 4 < j) (h : c.Good j) (ne : A ≠ []) (hd : d.Good (j+A.length))
    (e : c.den j = A ++ d.den (j+A.length)) : ∃ u : Co, u.Good j ∧ u.den j = A ∧ Rw c (.cat u d) := by
  obtain ⟨u,o,q,r⟩ := suffix_word hj h.1 ne hd.1 e
  exact ⟨u,⟨o,(code_cat.mp (r.code hj.le h.1 h.2)).1⟩,q,r⟩

theorem catN_good : ∀ (a b : Co) {j : ℕ}, (Co.cat a b).Ok j → (catN a b).Ok j ∧ (catN a b).den j = (Co.cat a b).den j
  | .cat a b, c, j, h => by
    have l : j+(a.den j ++ b.den (j+(a.den j).length)).length = j+(a.den j).length+(b.den (j+(a.den j).length)).length := by
      rw [List.length_append,Nat.add_assoc]
    have h2 : c.Ok (j+(a.den j).length+(b.den (j+(a.den j).length)).length) := by
      have := h.2; rw [den,l] at this; exact this
    obtain ⟨x,y⟩ := catN_good b c (j:=j+(a.den j).length) ⟨h.1.2,h2⟩
    refine ⟨⟨h.1.1,x⟩,?_⟩
    rw [catN,den,y,den,den,den,l,List.append_assoc]
  | .st _, _, _, h => ⟨h,rfl⟩
  | .ov _ _, _, _, h => ⟨h,rfl⟩
  | .mk _ _ _, _, _, h => ⟨h,rfl⟩

theorem ok_congr {a b : Co} {x v : ℕ} (hj : 4 < j) (ha : a.Ok j) (hb : b.Ok j) (e : b.den j = a.den j) (h : (Co.mk a x v).Ok j) :
    (Co.mk b x v).Ok j := by
  have m := a.marks_eq hj ha ⟨[],none⟩
  rw [← e,b.marks_eq hj hb ⟨[],none⟩] at m
  obtain ⟨s,q⟩ := St.mk.inj (Prod.mk.inj m).2
  have s := List.append_cancel_right s
  exact ⟨hb,h.2.1,by rw [s]; exact h.2.2.1,by rw [q]; exact h.2.2.2.1,by rw [e]; exact h.2.2.2.2⟩

theorem ok_canon : ∀ {c : Co} {j : ℕ}, 4 < j → c.Ok j → c.canon.Ok j ∧ c.canon.den j = c.den j
  | .st _, _, _, h => ⟨h,rfl⟩
  | .cat a b, j, hj, h => by
    obtain ⟨x,y⟩ := ok_canon hj h.1
    obtain ⟨z,w⟩ := ok_canon (c:=b) (j:=j+(a.den j).length) (by omega) h.2
    have o : (Co.cat a.canon b.canon).Ok j := ⟨x,by rw [y]; exact z⟩
    obtain ⟨p,q⟩ := catN_good _ _ o
    exact ⟨p,by rw [canon,q,den,y,w,den]⟩
  | .ov a X, j, hj, h => by
    obtain ⟨x,y⟩ := ok_canon hj h.1
    have o : (Co.ov a.canon X).Ok j := ⟨x,h.2⟩
    have d : (Co.ov a.canon X).den j = (Co.ov a X).den j := by rw [den,y,den]
    rw [canon]
    cases q : a.canon with
    | ov w Y =>
      rw [q] at o d
      have e := ovov_ok hj o
      exact ⟨e.ok,e.den.trans d⟩
    | st _ => rw [q] at o d; exact ⟨o,d⟩
    | cat _ _ => rw [q] at o d; exact ⟨o,d⟩
    | mk _ _ _ => rw [q] at o d; exact ⟨o,d⟩
  | .mk a x v, j, hj, h => by
    obtain ⟨z,y⟩ := ok_canon hj h.1
    have o : (Co.mk a.canon x v).Ok j := ok_congr hj h.1 z y h
    have d : (Co.mk a.canon x v).den j = (Co.mk a x v).den j := by rw [den,y,den]
    rw [canon]
    cases q : a.canon with
    | mk w y' u =>
      rw [q] at o d
      rw [mkN]
      split_ifs with g
      · subst g
        have e := mkmk_ok o
        exact ⟨e.ok,e.den.trans d⟩
      · exact ⟨o,d⟩
    | st _ => rw [q] at o d; exact ⟨o,d⟩
    | cat _ _ => rw [q] at o d; exact ⟨o,d⟩
    | ov _ _ => rw [q] at o d; exact ⟨o,d⟩

/-- The canonical form of a good word is good and has the same rows. -/
theorem good_canon {c : Co} (hj : 4 < j) (h : c.Good j) : c.canon.Good j ∧ c.canon.den j = c.den j :=
  ⟨⟨(ok_canon hj h.1).1,c.canon_rw.code hj.le h.1 h.2⟩,(ok_canon hj h.1).2⟩

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

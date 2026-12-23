import LogicUnity.CrossRepo.RoadCrossRootMainCompRec
/-!
# The terms of the recursive class as `Primcodable` types

The three mutual types `Tr`, `Sp`, `Wd` of `RoadCrossRootTreeSyn` and `Mixed`. Written by `computable/scratch/tree.py`.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw Encodable
open Calc.Gen (Op Dir Tr Sp Wd Desc)
open PointerCover.Stack (Expr Cnf Mixed)
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

def opN : Op → ℕ | .opn => 0 | .cls => 1 | .inn => 2
@[rcomp] theorem c_opN : Computable fun o => opN o := by comp
theorem opN_lt (o) : opN o < 3 := by cases o <;> decide
theorem opN_inj {a b} (h : opN a = opN b) : a = b := by cases a <;> cases b <;> first | rfl | cases h
theorem opN_surj {n : ℕ} (h : n < 3) : ∃ o, opN o = n := by
  rcases n with _|_|_|n
  exacts [⟨.opn,rfl⟩,⟨.cls,rfl⟩,⟨.inn,rfl⟩,by omega]
def dirN : Dir → ℕ | .l => 0 | .r => 1 | .c => 2 | .s => 3
@[rcomp] theorem c_dirN : Computable fun o => dirN o := by comp
theorem dirN_lt (o) : dirN o < 4 := by cases o <;> decide
theorem dirN_inj {a b} (h : dirN a = dirN b) : a = b := by cases a <;> cases b <;> first | rfl | cases h
def dirsCode (l : List Dir) : ℕ := l.foldr (fun d s => 4*s+dirN d+1) 0
@[rcomp] theorem c_dirsCode : Computable fun l => dirsCode l := by comp
theorem dirs_inj : ∀ a b, dirsCode a = dirsCode b → a = b
  | [],[],_ => rfl
  | [],_::_,h => by simp only [dirsCode,List.foldr_cons,List.foldr_nil] at h; omega
  | _::_,[],h => by simp only [dirsCode,List.foldr_cons,List.foldr_nil] at h; omega
  | d::a,e::b,h => by
    change 4*dirsCode a+dirN d+1 = 4*dirsCode b+dirN e+1 at h
    have := dirN_lt d; have := dirN_lt e
    rw [dirN_inj (a:=d) (b:=e) (by omega),dirs_inj a b (by omega)]
theorem dirs_surj (n : ℕ) : ∃ l, dirsCode l = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨[],rfl⟩
    | succ n =>
      obtain ⟨l,h⟩ := ih (n/4) (by omega)
      obtain ⟨d,k⟩ : ∃ d, dirN d = n%4 := by
        have : n%4 < 4 := Nat.mod_lt _ (by norm_num)
        generalize n%4 = m at this
        rcases m with _|_|_|_|m
        exacts [⟨.l,rfl⟩,⟨.r,rfl⟩,⟨.c,rfl⟩,⟨.s,rfl⟩,by omega]
      exact ⟨d::l,by change 4*dirsCode l+dirN d+1 = _; omega⟩

/-! ### Codes -/
mutual
noncomputable def trCode : Tr → ℕ
  | .leaf x0 x1 => 9*(Nat.pair (encode x0) (encode x1))+0
  | .src x0 => 9*(encode x0)+1
  | .stub x0 => 9*(trCode x0)+2
  | .row x0 x1 x2 x3 => 9*(Nat.pair (trCode x1) (Nat.pair (spCode x2) (wdCode x3)))+(3+opN x0)
  | .big x0 x1 x2 x3 x4 => 9*(Nat.pair (trCode x1) (Nat.pair (trCode x2) (Nat.pair (spCode x3) (wdCode x4))))+(6+opN x0)
noncomputable def spCode : Sp → ℕ
  | .eps => 0
  | .ins x0 x1 x2 => Nat.pair (encode x0) (Nat.pair (trCode x1) (trCode x2))+1
noncomputable def wdCode : Wd → ℕ
  | .one x0 => 11*(spCode x0)+0
  | .put x0 x1 => 11*(Nat.pair (spCode x0) (trCode x1))+1
  | .sm x0 x1 x2 => 11*(Nat.pair (spCode x0) (Nat.pair (encode x1) (encode x2)))+2
  | .cat x0 x1 => 11*(Nat.pair (wdCode x0) (wdCode x1))+3
  | .cap x0 x1 => 11*(Nat.pair (spCode x0) (wdCode x1))+4
  | .inn x0 x1 => 11*(Nat.pair (spCode x0) (wdCode x1))+5
  | .ptr x0 x1 x2 => 11*(Nat.pair (spCode x0) (Nat.pair (wdCode x1) (wdCode x2)))+6
  | .ovr x0 x1 x2 x3 => 11*(Nat.pair (spCode x0) (Nat.pair (wdCode x1) (Nat.pair (encode x2) (encode x3))))+7
  | .nst x0 x1 x2 x3 => 11*(Nat.pair (spCode x0) (Nat.pair (wdCode x1) (Nat.pair (wdCode x2) (wdCode x3))))+8
  | .hi x0 x1 x2 => 11*(Nat.pair (spCode x0) (Nat.pair (wdCode x1) (encode x2)))+9
  | .mk x0 x1 x2 x3 => 11*(Nat.pair (spCode x0) (Nat.pair (wdCode x1) (Nat.pair (dirsCode x2) (encode x3))))+10
end
mutual
theorem tr_inj (x y : Tr) (h : trCode x = trCode y) : x = y := by
  cases x with
  | leaf x0 x1 =>
    cases y with
    | leaf x0y x1y =>
      simp only [trCode] at h
      have h : Nat.pair (encode x0) (encode x1) = Nat.pair (encode x0y) (encode x1y) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := encode_injective (h.1)
      have e1 := encode_injective (h.2)
      subst e0; subst e1; rfl
    | _ =>
      simp only [trCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | src x0 =>
    cases y with
    | src x0y =>
      simp only [trCode] at h
      have h : encode x0 = encode x0y := by omega
      have e0 := encode_injective (h)
      subst e0; rfl
    | _ =>
      simp only [trCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | stub x0 =>
    cases y with
    | stub x0y =>
      simp only [trCode] at h
      have h : trCode x0 = trCode x0y := by omega
      have e0 := tr_inj x0 x0y (h)
      subst e0; rfl
    | _ =>
      simp only [trCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | row x0 x1 x2 x3 =>
    cases y with
    | row x0y x1y x2y x3y =>
      simp only [trCode] at h
      have o1 := opN_lt x0; have o2 := opN_lt x0y
      have e0 := opN_inj (a:=x0) (b:=x0y) (by omega)
      have h : Nat.pair (trCode x1) (Nat.pair (spCode x2) (wdCode x3)) = Nat.pair (trCode x1y) (Nat.pair (spCode x2y) (wdCode x3y)) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e1 := tr_inj x1 x1y (h.1)
      have e2 := sp_inj x2 x2y (h.2.1)
      have e3 := wd_inj x3 x3y (h.2.2)
      subst e0; subst e1; subst e2; subst e3; rfl
    | _ =>
      simp only [trCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | big x0 x1 x2 x3 x4 =>
    cases y with
    | big x0y x1y x2y x3y x4y =>
      simp only [trCode] at h
      have o1 := opN_lt x0; have o2 := opN_lt x0y
      have e0 := opN_inj (a:=x0) (b:=x0y) (by omega)
      have h : Nat.pair (trCode x1) (Nat.pair (trCode x2) (Nat.pair (spCode x3) (wdCode x4))) = Nat.pair (trCode x1y) (Nat.pair (trCode x2y) (Nat.pair (spCode x3y) (wdCode x4y))) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e1 := tr_inj x1 x1y (h.1)
      have e2 := tr_inj x2 x2y (h.2.1)
      have e3 := sp_inj x3 x3y (h.2.2.1)
      have e4 := wd_inj x4 x4y (h.2.2.2)
      subst e0; subst e1; subst e2; subst e3; subst e4; rfl
    | _ =>
      simp only [trCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
termination_by structural x
theorem sp_inj (x y : Sp) (h : spCode x = spCode y) : x = y := by
  cases x with
  | eps  =>
    cases y with
    | eps  =>
      rfl
    | _ =>
      simp only [spCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | ins x0 x1 x2 =>
    cases y with
    | ins x0y x1y x2y =>
      simp only [spCode] at h
      have h : Nat.pair (encode x0) (Nat.pair (trCode x1) (trCode x2)) = Nat.pair (encode x0y) (Nat.pair (trCode x1y) (trCode x2y)) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := encode_injective (h.1)
      have e1 := tr_inj x1 x1y (h.2.1)
      have e2 := tr_inj x2 x2y (h.2.2)
      subst e0; subst e1; subst e2; rfl
    | _ =>
      simp only [spCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
termination_by structural x
theorem wd_inj (x y : Wd) (h : wdCode x = wdCode y) : x = y := by
  cases x with
  | one x0 =>
    cases y with
    | one x0y =>
      simp only [wdCode] at h
      have h : spCode x0 = spCode x0y := by omega
      have e0 := sp_inj x0 x0y (h)
      subst e0; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | put x0 x1 =>
    cases y with
    | put x0y x1y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (trCode x1) = Nat.pair (spCode x0y) (trCode x1y) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := tr_inj x1 x1y (h.2)
      subst e0; subst e1; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | sm x0 x1 x2 =>
    cases y with
    | sm x0y x1y x2y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (Nat.pair (encode x1) (encode x2)) = Nat.pair (spCode x0y) (Nat.pair (encode x1y) (encode x2y)) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := encode_injective (h.2.1)
      have e2 := encode_injective (h.2.2)
      subst e0; subst e1; subst e2; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | cat x0 x1 =>
    cases y with
    | cat x0y x1y =>
      simp only [wdCode] at h
      have h : Nat.pair (wdCode x0) (wdCode x1) = Nat.pair (wdCode x0y) (wdCode x1y) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := wd_inj x0 x0y (h.1)
      have e1 := wd_inj x1 x1y (h.2)
      subst e0; subst e1; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | cap x0 x1 =>
    cases y with
    | cap x0y x1y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (wdCode x1) = Nat.pair (spCode x0y) (wdCode x1y) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := wd_inj x1 x1y (h.2)
      subst e0; subst e1; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | inn x0 x1 =>
    cases y with
    | inn x0y x1y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (wdCode x1) = Nat.pair (spCode x0y) (wdCode x1y) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := wd_inj x1 x1y (h.2)
      subst e0; subst e1; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | ptr x0 x1 x2 =>
    cases y with
    | ptr x0y x1y x2y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (Nat.pair (wdCode x1) (wdCode x2)) = Nat.pair (spCode x0y) (Nat.pair (wdCode x1y) (wdCode x2y)) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := wd_inj x1 x1y (h.2.1)
      have e2 := wd_inj x2 x2y (h.2.2)
      subst e0; subst e1; subst e2; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | ovr x0 x1 x2 x3 =>
    cases y with
    | ovr x0y x1y x2y x3y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (Nat.pair (wdCode x1) (Nat.pair (encode x2) (encode x3))) = Nat.pair (spCode x0y) (Nat.pair (wdCode x1y) (Nat.pair (encode x2y) (encode x3y))) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := wd_inj x1 x1y (h.2.1)
      have e2 := encode_injective (h.2.2.1)
      have e3 := encode_injective (h.2.2.2)
      subst e0; subst e1; subst e2; subst e3; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | nst x0 x1 x2 x3 =>
    cases y with
    | nst x0y x1y x2y x3y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (Nat.pair (wdCode x1) (Nat.pair (wdCode x2) (wdCode x3))) = Nat.pair (spCode x0y) (Nat.pair (wdCode x1y) (Nat.pair (wdCode x2y) (wdCode x3y))) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := wd_inj x1 x1y (h.2.1)
      have e2 := wd_inj x2 x2y (h.2.2.1)
      have e3 := wd_inj x3 x3y (h.2.2.2)
      subst e0; subst e1; subst e2; subst e3; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | hi x0 x1 x2 =>
    cases y with
    | hi x0y x1y x2y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (Nat.pair (wdCode x1) (encode x2)) = Nat.pair (spCode x0y) (Nat.pair (wdCode x1y) (encode x2y)) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := wd_inj x1 x1y (h.2.1)
      have e2 := encode_injective (h.2.2)
      subst e0; subst e1; subst e2; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
  | mk x0 x1 x2 x3 =>
    cases y with
    | mk x0y x1y x2y x3y =>
      simp only [wdCode] at h
      have h : Nat.pair (spCode x0) (Nat.pair (wdCode x1) (Nat.pair (dirsCode x2) (encode x3))) = Nat.pair (spCode x0y) (Nat.pair (wdCode x1y) (Nat.pair (dirsCode x2y) (encode x3y))) := by omega
      simp only [Nat.pair_eq_pair] at h
      have e0 := sp_inj x0 x0y (h.1)
      have e1 := wd_inj x1 x1y (h.2.1)
      have e2 := dirs_inj _ _ (h.2.2.1)
      have e3 := encode_injective (h.2.2.2)
      subst e0; subst e1; subst e2; subst e3; rfl
    | _ =>
      simp only [wdCode] at h
      try have o1 := opN_lt x0
      first
      | omega
      | (rename_i o _ _ _; have o2 := opN_lt o; omega)
      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)
termination_by structural x
end
theorem tree_all (n : ℕ) : (∃ x, trCode x = n) ∧ (∃ x, spCode x = n) ∧ (∃ x, wdCode x = n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine ⟨?_,?_,?_⟩
    · obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 9*t+j ∧ j < 9 := ⟨n/9,n%9,by omega,by omega⟩
      by_cases p0 : j = 0
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨x0,h0⟩ := Full.surj (α:=Pat) a0
        obtain ⟨x1,h1⟩ := Full.surj (α:=ℕ) r0
        exact ⟨.leaf x0 x1,by simp only [trCode,h0,h1,rr0]; try omega⟩
      by_cases p1 : j = 1
      · obtain ⟨x0,h0⟩ := Full.surj (α:=Calc.Src) t
        exact ⟨.src x0,by simp only [trCode,h0]; try omega⟩
      by_cases p2 : j = 2
      · obtain ⟨x0,h0⟩ := (ih t (by omega)).1
        exact ⟨.stub x0,by simp only [trCode,h0]; try omega⟩
      by_cases p3 : j < 6
      · obtain ⟨o,ho⟩ := opN_surj (n:=j-3) (by omega)
        obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).1
        obtain ⟨x1,h1⟩ := (ih a1 (by omega)).2.1
        obtain ⟨x2,h2⟩ := (ih r1 (by omega)).2.2
        exact ⟨.row o x0 x1 x2,by simp only [trCode,h0,h1,h2,rr0,rr1,ho]; try omega⟩
      · obtain ⟨o,ho⟩ := opN_surj (n:=j-6) (by omega)
        obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
        obtain ⟨a2,r2,rr2,la2,lr2⟩ := ups r1
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).1
        obtain ⟨x1,h1⟩ := (ih a1 (by omega)).1
        obtain ⟨x2,h2⟩ := (ih a2 (by omega)).2.1
        obtain ⟨x3,h3⟩ := (ih r2 (by omega)).2.2
        exact ⟨.big o x0 x1 x2 x3,by simp only [trCode,h0,h1,h2,h3,rr0,rr1,rr2,ho]; try omega⟩
    · by_cases p : n = 0
      · exact ⟨.eps,by simp only [spCode]; omega⟩
      · obtain ⟨t,ht⟩ : ∃ t, n = t+1 := ⟨n-1,by omega⟩
        obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
        obtain ⟨x0,h0⟩ := Full.surj (α:=ℕ) a0
        obtain ⟨x1,h1⟩ := (ih a1 (by omega)).1
        obtain ⟨x2,h2⟩ := (ih r1 (by omega)).1
        exact ⟨.ins x0 x1 x2,by simp only [spCode,h0,h1,h2,rr0,rr1]; try omega⟩
    · by_cases n0 : n = 0
      · exact ⟨.one .eps,by simp only [wdCode,spCode]; omega⟩
      obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 11*t+j ∧ j < 11 := ⟨n/11,n%11,by omega,by omega⟩
      by_cases p0 : j = 0
      · obtain ⟨x0,h0⟩ := (ih t (by omega)).2.1
        exact ⟨.one x0,by simp only [wdCode,h0]; try omega⟩
      by_cases p1 : j = 1
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
        obtain ⟨x1,h1⟩ := (ih r0 (by omega)).1
        exact ⟨.put x0 x1,by simp only [wdCode,h0,h1,rr0]; try omega⟩
      by_cases p2 : j = 2
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
        obtain ⟨x1,h1⟩ := Full.surj (α:=Pat) a1
        obtain ⟨x2,h2⟩ := Full.surj (α:=ℕ) r1
        exact ⟨.sm x0 x1 x2,by simp only [wdCode,h0,h1,h2,rr0,rr1]; try omega⟩
      by_cases p3 : j = 3
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.2
        obtain ⟨x1,h1⟩ := (ih r0 (by omega)).2.2
        exact ⟨.cat x0 x1,by simp only [wdCode,h0,h1,rr0]; try omega⟩
      by_cases p4 : j = 4
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
        obtain ⟨x1,h1⟩ := (ih r0 (by omega)).2.2
        exact ⟨.cap x0 x1,by simp only [wdCode,h0,h1,rr0]; try omega⟩
      by_cases p5 : j = 5
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
        obtain ⟨x1,h1⟩ := (ih r0 (by omega)).2.2
        exact ⟨.inn x0 x1,by simp only [wdCode,h0,h1,rr0]; try omega⟩
      by_cases p6 : j = 6
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
        obtain ⟨x1,h1⟩ := (ih a1 (by omega)).2.2
        obtain ⟨x2,h2⟩ := (ih r1 (by omega)).2.2
        exact ⟨.ptr x0 x1 x2,by simp only [wdCode,h0,h1,h2,rr0,rr1]; try omega⟩
      by_cases p7 : j = 7
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
        obtain ⟨a2,r2,rr2,la2,lr2⟩ := ups r1
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
        obtain ⟨x1,h1⟩ := (ih a1 (by omega)).2.2
        obtain ⟨x2,h2⟩ := Full.surj (α:=Pat) a2
        obtain ⟨x3,h3⟩ := Full.surj (α:=ℕ) r2
        exact ⟨.ovr x0 x1 x2 x3,by simp only [wdCode,h0,h1,h2,h3,rr0,rr1,rr2]; try omega⟩
      by_cases p8 : j = 8
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
        obtain ⟨a2,r2,rr2,la2,lr2⟩ := ups r1
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
        obtain ⟨x1,h1⟩ := (ih a1 (by omega)).2.2
        obtain ⟨x2,h2⟩ := (ih a2 (by omega)).2.2
        obtain ⟨x3,h3⟩ := (ih r2 (by omega)).2.2
        exact ⟨.nst x0 x1 x2 x3,by simp only [wdCode,h0,h1,h2,h3,rr0,rr1,rr2]; try omega⟩
      by_cases p9 : j = 9
      · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
        obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
        obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
        obtain ⟨x1,h1⟩ := (ih a1 (by omega)).2.2
        obtain ⟨x2,h2⟩ := Full.surj (α:=ℕ) r1
        exact ⟨.hi x0 x1 x2,by simp only [wdCode,h0,h1,h2,rr0,rr1]; try omega⟩
      obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
      obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
      obtain ⟨a2,r2,rr2,la2,lr2⟩ := ups r1
      obtain ⟨x0,h0⟩ := (ih a0 (by omega)).2.1
      obtain ⟨x1,h1⟩ := (ih a1 (by omega)).2.2
      obtain ⟨x2,h2⟩ := dirs_surj a2
      obtain ⟨x3,h3⟩ := Full.surj (α:=ℕ) r2
      exact ⟨.mk x0 x1 x2 x3,by simp only [wdCode,h0,h1,h2,h3,rr0,rr1,rr2]; try omega⟩
noncomputable instance : Primcodable Tr := ofCode trCode ⟨fun x y h => tr_inj x y h,fun n => (tree_all n).1⟩
instance : Full Tr := ofCode_full ⟨fun x y h => tr_inj x y h,fun n => (tree_all n).1⟩
noncomputable instance : Primcodable Sp := ofCode spCode ⟨fun x y h => sp_inj x y h,fun n => (tree_all n).2.1⟩
instance : Full Sp := ofCode_full ⟨fun x y h => sp_inj x y h,fun n => (tree_all n).2.1⟩
noncomputable instance : Primcodable Wd := ofCode wdCode ⟨fun x y h => wd_inj x y h,fun n => (tree_all n).2.2⟩
instance : Full Wd := ofCode_full ⟨fun x y h => wd_inj x y h,fun n => (tree_all n).2.2⟩
/-! ### `Tr` -/
abbrev trV : Type := (Pat × ℕ) ⊕ Calc.Src ⊕ Tr ⊕ (Op × Tr × Sp × Wd) ⊕ (Op × Tr × Tr × Sp × Wd)
def trMk : trV → Tr
  | .inl (x0,x1) => .leaf x0 x1
  | .inr (.inl x0) => .src x0
  | .inr (.inr (.inl x0)) => .stub x0
  | .inr (.inr (.inr (.inl (x0,x1,x2,x3)))) => .row x0 x1 x2 x3
  | .inr (.inr (.inr (.inr ((x0,x1,x2,x3,x4))))) => .big x0 x1 x2 x3 x4
def trView : Tr → trV
  | .leaf x0 x1 => .inl (x0,x1)
  | .src x0 => .inr (.inl x0)
  | .stub x0 => .inr (.inr (.inl x0))
  | .row x0 x1 x2 x3 => .inr (.inr (.inr (.inl (x0,x1,x2,x3))))
  | .big x0 x1 x2 x3 x4 => .inr (.inr (.inr (.inr ((x0,x1,x2,x3,x4)))))
theorem tr_mkview (t : Tr) : trMk (trView t) = t := by cases t <;> rfl
theorem tr_viewmk (v : trV) : trView (trMk v) = v := by
  rcases v with ⟨_,_⟩ | _ | _ | ⟨_,_,_,_⟩ | ⟨_,_,_,_,_⟩ <;> rfl
theorem tr_mk_comp : Computable (trMk : trV → Tr) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : trV => match v with | .inl p => 9*(Nat.pair (encode (p.1)) (encode (p.2)))+0 | .inr (.inl p) => 9*(encode (p))+1 | .inr (.inr (.inl p)) => 9*(encode (p))+2 | .inr (.inr (.inr (.inl p))) => 9*(Nat.pair (encode (p.2.1)) (Nat.pair (encode (p.2.2.1)) (encode (p.2.2.2))))+(3+opN (p.1)) | .inr (.inr (.inr (.inr (p)))) => 9*(Nat.pair (encode (p.2.1)) (Nat.pair (encode (p.2.2.1)) (Nat.pair (encode (p.2.2.2.1)) (encode (p.2.2.2.2)))))+(6+opN (p.1))) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_,_⟩ | _ | _ | ⟨_,_,_,_⟩ | ⟨_,_,_,_,_⟩ <;> (show trCode _ = _; simp only [trMk,trCode]; try rfl)
theorem tr_view_comp : Computable (trView : Tr → trV) := inv_comp tr_mk_comp tr_viewmk tr_mkview
@[rcomp] theorem tr_leaf : Computable fun p : Pat × ℕ => (.leaf p.1 p.2 : Tr) := by
  have h : Computable fun p : Pat × ℕ => (.inl p : trV) := by comp
  exact tr_mk_comp.comp h
@[rcomp] theorem tr_src : Computable fun p : Calc.Src => (.src p : Tr) := by
  have h : Computable fun p : Calc.Src => (.inr (.inl p) : trV) := by comp
  exact tr_mk_comp.comp h
@[rcomp] theorem tr_stub : Computable fun p : Tr => (.stub p : Tr) := by
  have h : Computable fun p : Tr => (.inr (.inr (.inl p)) : trV) := by comp
  exact tr_mk_comp.comp h
@[rcomp] theorem tr_row : Computable fun p : Op × Tr × Sp × Wd => (.row p.1 p.2.1 p.2.2.1 p.2.2.2 : Tr) := by
  have h : Computable fun p : Op × Tr × Sp × Wd => (.inr (.inr (.inr (.inl p))) : trV) := by comp
  exact tr_mk_comp.comp h
@[rcomp] theorem tr_big : Computable fun p : Op × Tr × Tr × Sp × Wd => (.big p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 : Tr) := by
  have h : Computable fun p : Op × Tr × Tr × Sp × Wd => (.inr (.inr (.inr (.inr (p)))) : trV) := by comp
  exact tr_mk_comp.comp h
def tr_d0 : Tr → Option (Pat × ℕ)
  | .leaf x0 x1 => some (x0,x1)
  | _ => none
theorem tr_d0_comp : Computable (tr_d0 : Tr → Option (Pat × ℕ)) := by
  have h : Computable fun v : trV => (match v with | .inl x => some x | _ => none : Option (Pat × ℕ)) := by comp
  exact (h.comp tr_view_comp).of_eq fun t => by cases t <;> rfl
def tr_d1 : Tr → Option (Calc.Src)
  | .src x0 => some x0
  | _ => none
theorem tr_d1_comp : Computable (tr_d1 : Tr → Option (Calc.Src)) := by
  have h : Computable fun v : trV => (match v with | .inr (.inl x) => some x | _ => none : Option (Calc.Src)) := by comp
  exact (h.comp tr_view_comp).of_eq fun t => by cases t <;> rfl
def tr_d2 : Tr → Option (Tr)
  | .stub x0 => some x0
  | _ => none
theorem tr_d2_comp : Computable (tr_d2 : Tr → Option (Tr)) := by
  have h : Computable fun v : trV => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (Tr)) := by comp
  exact (h.comp tr_view_comp).of_eq fun t => by cases t <;> rfl
def tr_d3 : Tr → Option (Op × Tr × Sp × Wd)
  | .row x0 x1 x2 x3 => some (x0,x1,x2,x3)
  | _ => none
theorem tr_d3_comp : Computable (tr_d3 : Tr → Option (Op × Tr × Sp × Wd)) := by
  have h : Computable fun v : trV => (match v with | .inr (.inr (.inr (.inl x))) => some x | _ => none : Option (Op × Tr × Sp × Wd)) := by comp
  exact (h.comp tr_view_comp).of_eq fun t => by cases t <;> rfl
def tr_d4 : Tr → Option (Op × Tr × Tr × Sp × Wd)
  | .big x0 x1 x2 x3 x4 => some (x0,x1,x2,x3,x4)
  | _ => none
theorem tr_d4_comp : Computable (tr_d4 : Tr → Option (Op × Tr × Tr × Sp × Wd)) := by
  have h : Computable fun v : trV => (match v with | .inr (.inr (.inr (.inr (x)))) => some x | _ => none : Option (Op × Tr × Tr × Sp × Wd)) := by comp
  exact (h.comp tr_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.trCases {t : γ → Tr} {f0 : γ → Pat → ℕ → σ} {f1 : γ → Calc.Src → σ} {f2 : γ → Tr → σ} {f3 : γ → Op → Tr → Sp → Wd → σ} {f4 : γ → Op → Tr → Tr → Sp → Wd → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (Pat × ℕ) => I p.1 ∧ t p.1 = .leaf p.2.1 p.2.2) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2)
    (h1 : RC F (fun p : γ × (Calc.Src) => I p.1 ∧ t p.1 = .src p.2) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F (fun p : γ × (Tr) => I p.1 ∧ t p.1 = .stub p.2) (fun p => R p.1) fun p => f2 p.1 p.2)
    (h3 : RC F (fun p : γ × (Op × Tr × Sp × Wd) => I p.1 ∧ t p.1 = .row p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1) fun p => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h4 : RC F (fun p : γ × (Op × Tr × Tr × Sp × Wd) => I p.1 ∧ t p.1 = .big p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) (fun p => R p.1) fun p => f4 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :
    RC F I R fun c => Tr.casesOn (motive_1:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) (f4 c) := by
  refine RC.step (o:=fun c => tr_d0 (t c)) (f:=fun c p => f0 c p.1 p.2) ((h.app tr_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [tr_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [tr_d0] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => tr_d1 (t c)) (f:=fun c p => f1 c p) ((h.app tr_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [tr_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [tr_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => tr_d2 (t c)) (f:=fun c p => f2 c p) ((h.app tr_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [tr_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [tr_d2] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => tr_d3 (t c)) (f:=fun c p => f3 c p.1 p.2.1 p.2.2.1 p.2.2.2) ((h.app tr_d3_comp).mono fun c h => h.1.1.1) (h3.mono fun p h => ⟨h.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [tr_d3] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [tr_d3] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => tr_d4 (t c)) (f:=fun c p => f4 c p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ((h.app tr_d4_comp).mono fun c h => h.1.1.1.1) (h4.mono fun p h => ⟨h.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [tr_d4] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [tr_d4] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [tr_d0,tr_d1,tr_d2,tr_d3,tr_d4]
/-! ### `Sp` -/
abbrev spV : Type := Unit ⊕ (ℕ × Tr × Tr)
def spMk : spV → Sp
  | .inl () => .eps
  | .inr ((x0,x1,x2)) => .ins x0 x1 x2
def spView : Sp → spV
  | .eps  => .inl ()
  | .ins x0 x1 x2 => .inr ((x0,x1,x2))
theorem sp_mkview (t : Sp) : spMk (spView t) = t := by cases t <;> rfl
theorem sp_viewmk (v : spV) : spView (spMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_,_⟩ <;> rfl
theorem sp_mk_comp : Computable (spMk : spV → Sp) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : spV => match v with | .inl _ => 0 | .inr (p) => Nat.pair (encode (p.1)) (Nat.pair (encode (p.2.1)) (encode (p.2.2)))+1) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_,_⟩ <;> (show spCode _ = _; simp only [spMk,spCode]; try rfl)
theorem sp_view_comp : Computable (spView : Sp → spV) := inv_comp sp_mk_comp sp_viewmk sp_mkview
@[rcomp] theorem sp_ins : Computable fun p : ℕ × Tr × Tr => (.ins p.1 p.2.1 p.2.2 : Sp) := by
  have h : Computable fun p : ℕ × Tr × Tr => (.inr (p) : spV) := by comp
  exact sp_mk_comp.comp h
def sp_d0 : Sp → Option (Unit)
  | .eps => some ()
  | _ => none
theorem sp_d0_comp : Computable (sp_d0 : Sp → Option (Unit)) := by
  have h : Computable fun v : spV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp sp_view_comp).of_eq fun t => by cases t <;> rfl
def sp_d1 : Sp → Option (ℕ × Tr × Tr)
  | .ins x0 x1 x2 => some (x0,x1,x2)
  | _ => none
theorem sp_d1_comp : Computable (sp_d1 : Sp → Option (ℕ × Tr × Tr)) := by
  have h : Computable fun v : spV => (match v with | .inr (x) => some x | _ => none : Option (ℕ × Tr × Tr)) := by comp
  exact (h.comp sp_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.spCases {t : γ → Sp} {f0 : γ → σ} {f1 : γ → ℕ → Tr → Tr → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .eps) R f0)
    (h1 : RC F (fun p : γ × (ℕ × Tr × Tr) => I p.1 ∧ t p.1 = .ins p.2.1 p.2.2.1 p.2.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) :
    RC F I R fun c => Sp.casesOn (motive_2:=fun _ => σ) (t c) (f0 c) (f1 c) := by
  refine RC.stepU (o:=fun c => sp_d0 (t c)) ((h.app sp_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [sp_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [sp_d0])
  refine RC.step (o:=fun c => sp_d1 (t c)) (f:=fun c p => f1 c p.1 p.2.1 p.2.2) ((h.app sp_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [sp_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [sp_d1] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [sp_d0,sp_d1]
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 200000
/-! ### `Wd` -/
abbrev wdV : Type := Sp ⊕ (Sp × Tr) ⊕ (Sp × Pat × ℕ) ⊕ (Wd × Wd) ⊕ (Sp × Wd) ⊕ (Sp × Wd) ⊕ (Sp × Wd × Wd) ⊕ (Sp × Wd × Pat × ℕ) ⊕ (Sp × Wd × Wd × Wd) ⊕ (Sp × Wd × ℕ) ⊕ (Sp × Wd × (List Dir) × ℕ)
def wdMk : wdV → Wd
  | .inl x0 => .one x0
  | .inr (.inl (x0,x1)) => .put x0 x1
  | .inr (.inr (.inl (x0,x1,x2))) => .sm x0 x1 x2
  | .inr (.inr (.inr (.inl (x0,x1)))) => .cat x0 x1
  | .inr (.inr (.inr (.inr (.inl (x0,x1))))) => .cap x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inl (x0,x1)))))) => .inn x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1,x2))))))) => .ptr x0 x1 x2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1,x2,x3)))))))) => .ovr x0 x1 x2 x3
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1,x2,x3))))))))) => .nst x0 x1 x2 x3
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1,x2)))))))))) => .hi x0 x1 x2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((x0,x1,x2,x3))))))))))) => .mk x0 x1 x2 x3
def wdView : Wd → wdV
  | .one x0 => .inl x0
  | .put x0 x1 => .inr (.inl (x0,x1))
  | .sm x0 x1 x2 => .inr (.inr (.inl (x0,x1,x2)))
  | .cat x0 x1 => .inr (.inr (.inr (.inl (x0,x1))))
  | .cap x0 x1 => .inr (.inr (.inr (.inr (.inl (x0,x1)))))
  | .inn x0 x1 => .inr (.inr (.inr (.inr (.inr (.inl (x0,x1))))))
  | .ptr x0 x1 x2 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1,x2)))))))
  | .ovr x0 x1 x2 x3 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1,x2,x3))))))))
  | .nst x0 x1 x2 x3 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1,x2,x3)))))))))
  | .hi x0 x1 x2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1,x2))))))))))
  | .mk x0 x1 x2 x3 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((x0,x1,x2,x3)))))))))))
theorem wd_mkview (t : Wd) : wdMk (wdView t) = t := by cases t <;> rfl
theorem wd_viewmk (v : wdV) : wdView (wdMk v) = v := by
  rcases v with _ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;> rfl
theorem wd_mk_comp : Computable (wdMk : wdV → Wd) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : wdV => match v with | .inl p => 11*(encode (p))+0 | .inr (.inl p) => 11*(Nat.pair (encode (p.1)) (encode (p.2)))+1 | .inr (.inr (.inl p)) => 11*(Nat.pair (encode (p.1)) (Nat.pair (encode (p.2.1)) (encode (p.2.2))))+2 | .inr (.inr (.inr (.inl p))) => 11*(Nat.pair (encode (p.1)) (encode (p.2)))+3 | .inr (.inr (.inr (.inr (.inl p)))) => 11*(Nat.pair (encode (p.1)) (encode (p.2)))+4 | .inr (.inr (.inr (.inr (.inr (.inl p))))) => 11*(Nat.pair (encode (p.1)) (encode (p.2)))+5 | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => 11*(Nat.pair (encode (p.1)) (Nat.pair (encode (p.2.1)) (encode (p.2.2))))+6 | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) => 11*(Nat.pair (encode (p.1)) (Nat.pair (encode (p.2.1)) (Nat.pair (encode (p.2.2.1)) (encode (p.2.2.2)))))+7 | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) => 11*(Nat.pair (encode (p.1)) (Nat.pair (encode (p.2.1)) (Nat.pair (encode (p.2.2.1)) (encode (p.2.2.2)))))+8 | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))) => 11*(Nat.pair (encode (p.1)) (Nat.pair (encode (p.2.1)) (encode (p.2.2))))+9 | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (p)))))))))) => 11*(Nat.pair (encode (p.1)) (Nat.pair (encode (p.2.1)) (Nat.pair (dirsCode (p.2.2.1)) (encode (p.2.2.2)))))+10) ?_ fun v _ => ?_
  · rc
  · rcases v with _ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;> (show wdCode _ = _; simp only [wdMk,wdCode]; try rfl)
theorem wd_view_comp : Computable (wdView : Wd → wdV) := inv_comp wd_mk_comp wd_viewmk wd_mkview
@[rcomp] theorem wd_one : Computable fun p : Sp => (.one p : Wd) := by
  have h : Computable fun p : Sp => (.inl p : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_put : Computable fun p : Sp × Tr => (.put p.1 p.2 : Wd) := by
  have h : Computable fun p : Sp × Tr => (.inr (.inl p) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_sm : Computable fun p : Sp × Pat × ℕ => (.sm p.1 p.2.1 p.2.2 : Wd) := by
  have h : Computable fun p : Sp × Pat × ℕ => (.inr (.inr (.inl p)) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_cat : Computable fun p : Wd × Wd => (.cat p.1 p.2 : Wd) := by
  have h : Computable fun p : Wd × Wd => (.inr (.inr (.inr (.inl p))) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_cap : Computable fun p : Sp × Wd => (.cap p.1 p.2 : Wd) := by
  have h : Computable fun p : Sp × Wd => (.inr (.inr (.inr (.inr (.inl p)))) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_inn : Computable fun p : Sp × Wd => (.inn p.1 p.2 : Wd) := by
  have h : Computable fun p : Sp × Wd => (.inr (.inr (.inr (.inr (.inr (.inl p))))) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_ptr : Computable fun p : Sp × Wd × Wd => (.ptr p.1 p.2.1 p.2.2 : Wd) := by
  have h : Computable fun p : Sp × Wd × Wd => (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_ovr : Computable fun p : Sp × Wd × Pat × ℕ => (.ovr p.1 p.2.1 p.2.2.1 p.2.2.2 : Wd) := by
  have h : Computable fun p : Sp × Wd × Pat × ℕ => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_nst : Computable fun p : Sp × Wd × Wd × Wd => (.nst p.1 p.2.1 p.2.2.1 p.2.2.2 : Wd) := by
  have h : Computable fun p : Sp × Wd × Wd × Wd => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_hi : Computable fun p : Sp × Wd × ℕ => (.hi p.1 p.2.1 p.2.2 : Wd) := by
  have h : Computable fun p : Sp × Wd × ℕ => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))) : wdV) := by comp
  exact wd_mk_comp.comp h
@[rcomp] theorem wd_mk : Computable fun p : Sp × Wd × (List Dir) × ℕ => (.mk p.1 p.2.1 p.2.2.1 p.2.2.2 : Wd) := by
  have h : Computable fun p : Sp × Wd × (List Dir) × ℕ => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (p)))))))))) : wdV) := by comp
  exact wd_mk_comp.comp h
def wd_d0 : Wd → Option (Sp)
  | .one x0 => some x0
  | _ => none
theorem wd_d0_comp : Computable (wd_d0 : Wd → Option (Sp)) := by
  have h : Computable fun v : wdV => (match v with | .inl x => some x | _ => none : Option (Sp)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d1 : Wd → Option (Sp × Tr)
  | .put x0 x1 => some (x0,x1)
  | _ => none
theorem wd_d1_comp : Computable (wd_d1 : Wd → Option (Sp × Tr)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inl x) => some x | _ => none : Option (Sp × Tr)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d2 : Wd → Option (Sp × Pat × ℕ)
  | .sm x0 x1 x2 => some (x0,x1,x2)
  | _ => none
theorem wd_d2_comp : Computable (wd_d2 : Wd → Option (Sp × Pat × ℕ)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (Sp × Pat × ℕ)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d3 : Wd → Option (Wd × Wd)
  | .cat x0 x1 => some (x0,x1)
  | _ => none
theorem wd_d3_comp : Computable (wd_d3 : Wd → Option (Wd × Wd)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inr (.inl x))) => some x | _ => none : Option (Wd × Wd)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d4 : Wd → Option (Sp × Wd)
  | .cap x0 x1 => some (x0,x1)
  | _ => none
theorem wd_d4_comp : Computable (wd_d4 : Wd → Option (Sp × Wd)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inr (.inr (.inl x)))) => some x | _ => none : Option (Sp × Wd)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d5 : Wd → Option (Sp × Wd)
  | .inn x0 x1 => some (x0,x1)
  | _ => none
theorem wd_d5_comp : Computable (wd_d5 : Wd → Option (Sp × Wd)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inr (.inr (.inr (.inl x))))) => some x | _ => none : Option (Sp × Wd)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d6 : Wd → Option (Sp × Wd × Wd)
  | .ptr x0 x1 x2 => some (x0,x1,x2)
  | _ => none
theorem wd_d6_comp : Computable (wd_d6 : Wd → Option (Sp × Wd × Wd)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => some x | _ => none : Option (Sp × Wd × Wd)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d7 : Wd → Option (Sp × Wd × Pat × ℕ)
  | .ovr x0 x1 x2 x3 => some (x0,x1,x2,x3)
  | _ => none
theorem wd_d7_comp : Computable (wd_d7 : Wd → Option (Sp × Wd × Pat × ℕ)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => some x | _ => none : Option (Sp × Wd × Pat × ℕ)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d8 : Wd → Option (Sp × Wd × Wd × Wd)
  | .nst x0 x1 x2 x3 => some (x0,x1,x2,x3)
  | _ => none
theorem wd_d8_comp : Computable (wd_d8 : Wd → Option (Sp × Wd × Wd × Wd)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => some x | _ => none : Option (Sp × Wd × Wd × Wd)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d9 : Wd → Option (Sp × Wd × ℕ)
  | .hi x0 x1 x2 => some (x0,x1,x2)
  | _ => none
theorem wd_d9_comp : Computable (wd_d9 : Wd → Option (Sp × Wd × ℕ)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => some x | _ => none : Option (Sp × Wd × ℕ)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
def wd_d10 : Wd → Option (Sp × Wd × (List Dir) × ℕ)
  | .mk x0 x1 x2 x3 => some (x0,x1,x2,x3)
  | _ => none
theorem wd_d10_comp : Computable (wd_d10 : Wd → Option (Sp × Wd × (List Dir) × ℕ)) := by
  have h : Computable fun v : wdV => (match v with | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x)))))))))) => some x | _ => none : Option (Sp × Wd × (List Dir) × ℕ)) := by comp
  exact (h.comp wd_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.wdCases {t : γ → Wd} {f0 : γ → Sp → σ} {f1 : γ → Sp → Tr → σ} {f2 : γ → Sp → Pat → ℕ → σ} {f3 : γ → Wd → Wd → σ} {f4 : γ → Sp → Wd → σ} {f5 : γ → Sp → Wd → σ} {f6 : γ → Sp → Wd → Wd → σ} {f7 : γ → Sp → Wd → Pat → ℕ → σ} {f8 : γ → Sp → Wd → Wd → Wd → σ} {f9 : γ → Sp → Wd → ℕ → σ} {f10 : γ → Sp → Wd → (List Dir) → ℕ → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (Sp) => I p.1 ∧ t p.1 = .one p.2) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × (Sp × Tr) => I p.1 ∧ t p.1 = .put p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2)
    (h2 : RC F (fun p : γ × (Sp × Pat × ℕ) => I p.1 ∧ t p.1 = .sm p.2.1 p.2.2.1 p.2.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (h3 : RC F (fun p : γ × (Wd × Wd) => I p.1 ∧ t p.1 = .cat p.2.1 p.2.2) (fun p => R p.1) fun p => f3 p.1 p.2.1 p.2.2)
    (h4 : RC F (fun p : γ × (Sp × Wd) => I p.1 ∧ t p.1 = .cap p.2.1 p.2.2) (fun p => R p.1) fun p => f4 p.1 p.2.1 p.2.2)
    (h5 : RC F (fun p : γ × (Sp × Wd) => I p.1 ∧ t p.1 = .inn p.2.1 p.2.2) (fun p => R p.1) fun p => f5 p.1 p.2.1 p.2.2)
    (h6 : RC F (fun p : γ × (Sp × Wd × Wd) => I p.1 ∧ t p.1 = .ptr p.2.1 p.2.2.1 p.2.2.2) (fun p => R p.1) fun p => f6 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (h7 : RC F (fun p : γ × (Sp × Wd × Pat × ℕ) => I p.1 ∧ t p.1 = .ovr p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1) fun p => f7 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h8 : RC F (fun p : γ × (Sp × Wd × Wd × Wd) => I p.1 ∧ t p.1 = .nst p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1) fun p => f8 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h9 : RC F (fun p : γ × (Sp × Wd × ℕ) => I p.1 ∧ t p.1 = .hi p.2.1 p.2.2.1 p.2.2.2) (fun p => R p.1) fun p => f9 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (h10 : RC F (fun p : γ × (Sp × Wd × (List Dir) × ℕ) => I p.1 ∧ t p.1 = .mk p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1) fun p => f10 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    RC F I R fun c => Wd.casesOn (motive_3:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) (f4 c) (f5 c) (f6 c) (f7 c) (f8 c) (f9 c) (f10 c) := by
  refine RC.step (o:=fun c => wd_d0 (t c)) (f:=fun c p => f0 c p) ((h.app wd_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d0] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d1 (t c)) (f:=fun c p => f1 c p.1 p.2) ((h.app wd_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d2 (t c)) (f:=fun c p => f2 c p.1 p.2.1 p.2.2) ((h.app wd_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d2] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d3 (t c)) (f:=fun c p => f3 c p.1 p.2) ((h.app wd_d3_comp).mono fun c h => h.1.1.1) (h3.mono fun p h => ⟨h.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d3] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d3] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d4 (t c)) (f:=fun c p => f4 c p.1 p.2) ((h.app wd_d4_comp).mono fun c h => h.1.1.1.1) (h4.mono fun p h => ⟨h.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d4] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d4] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d5 (t c)) (f:=fun c p => f5 c p.1 p.2) ((h.app wd_d5_comp).mono fun c h => h.1.1.1.1.1) (h5.mono fun p h => ⟨h.1.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d5] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d5] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d6 (t c)) (f:=fun c p => f6 c p.1 p.2.1 p.2.2) ((h.app wd_d6_comp).mono fun c h => h.1.1.1.1.1.1) (h6.mono fun p h => ⟨h.1.1.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d6] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d6] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d7 (t c)) (f:=fun c p => f7 c p.1 p.2.1 p.2.2.1 p.2.2.2) ((h.app wd_d7_comp).mono fun c h => h.1.1.1.1.1.1.1) (h7.mono fun p h => ⟨h.1.1.1.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d7] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d7] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d8 (t c)) (f:=fun c p => f8 c p.1 p.2.1 p.2.2.1 p.2.2.2) ((h.app wd_d8_comp).mono fun c h => h.1.1.1.1.1.1.1.1) (h8.mono fun p h => ⟨h.1.1.1.1.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d8] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d8] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d9 (t c)) (f:=fun c p => f9 c p.1 p.2.1 p.2.2) ((h.app wd_d9_comp).mono fun c h => h.1.1.1.1.1.1.1.1.1) (h9.mono fun p h => ⟨h.1.1.1.1.1.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d9] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d9] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wd_d10 (t c)) (f:=fun c p => f10 c p.1 p.2.1 p.2.2.1 p.2.2.2) ((h.app wd_d10_comp).mono fun c h => h.1.1.1.1.1.1.1.1.1.1) (h10.mono fun p h => ⟨h.1.1.1.1.1.1.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wd_d10] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wd_d10] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [wd_d0,wd_d1,wd_d2,wd_d3,wd_d4,wd_d5,wd_d6,wd_d7,wd_d8,wd_d9,wd_d10]

/-! ### `Mixed`: the children as a list -/
noncomputable def mxCode : Mixed → ℕ
  | .seed => 0
  | .raise t => 2*mxCode t+1
  | .move p q d kids w => 2*Nat.pair (mxCode p) (Nat.pair (mxCode q) (Nat.pair (encode (List.ofFn fun i : Fin d => mxCode (kids i))) (encode (α:=List ℕ) w)))+2
theorem mx_inj : Function.Injective mxCode := by
  intro x
  induction x with
  | seed => intro y h; cases y <;> simp only [mxCode] at h <;> first | rfl | omega
  | raise t ih =>
    intro y h
    cases y with
    | raise u => simp only [mxCode] at h; rw [ih (a₂:=u) (by omega)]
    | _ => simp only [mxCode] at h; omega
  | move p q d kids w ihp ihq ihk =>
    intro y h
    cases y with
    | move p2 q2 d2 kids2 w2 =>
      simp only [mxCode] at h
      have h : Nat.pair (mxCode p) (Nat.pair (mxCode q) (Nat.pair (encode (List.ofFn fun i : Fin d => mxCode (kids i))) (encode (α:=List ℕ) w))) = Nat.pair (mxCode p2) (Nat.pair (mxCode q2) (Nat.pair (encode (List.ofFn fun i : Fin d2 => mxCode (kids2 i))) (encode (α:=List ℕ) w2))) := by omega
      simp only [Nat.pair_eq_pair] at h
      obtain ⟨h1,h2,h3,h4⟩ := h
      have h3 := encode_injective h3
      have hd := congrArg List.length h3
      simp only [List.length_ofFn] at hd
      subst hd
      have h3 := List.ofFn_injective h3
      have hk : kids = kids2 := funext fun i => ihk i (congrFun h3 i)
      rw [ihp h1,ihq h2,hk,encode_injective (α:=List ℕ) h4]
    | _ => simp only [mxCode] at h; omega
theorem list_ex {α : Type} {c : α → ℕ} : ∀ {l : List ℕ}, (∀ n ∈ l, ∃ x, c x = n) → ∃ k : List α, k.map c = l
  | [],_ => ⟨[],rfl⟩
  | n::l,h => by
    obtain ⟨x,hx⟩ := h n (by simp)
    obtain ⟨k,hk⟩ := list_ex (l:=l) fun m h' => h m (by simp [h'])
    exact ⟨x::k,by simp [hx,hk]⟩
theorem mem_code : ∀ {l : List ℕ} {n}, n ∈ l → n < encode l
  | a::l,n,h => by
    have e : encode (a::l) = Nat.pair a (encode l)+1 := rfl
    have := Nat.left_le_pair a (encode l); have := Nat.right_le_pair a (encode l)
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := mem_code h; omega
theorem ofFn_get_map {α β : Type} (l : List α) (f : α → β) : (List.ofFn fun i : Fin l.length => f (l.get i)) = l.map f :=
  List.ext_getElem (by simp) (by simp)
theorem mx_surj : Function.Surjective mxCode := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · exact ⟨.seed,q0.symm⟩
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 2*t+1+j ∧ j < 2 := ⟨(n-1)/2,(n-1)%2,by omega,by omega⟩
    by_cases p : j = 0
    · obtain ⟨x,h⟩ := ih t (by omega)
      exact ⟨.raise x,by simp only [mxCode,h]; omega⟩
    · obtain ⟨a,r,rfl,h1,h2⟩ := ups t
      obtain ⟨b,s,rfl,h3,h4⟩ := ups r
      obtain ⟨c,w,rfl,h5,h6⟩ := ups s
      obtain ⟨x,rfl⟩ := ih a (by omega)
      obtain ⟨y,rfl⟩ := ih b (by omega)
      obtain ⟨l,rfl⟩ := Full.surj (α:=List ℕ) c
      obtain ⟨v,rfl⟩ := Full.surj (α:=List ℕ) w
      obtain ⟨k,rfl⟩ := list_ex (c:=mxCode) (l:=l) fun n h => ih n (by have := mem_code h; omega)
      refine ⟨.move x y k.length k.get v,?_⟩
      have e : (List.ofFn fun i : Fin k.length => mxCode (k.get i)) = k.map mxCode := by
        exact ofFn_get_map _ _
      simp only [mxCode,e]; omega
noncomputable instance : Primcodable Mixed := ofCode mxCode ⟨mx_inj,mx_surj⟩
instance : Full Mixed := ofCode_full ⟨mx_inj,mx_surj⟩
theorem mx_list : ∀ l : List Mixed, encode (l.map mxCode) = encode l
  | [] => rfl
  | a::l => by
    show Nat.pair _ (encode (l.map mxCode))+1 = Nat.pair (encode a) (encode l)+1
    rw [mx_list l]; rfl
abbrev mxV : Type := Unit ⊕ Mixed ⊕ (Mixed × Mixed × List Mixed × List ℕ)
def mxMk : mxV → Mixed
  | .inl _ => .seed
  | .inr (.inl t) => .raise t
  | .inr (.inr (p,q,l,w)) => .move p q l.length l.get w
def mxView : Mixed → mxV
  | .seed => .inl ()
  | .raise t => .inr (.inl t)
  | .move p q _ kids w => .inr (.inr (p,q,List.ofFn kids,w))
theorem mx_mkview (t) : mxMk (mxView t) = t := by
  cases t with
  | move p q d kids w =>
    simp only [mxView,mxMk]
    congr 1
    · simp
    · apply Function.hfunext (by simp)
      intro a b h
      have : a.1 = b.1 := by
        have e : (List.ofFn kids).length = d := by simp
        exact (Fin.heq_ext_iff e).mp h
      apply heq_of_eq
      simp [List.get_eq_getElem,this]
  | _ => rfl
theorem mx_viewmk (v) : mxView (mxMk v) = v := by
  rcases v with _|_|⟨p,q,l,w⟩
  · rfl
  · rfl
  · simp only [mxView,mxMk,List.ofFn_get]
theorem mx_mk_comp : Computable mxMk := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : mxV => match v with | .inl _ => 0 | .inr (.inl t) => 2*encode t+1 | .inr (.inr p) => 2*Nat.pair (encode p.1) (Nat.pair (encode p.2.1) (Nat.pair (encode p.2.2.1) (encode p.2.2.2)))+2) ?_ fun v _ => ?_
  · rc
  · rcases v with _|_|⟨p,q,k,w⟩
    · rfl
    · rfl
    · show mxCode _ = _
      have e : (List.ofFn fun i : Fin k.length => mxCode (k.get i)) = k.map mxCode := by
        exact ofFn_get_map _ _
      simp only [mxMk,mxCode,e,mx_list]; rfl
theorem mx_view_comp : Computable mxView := inv_comp mx_mk_comp mx_viewmk mx_mkview
@[rcomp] theorem mx_raise : Computable fun p : Mixed => p.raise := mx_mk_comp.comp (by comp : Computable fun p : Mixed => (.inr (.inl p) : mxV))
theorem mx_move : Computable fun p : Mixed × Mixed × List Mixed × List ℕ => Mixed.move p.1 p.2.1 p.2.2.1.length p.2.2.1.get p.2.2.2 :=
  mx_mk_comp.comp (by comp : Computable fun p : Mixed × Mixed × List Mixed × List ℕ => (.inr (.inr p) : mxV))
/-- `move` with the children as a list. -/
def moveL (p q : Mixed) (l : List Mixed) (w : List ℕ) : Mixed := .move p q l.length l.get w
@[rcomp] theorem c_moveL : Computable fun p : Mixed × Mixed × List Mixed × List ℕ => moveL p.1 p.2.1 p.2.2.1 p.2.2.2 := mx_move
theorem moveL_eq (p q d kids w) : Mixed.move p q d kids w = moveL p q (List.ofFn kids) w := (mx_mkview (.move p q d kids w)).symm
def mx_d0 : Mixed → Option Unit
  | .seed => some ()
  | _ => none
def mx_d1 : Mixed → Option Mixed
  | .raise t => some t
  | _ => none
def mx_d2 : Mixed → Option (Mixed × Mixed × List Mixed × List ℕ)
  | .move p q _ kids w => some (p,q,List.ofFn kids,w)
  | _ => none
theorem mx_d0_comp : Computable mx_d0 := ((by comp : Computable fun v : mxV => v.casesOn (fun _ => some ()) fun _ => (none : Option Unit)).comp mx_view_comp).of_eq fun t => by cases t <;> rfl
theorem mx_d1_comp : Computable mx_d1 := ((by comp : Computable fun v : mxV => (v.casesOn (fun _ => none) fun v => v.casesOn some fun _ => none : Option Mixed)).comp mx_view_comp).of_eq fun t => by cases t <;> rfl
theorem mx_d2_comp : Computable mx_d2 := ((by comp : Computable fun v : mxV => (v.casesOn (fun _ => none) fun v => v.casesOn (fun _ => none) some : Option (Mixed × Mixed × List Mixed × List ℕ))).comp mx_view_comp).of_eq fun t => by cases t <;> rfl
theorem mx_d2_eq {t x} (e : mx_d2 t = some x) : t = moveL x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  cases t with
  | move p q d kids w => cases e; exact moveL_eq _ _ _ _ _
  | _ => cases e
@[rcomb] theorem RC.mxCases {t : γ → Mixed} {f0 : γ → σ} {f1 : γ → Mixed → σ} {f2 : γ → Mixed → Mixed → (d : ℕ) → (Fin d → Mixed) → List ℕ → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .seed) R f0) (h1 : RC F (fun p : γ × Mixed => I p.1 ∧ t p.1 = .raise p.2) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F (fun p : γ × (Mixed × Mixed × List Mixed × List ℕ) => I p.1 ∧ t p.1 = moveL p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1)
      fun p => f2 p.1 p.2.1 p.2.2.1 p.2.2.2.1.length p.2.2.2.1.get p.2.2.2.2) :
    RC F I R fun c => Mixed.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  have q2 (c x) (e : mx_d2 (t c) = some x) : t c = moveL x.1 x.2.1 x.2.2.1 x.2.2.2 := mx_d2_eq e
  have q1 (c x) (e : mx_d1 (t c) = some x) : t c = .raise x := by revert e; cases t c <;> simp [mx_d1]
  have q0 (c x) (e : mx_d0 (t c) = some x) : t c = .seed := by revert e; cases t c <;> simp [mx_d0]
  refine RC.stepU (o:=fun c => mx_d0 (t c)) (h.app mx_d0_comp) (h0.mono fun c h => ⟨h.1,q0 _ _ h.2⟩) ?_ fun c _ e => by rw [q0 _ _ e]
  refine RC.step (o:=fun c => mx_d1 (t c)) (f:=f1) ((h.app mx_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,q1 _ _ h.2⟩) ?_ fun c x _ e => by rw [q1 _ _ e]
  refine RC.step (o:=fun c => mx_d2 (t c)) (f:=fun c p => f2 c p.1 p.2.1 p.2.2.1.length p.2.2.1.get p.2.2.2) ((h.app mx_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,q2 _ _ h.2⟩) ?_ fun c x _ e => by rw [q2 _ _ e]; rfl
  exact RC.absurd fun c h => by revert h; cases t c <;> simp [mx_d0,mx_d1,mx_d2]

/-! ### Sizes, for the measures of recursions -/
class Sz (α : Type) where
  tsz : α → ℕ
export Sz (tsz)
def onSz : ONote → ℕ
  | .zero => 1
  | .oadd x0 x1 x2 => onSz x0+onSz x2+1
instance : Sz (ONote) := ⟨onSz⟩
@[simp] theorem onSz_zero : tsz (ONote.zero : ONote) = 1 := rfl
@[simp] theorem onSz_oadd (x0 : ONote) (x1 : ℕ+) (x2 : ONote) : tsz (ONote.oadd x0 x1 x2 : ONote) = tsz x0+tsz x2+1 := rfl
def tmSz : Compose.Tm → ℕ
  | .z => 1
  | .pw x0 x1 => tmSz x0+tmSz x1+1
  | .ep x0 x1 => tmSz x1+1
instance : Sz (Compose.Tm) := ⟨tmSz⟩
@[simp] theorem tmSz_z : tsz (Compose.Tm.z : Compose.Tm) = 1 := rfl
@[simp] theorem tmSz_pw (x0 : Compose.Tm) (x1 : Compose.Tm) : tsz (Compose.Tm.pw x0 x1 : Compose.Tm) = tsz x0+tsz x1+1 := rfl
@[simp] theorem tmSz_ep (x0 : NONote) (x1 : Compose.Tm) : tsz (Compose.Tm.ep x0 x1 : Compose.Tm) = tsz x1+1 := rfl
def teSz : Compose.Te ℕ → ℕ
  | .z => 1
  | .pw x0 x1 => teSz x0+teSz x1+1
  | .ep x0 x1 => teSz x1+1
instance : Sz (Compose.Te ℕ) := ⟨teSz⟩
@[simp] theorem teSz_z : tsz (Compose.Te.z : Compose.Te ℕ) = 1 := rfl
@[simp] theorem teSz_pw (x0 : Compose.Te ℕ) (x1 : Compose.Te ℕ) : tsz (Compose.Te.pw x0 x1 : Compose.Te ℕ) = tsz x0+tsz x1+1 := rfl
@[simp] theorem teSz_ep (x0 : ℕ) (x1 : Compose.Te ℕ) : tsz (Compose.Te.ep x0 x1 : Compose.Te ℕ) = tsz x1+1 := rfl
def scrSz : PointerCover.Stack.Script → ℕ
  | .nil => 1
  | .say x0 => 1
  | .seq x0 x1 => scrSz x0+scrSz x1+1
  | .loop x0 x1 => scrSz x0+scrSz x1+1
instance : Sz (PointerCover.Stack.Script) := ⟨scrSz⟩
@[simp] theorem scrSz_nil : tsz (PointerCover.Stack.Script.nil : PointerCover.Stack.Script) = 1 := rfl
@[simp] theorem scrSz_say (x0 : ℕ) : tsz (PointerCover.Stack.Script.say x0 : PointerCover.Stack.Script) = 1 := rfl
@[simp] theorem scrSz_seq (x0 : PointerCover.Stack.Script) (x1 : PointerCover.Stack.Script) : tsz (PointerCover.Stack.Script.seq x0 x1 : PointerCover.Stack.Script) = tsz x0+tsz x1+1 := rfl
@[simp] theorem scrSz_loop (x0 : PointerCover.Stack.Script) (x1 : PointerCover.Stack.Script) : tsz (PointerCover.Stack.Script.loop x0 x1 : PointerCover.Stack.Script) = tsz x0+tsz x1+1 := rfl
def srcSz : Calc.Src → ℕ
  | .seed => 1
  | .mv x0 x1 => srcSz x0+srcSz x1+1
instance : Sz (Calc.Src) := ⟨srcSz⟩
@[simp] theorem srcSz_seed : tsz (Calc.Src.seed : Calc.Src) = 1 := rfl
@[simp] theorem srcSz_mv (x0 : Calc.Src) (x1 : Calc.Src) : tsz (Calc.Src.mv x0 x1 : Calc.Src) = tsz x0+tsz x1+1 := rfl
mutual
def trSz : Tr → ℕ
  | .leaf x0 x1 => 1
  | .src x0 => 1
  | .stub x0 => trSz x0+1
  | .row x0 x1 x2 x3 => trSz x1+spSz x2+wdSz x3+1
  | .big x0 x1 x2 x3 x4 => trSz x1+trSz x2+spSz x3+wdSz x4+1
def spSz : Sp → ℕ
  | .eps => 1
  | .ins x0 x1 x2 => trSz x1+trSz x2+1
def wdSz : Wd → ℕ
  | .one x0 => spSz x0+1
  | .put x0 x1 => spSz x0+trSz x1+1
  | .sm x0 x1 x2 => spSz x0+1
  | .cat x0 x1 => wdSz x0+wdSz x1+1
  | .cap x0 x1 => spSz x0+wdSz x1+1
  | .inn x0 x1 => spSz x0+wdSz x1+1
  | .ptr x0 x1 x2 => spSz x0+wdSz x1+wdSz x2+1
  | .ovr x0 x1 x2 x3 => spSz x0+wdSz x1+1
  | .nst x0 x1 x2 x3 => spSz x0+wdSz x1+wdSz x2+wdSz x3+1
  | .hi x0 x1 x2 => spSz x0+wdSz x1+1
  | .mk x0 x1 x2 x3 => spSz x0+wdSz x1+1
end
instance : Sz (Tr) := ⟨trSz⟩
instance : Sz (Sp) := ⟨spSz⟩
instance : Sz (Wd) := ⟨wdSz⟩
@[simp] theorem trSz_leaf (x0 : Pat) (x1 : ℕ) : tsz (Tr.leaf x0 x1 : Tr) = 1 := by show trSz _ = _; rw [trSz] <;> rfl
@[simp] theorem trSz_src (x0 : Calc.Src) : tsz (Tr.src x0 : Tr) = 1 := by show trSz _ = _; rw [trSz] <;> rfl
@[simp] theorem trSz_stub (x0 : Tr) : tsz (Tr.stub x0 : Tr) = tsz x0+1 := by show trSz _ = _; rw [trSz] <;> rfl
@[simp] theorem trSz_row (x0 : Op) (x1 : Tr) (x2 : Sp) (x3 : Wd) : tsz (Tr.row x0 x1 x2 x3 : Tr) = tsz x1+tsz x2+tsz x3+1 := by show trSz _ = _; rw [trSz] <;> rfl
@[simp] theorem trSz_big (x0 : Op) (x1 : Tr) (x2 : Tr) (x3 : Sp) (x4 : Wd) : tsz (Tr.big x0 x1 x2 x3 x4 : Tr) = tsz x1+tsz x2+tsz x3+tsz x4+1 := by show trSz _ = _; rw [trSz] <;> rfl
@[simp] theorem spSz_eps : tsz (Sp.eps : Sp) = 1 := by show spSz _ = _; rw [spSz] <;> rfl
@[simp] theorem spSz_ins (x0 : ℕ) (x1 : Tr) (x2 : Tr) : tsz (Sp.ins x0 x1 x2 : Sp) = tsz x1+tsz x2+1 := by show spSz _ = _; rw [spSz] <;> rfl
@[simp] theorem wdSz_one (x0 : Sp) : tsz (Wd.one x0 : Wd) = tsz x0+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_put (x0 : Sp) (x1 : Tr) : tsz (Wd.put x0 x1 : Wd) = tsz x0+tsz x1+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_sm (x0 : Sp) (x1 : Pat) (x2 : ℕ) : tsz (Wd.sm x0 x1 x2 : Wd) = tsz x0+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_cat (x0 : Wd) (x1 : Wd) : tsz (Wd.cat x0 x1 : Wd) = tsz x0+tsz x1+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_cap (x0 : Sp) (x1 : Wd) : tsz (Wd.cap x0 x1 : Wd) = tsz x0+tsz x1+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_inn (x0 : Sp) (x1 : Wd) : tsz (Wd.inn x0 x1 : Wd) = tsz x0+tsz x1+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_ptr (x0 : Sp) (x1 : Wd) (x2 : Wd) : tsz (Wd.ptr x0 x1 x2 : Wd) = tsz x0+tsz x1+tsz x2+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_ovr (x0 : Sp) (x1 : Wd) (x2 : Pat) (x3 : ℕ) : tsz (Wd.ovr x0 x1 x2 x3 : Wd) = tsz x0+tsz x1+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_nst (x0 : Sp) (x1 : Wd) (x2 : Wd) (x3 : Wd) : tsz (Wd.nst x0 x1 x2 x3 : Wd) = tsz x0+tsz x1+tsz x2+tsz x3+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_hi (x0 : Sp) (x1 : Wd) (x2 : ℕ) : tsz (Wd.hi x0 x1 x2 : Wd) = tsz x0+tsz x1+1 := by show wdSz _ = _; rw [wdSz] <;> rfl
@[simp] theorem wdSz_mk (x0 : Sp) (x1 : Wd) (x2 : List Dir) (x3 : ℕ) : tsz (Wd.mk x0 x1 x2 x3 : Wd) = tsz x0+tsz x1+1 := by show wdSz _ = _; rw [wdSz] <;> rfl

mutual
def exSz : Expr → ℕ
  | .seed => 1
  | .move _ p q c => exSz p+exSz q+cnfSz c+1
def cnfSz : List (Option Expr × NONote) → ℕ
  | [] => 1
  | d::c => digSz d+cnfSz c+1
def digSz : Option Expr × NONote → ℕ
  | (o,_) => oexSz o+1
def oexSz : Option Expr → ℕ
  | none => 1
  | some e => exSz e+1
end
instance : Sz Expr := ⟨exSz⟩
instance : Sz (List (Option Expr × NONote)) := ⟨cnfSz⟩
instance : Sz (Option Expr) := ⟨oexSz⟩
instance : Sz (Option Expr × NONote) := ⟨digSz⟩
@[simp] theorem exSz_seed : tsz Expr.seed = 1 := by show exSz _ = _; rw [exSz]
@[simp] theorem exSz_move (s p q) (c : List (Option Expr × NONote)) : tsz (Expr.move s p q c) = tsz p+tsz q+tsz c+1 := by show exSz _ = _; rw [exSz] <;> rfl
@[simp] theorem cnfSz_nil : tsz ([] : List (Option Expr × NONote)) = 1 := by show cnfSz _ = _; rw [cnfSz]
@[simp] theorem cnfSz_cons (d) (c : List (Option Expr × NONote)) : tsz (d::c) = tsz d+tsz c+1 := by show cnfSz _ = _; rw [cnfSz] <;> rfl
@[simp] theorem digSz_mk (o : Option Expr) (f : NONote) : tsz (o,f) = tsz o+1 := by show digSz _ = _; rw [digSz] <;> rfl
@[simp] theorem digSz_eta (d : Option Expr × NONote) : tsz d = tsz d.1+1 := digSz_mk d.1 d.2
@[simp] theorem oexSz_none : tsz (none : Option Expr) = 1 := by show oexSz _ = _; rw [oexSz]
@[simp] theorem oexSz_some (e : Expr) : tsz (some e) = tsz e+1 := by show oexSz _ = _; rw [oexSz] <;> rfl
def mxSz : Mixed → ℕ
  | .seed => 1
  | .raise t => mxSz t+1
  | .move p q d kids _ => mxSz p+mxSz q+(List.ofFn fun i : Fin d => mxSz (kids i)).sum+1
instance : Sz Mixed := ⟨mxSz⟩
@[simp] theorem mxSz_seed : tsz Mixed.seed = 1 := rfl
@[simp] theorem mxSz_raise (t : Mixed) : tsz t.raise = tsz t+1 := rfl
@[simp] theorem mxSz_moveL (p q l w) : tsz (moveL p q l w) = tsz p+tsz q+(l.map tsz).sum+1 := by
  show mxSz p+mxSz q+(List.ofFn fun i : Fin l.length => mxSz (l.get i)).sum+1 = _
  rw [ofFn_get_map]; rfl
theorem mxSz_mem : ∀ {l : List Mixed} {k}, k ∈ l → tsz k ≤ (l.map tsz).sum
  | a::l,k,h => by
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · have := mxSz_mem h; simp only [List.map_cons,List.sum_cons]; omega
instance : Sz Desc := ⟨fun d => match d with | .low _ => 1 | .idx c => tsz c+1⟩
@[simp] theorem descSz_low (f) : tsz (Desc.low f) = 1 := rfl
@[simp] theorem descSz_idx (c : List (Option Expr × NONote)) : tsz (Desc.idx c) = tsz c+1 := rfl
end LogicUnity.CrossRepo.RoadCrossRoot.Comp

import LogicUnity.CrossRepo.RoadCrossRootPureLow
import LogicUnity.CrossRepo.RoadCrossRootTreeEx

/-!
# CROSS-ROOT: marking the rows of a tape

`marks` reads a tape once from left to right. A row gets the mark `none` if it belongs to a step, and `some a`
if it belongs to a letter or a closing of the word that starts at the slot `a`. The state is the list of open starts and the
step that is being read. `Wd.tags` gives the marks from the syntax of a word.
* `Sp.stepM`: every step of the class is read as one step.
* `Wd.marks_eq`, `Wd.tags_unique`: the machine computes `Wd.tags`; readable words with the same rows have the same marks.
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

/-- The first entry of a row that is not one of `0`, `1`, `2`. -/
def tgt (r : Row × ℕ) : Option ℕ := r.1.find? fun x => decide (3 ≤ x)

/-- Drop the open starts above `x`. -/
def popTo (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | a::l => if a ≤ x then a::l else popTo x l

/-- The open starts, last first, and the step that is being read: its start, and whether the last row had the entry `3`. -/
structure St where
  st : List ℕ
  md : Option (ℕ × Bool)
  deriving DecidableEq

/-- The row belongs to the step that is being read. -/
def inStep (md : Option (ℕ × Bool)) (pos : ℕ) (r : Row × ℕ) : Bool := match md with
  | none => false
  | some (a,b) => (r.1.all fun x => decide (x < 3) || decide (a < x)) ||
      (if b = true then decide (r = nodeRow a pos) else r.1.contains 3)

/-- One row. -/
def scanR (S : St) (pos : ℕ) (r : Row × ℕ) : Option ℕ × St :=
  if r = BOGainMultiplication.stub pos then (none,⟨pos::S.st,some (pos,true)⟩) else
  if inStep S.md pos r = true then (none,⟨S.st,S.md.map fun m => (m.1,r.1.contains 3)⟩) else
    let l := match tgt r with
      | none => S.st
      | some x => popTo x S.st
    (some (l.headD 0),⟨l,none⟩)

/-- The marks of the rows from the slot `pos` on, and the last state. -/
def marks : Pat → ℕ → St → List (Option ℕ) × St
  | [], _, S => ([],S)
  | r::U, pos, S =>
    let x := scanR S pos r
    let y := marks U (pos+1) x.2
    (x.1::y.1,y.2)

/-- The marks of a word without `ptr`, `nst`, `hi` at the slot `j`. -/
def Wd.tags : Wd → ℕ → List (Option ℕ)
  | .one s, j => List.replicate (s.step j).length none
  | .put s X, j => List.replicate (s.step j).length none ++ List.replicate X.rows.length (some j)
  | .sm s X _, j => List.replicate (s.step j).length none ++ List.replicate X.length (some j)
  | .cat a b, j => a.tags j ++ b.tags (j+(a.den j).length)
  | .cap _ a, j => a.tags j ++ [some j]
  | .inn _ a, j => a.tags j ++ [some j,some j]
  | .ovr _ a X _, j => a.tags j ++ List.replicate X.length (some j)
  | .mk _ w _ v, j => w.tags j ++ List.replicate (v+1) (some j)
  | _, _ => []

/-! ## The machine -/

theorem marks_append : ∀ (A B : Pat) (pos : ℕ) (S : St), marks (A ++ B) pos S =
    ((marks A pos S).1 ++ (marks B (pos+A.length) (marks A pos S).2).1,
      (marks B (pos+A.length) (marks A pos S).2).2)
  | [], B, pos, S => by simp [marks]
  | r::A, B, pos, S => by
    have e : pos+(r::A).length = pos+1+A.length := by rw [List.length_cons]; omega
    rw [List.cons_append,marks,marks_append A B (pos+1) _,marks,e]
    rfl

theorem marks_len : ∀ (A : Pat) (pos : ℕ) (S : St), (marks A pos S).1.length = A.length
  | [], _, _ => rfl
  | r::A, pos, S => by rw [marks,List.length_cons,List.length_cons,marks_len A]

/-- The rows continue the step that starts at `j`. -/
def Cont (j : ℕ) (A : Pat) (pos : ℕ) : Prop := ∀ st : List ℕ, marks A pos ⟨st,some (j,false)⟩ =
  (List.replicate A.length none,⟨st,some (j,false)⟩)

theorem Cont.nil (j pos : ℕ) : Cont j [] pos := fun _ => rfl

theorem Cont.append {j pos : ℕ} {A B : Pat} (a : Cont j A pos) (b : Cont j B (pos+A.length)) :
    Cont j (A ++ B) pos := by
  intro st
  rw [marks_append,a st]
  dsimp only
  rw [b st,List.length_append,List.replicate_add]

theorem tgt_stub (j : ℕ) : tgt (BOGainMultiplication.stub j) = some 3 := by
  simp [tgt,BOGainMultiplication.stub]

theorem tgt_node {x pos : ℕ} (h : 3 ≤ x) : tgt (nodeRow x pos) = some x := by
  simp [tgt,nodeRow,show x ≠ 0 by omega,h]

theorem node_mem {x pos y : ℕ} (h : 3 ≤ x) : y ∈ (nodeRow x pos).1 ↔ y < 3 ∨ y = x ∨ y = pos ∨ y = pos+1 := by
  simp only [nodeRow,show x ≠ 0 by omega,if_false,List.mem_cons,List.not_mem_nil,or_false]
  omega

/-- A row with the entry `3`, then the row to the start of the step. -/
theorem Cont.pair {j pos : ℕ} (h : 4 < j) (lp : j ≤ pos) {r : Row × ℕ} (m : 3 ∈ r.1) (ne : r ≠ BOGainMultiplication.stub pos) :
    Cont j [r,nodeRow j (pos+1)] pos := by
  intro st
  have t : tgt (nodeRow j (pos+1)) = some j := tgt_node (by omega)
  have ne' : nodeRow j (pos+1) ≠ BOGainMultiplication.stub (pos+1) := by
    intro e; rw [e,tgt_stub] at t; have := Option.some.inj t; omega
  have n3 : (nodeRow j (pos+1)).1.contains 3 = false := by
    rw [Bool.eq_false_iff]; intro c
    have := (node_mem (by omega)).mp (List.contains_iff_mem.mp c); omega
  have m' : r.1.contains 3 = true := List.contains_iff_mem.mpr m
  simp only [marks,scanR,if_neg ne,inStep,m',if_neg ne',Bool.or_true,if_true,Option.map_some,
    decide_true,n3,Bool.false_eq_true,if_false]
  rfl

/-- Every entry of the row is below `3` or above `j`. -/
def LowR (j : ℕ) (r : Row × ℕ) : Prop := ∀ x ∈ r.1, x < 3 ∨ j < x

theorem Cont.low {j : ℕ} (h : 2 < j) : ∀ {A : Pat} {pos : ℕ}, (∀ r ∈ A, LowR j r) → Cont j A pos
  | [], pos, _ => .nil j pos
  | r::A, pos, l => by
    intro st
    have lr := l r List.mem_cons_self
    have n3 : 3 ∉ r.1 := fun m => by rcases lr 3 m with q|q <;> omega
    have ne : r ≠ BOGainMultiplication.stub pos := by rintro rfl; exact n3 (by simp [BOGainMultiplication.stub])
    have i : inStep (some (j,false)) pos r = true := by
      rw [inStep,Bool.or_eq_true]; left
      exact List.all_eq_true.mpr fun x m => by simpa using lr x m
    have c : r.1.contains 3 = false := by
      rw [Bool.eq_false_iff]; exact fun c => n3 (List.contains_iff_mem.mp c)
    rw [marks,scanR,if_neg ne,if_pos i]
    dsimp only [Option.map_some]
    rw [c,Cont.low h (fun r m => l r (List.mem_cons_of_mem _ m)) st]
    rfl

/-- The rows of a block placed above `j`. -/
theorem relabel_low {j p d : ℕ} (hp : j < 3+min p d) (hd : j < 4+d) (V : Pat) :
    ∀ r ∈ relabel p d V, LowR j r := by
  intro r m x hx
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  simp only [jump,sh]
  split_ifs <;> omega

/-- A step of a word at the slot `j`. -/
def StepM (T : ℕ → Pat) : Prop := ∀ ⦃j⦄, 4 < j → ∃ A, T j = [BOGainMultiplication.stub j,nodeRow j (j+1)] ++ A ∧
  Cont j A (j+2)

theorem StepM.marks {T : ℕ → Pat} (h : StepM T) {j : ℕ} (l : 4 < j) (S : St) : marks (T j) j S =
    (List.replicate (T j).length none,⟨j::S.st,some (j,false)⟩) := by
  obtain ⟨A,e,c⟩ := h l
  have t : tgt (nodeRow j (j+1)) = some j := tgt_node (by omega)
  have ne' : nodeRow j (j+1) ≠ BOGainMultiplication.stub (j+1) := by
    intro e; rw [e,tgt_stub] at t; have := Option.some.inj t; omega
  have n3 : (nodeRow j (j+1)).1.contains 3 = false := by
    rw [Bool.eq_false_iff]; intro c
    have := (node_mem (by omega)).mp (List.contains_iff_mem.mp c); omega
  have q : Gen.marks [BOGainMultiplication.stub j,nodeRow j (j+1)] j S = ([none,none],⟨j::S.st,some (j,false)⟩) := by
    simp only [Gen.marks,scanR,if_true,inStep,if_neg ne',Bool.or_true,Option.map_some,
      decide_true,n3]
  rw [e,marks_append,q]
  dsimp only
  rw [show j+[BOGainMultiplication.stub j,nodeRow j (j+1)].length = j+2 from rfl,c]
  rw [List.length_append,List.replicate_add]
  rfl

theorem StepM.add {T : ℕ → Pat} (h : StepM T) {B : ℕ → Pat} (b : ∀ ⦃j⦄, 4 < j → Cont j (B j) (j+(T j).length)) :
    StepM fun j => T j ++ B j := by
  intro j l
  obtain ⟨A,e,c⟩ := h l
  refine ⟨A ++ B j,by dsimp only; rw [e,List.append_assoc],c.append ?_⟩
  have := b l
  rw [e,List.length_append] at this
  rwa [show j+2+A.length = j+([BOGainMultiplication.stub j,nodeRow j (j+1)].length+A.length) by simp; omega]

theorem stepM_eps : StepM epsStep := fun _ _ => ⟨[],rfl,.nil _ _⟩

theorem cont_pairAt {j k : ℕ} (h : 4 < j) (l : j ≤ k) : Cont j (pairAt j k) k :=
  .pair h l (by simp [back]) (by intro e; have := congrArg (fun r => r.1.length) e; simp [back,BOGainMultiplication.stub] at this)

theorem read_ne (j p k : ℕ) : readAt j p k ≠ BOGainMultiplication.stub k := by
  intro e; have := congrArg (fun r => r.1.length) e; simp [readAt,BOGainMultiplication.stub] at this

theorem cont_block {j k : ℕ} (h : 4 < j) (l : j < k) (V : Pat) : Cont j (atBlock V j k) k := by
  unfold atBlock extendBy
  refine (cont_pairAt h l.le).append ?_
  unfold Product.placed
  refine Cont.append (.pair h (by simp [pairAt]; omega) (by simp [readAt]) (read_ne _ _ _)) (.low (by omega) (relabel_low ?_ ?_ V))
  · change j < 3+min (k+2-3) (k+2-4+2); omega
  · change j < 4+(k+2-4+2); omega

theorem StepM.large {T : ℕ → Pat} (h : StepM T) : StepM (largeRows T) := by
  have lt : ∀ {j}, 4 < j → j < j+(T j).length := fun {j} l => by
    obtain ⟨A,e,_⟩ := h l; rw [e]; simp
  have a := h.add (B:=fun j => atBlock [] j (j+(T j).length)) (fun j l => cont_block l (lt l) [])
  have q := a.add (B:=fun j => [readAt j (j+(Product.attach pairAt T j).length)
    (j+(Product.attach (atBlock []) T j).length),nodeRow j (j+(movePosition T j).length)]) (fun j l => by
      have e : j+(movePosition T j).length = j+(Product.attach (atBlock []) T j).length+1 := by
        unfold movePosition; rw [List.length_append]; rfl
      rw [e]
      refine Cont.pair (pos:=j+(Product.attach (atBlock []) T j).length) l (Nat.le_add_right _ _)
        (by simp [readAt]) (read_ne _ _ _))
  intro j l
  obtain ⟨A,e,c⟩ := q l
  refine ⟨A,?_,c⟩
  rw [← e]
  exact List.append_assoc (Product.attach (atBlock []) T j) [_] [_]

theorem stepM_lifted : ∀ i, StepM (lifted epsStep i)
  | 0 => stepM_eps
  | i+1 => by
    unfold lifted
    rw [Function.iterate_succ_apply']
    exact (stepM_lifted i).large

/-- **Every step of the class is read as one step.** -/
theorem Sp.stepM : ∀ s : Sp, StepM s.step
  | .eps => by rw [Sp.step]; exact stepM_eps
  | .ins i p q => by
    rw [Sp.step]
    refine (stepM_lifted i).add (B:=fun j => writeAt (atBlock p.rows) q.rows j (j+(lifted epsStep i j).length)) fun j l => ?_
    have lt : j < j+(lifted epsStep i j).length := by
      obtain ⟨A,e,_⟩ := stepM_lifted i l; rw [e]; simp
    unfold writeAt Product.placed
    refine (cont_block l lt _).append (.low (by omega) (relabel_low ?_ ?_ _))
    all_goals
      have : 4 ≤ (atBlock p.rows j (j+(lifted epsStep i j).length)).length := by
        unfold atBlock extendBy Product.placed; simp [pairAt,arityPair]
      omega

/-! ## Letters and closings -/

/-- A letter is empty or starts with a row to its root. -/
def Headed (X : Pat) : Prop := X = [] ∨ X.head?.bind tgt = some 3

theorem jump_ge (p d x : ℕ) (h : 3 ≤ x) : min (3+min p d) (4+d) ≤ jump p d x := by
  simp only [jump,sh]; split_ifs <;> omega

theorem tgt_map (p d : ℕ) (r : Row × ℕ) : tgt (mapRow (jump p d) r) = (tgt r).map (jump p d) := by
  unfold tgt mapRow
  rw [List.find?_map]
  congr 2
  funext x
  simp only [Function.comp_apply,jump,sh]
  split_ifs <;> simp <;> omega

theorem ne_stub {r : Row × ℕ} {pos : ℕ} (h : tgt r ≠ some 3) : r ≠ BOGainMultiplication.stub pos := by
  rintro rfl; exact h (tgt_stub _)

/-- Rows that come back to the root, or stay inside, after a closed word at `j`. -/
theorem marks_tail {j : ℕ} (hj : 4 < j) (st : List ℕ) : ∀ (A : Pat) (pos : ℕ),
    (∀ r ∈ A, ∀ x, tgt r = some x → j ≤ x) → marks A pos ⟨j::st,none⟩ =
      (List.replicate A.length (some j),⟨j::st,none⟩)
  | [], _, _ => rfl
  | r::A, pos, h => by
    have ne : r ≠ BOGainMultiplication.stub pos := ne_stub fun q => by
      have := h r List.mem_cons_self 3 q; omega
    have s : scanR ⟨j::st,none⟩ pos r = (some j,⟨j::st,none⟩) := by
      unfold scanR
      rw [if_neg ne,if_neg (by simp [inStep])]
      cases q : tgt r with
      | none => rfl
      | some x =>
        have l := h r List.mem_cons_self x q
        simp only [popTo,if_pos l]
        rfl
    rw [marks,s]
    dsimp only
    rw [marks_tail hj st A _ fun r m => h r (List.mem_cons_of_mem _ m)]
    rfl

theorem popTo_app {x j : ℕ} (st : List ℕ) : ∀ (l : List ℕ), (∀ y ∈ l, x < y) → j ≤ x → popTo x (l ++ j::st) = j::st
  | [], _, h => by rw [List.nil_append,popTo,if_pos h]
  | y::l, h, k => by
    rw [List.cons_append,popTo,if_neg (not_le.mpr (h y List.mem_cons_self))]
    exact popTo_app st l (fun y m => h y (List.mem_cons_of_mem _ m)) k

/-- The first row of a closing: it goes to a slot `x` of the word that starts at `j`. -/
theorem scan_close {j x pos : ℕ} (hj : 4 < j) {l st : List ℕ} {md : Option (ℕ × Bool)} {r : Row × ℕ} (hx : tgt r = some x)
    (jx : j ≤ x) (hl : ∀ y ∈ l, x < y) (m3 : 3 ∉ r.1) (mx : x ∈ r.1)
    (hm : ∀ a b, md = some (a,b) → b = false ∧ x ≤ a) :
    scanR ⟨l ++ j::st,md⟩ pos r = (some j,⟨j::st,none⟩) := by
  have i : inStep md pos r = false := by
    cases md with
    | none => rfl
    | some ab =>
      obtain ⟨a,b⟩ := ab
      obtain ⟨rfl,l⟩ := hm a b rfl
      rw [inStep,Bool.or_eq_false_iff]
      refine ⟨?_,?_⟩
      · rw [Bool.eq_false_iff]
        intro h
        have := List.all_eq_true.mp h x mx
        simp only [Bool.or_eq_true,decide_eq_true_eq] at this
        omega
      · rw [if_neg Bool.false_ne_true,Bool.eq_false_iff]
        exact fun h => m3 (List.contains_iff_mem.mp h)
  unfold scanR
  rw [if_neg (ne_stub (by rw [hx]; intro q; have := Option.some.inj q; omega)),if_neg (by simp only [i]; exact Bool.false_ne_true)]
  simp only [hx,popTo_app st l hl jx]
  rfl

/-! ## Words -/

/-- The open starts of a word, last first, without the first one. -/
def Wd.sts : Wd → ℕ → List ℕ
  | .cat a b, j => b.sts (j+(a.den j).length) ++ (j+(a.den j).length)::a.sts j
  | _, _ => []

/-- The step that is being read at the end. -/
def Wd.md : Wd → ℕ → Option (ℕ × Bool)
  | .one _, j => some (j,false)
  | .put _ X, j => if X.rows = [] then some (j,false) else none
  | .sm _ X _, j => if X = [] then some (j,false) else none
  | .cat a b, j => b.md (j+(a.den j).length)
  | _, _ => none

/-- Readable: the letters start with a row to their root, the closings are not empty, the cuts are inside. -/
def Wd.Rd : Wd → Prop
  | .one _ => True
  | .put _ X => Headed X.rows
  | .sm _ X _ => Headed X
  | .cat a b => a.Rd ∧ b.Rd
  | .cap _ a => a.Rd
  | .inn _ a => a.Rd
  | .ovr _ a X _ => (Headed X ∧ X ≠ []) ∧ a.Rd
  | .mk _ w p _ => (w.dS p).isSome = true ∧ w.Rd
  | _ => False

theorem Wd.sts_gt : ∀ (e : Wd) (j : ℕ), ∀ y ∈ e.sts j, j < y
  | .cat a b, j, y, m => by
    have p := a.pos j
    rw [Wd.sts] at m
    rcases List.mem_append.mp m with m|m
    · have := b.sts_gt _ y m; omega
    · rcases List.mem_cons.mp m with rfl|m
      · omega
      · exact a.sts_gt j y m
  | .one _, _, _, m => absurd m List.not_mem_nil
  | .put _ _, _, _, m => absurd m List.not_mem_nil
  | .sm _ _ _, _, _, m => absurd m List.not_mem_nil
  | .cap _ _, _, _, m => absurd m List.not_mem_nil
  | .inn _ _, _, _, m => absurd m List.not_mem_nil
  | .ptr _ _ _, _, _, m => absurd m List.not_mem_nil
  | .ovr _ _ _ _, _, _, m => absurd m List.not_mem_nil
  | .nst _ _ _ _, _, _, m => absurd m List.not_mem_nil
  | .hi _ _ _, _, _, m => absurd m List.not_mem_nil
  | .mk _ _ _ _, _, _, m => absurd m List.not_mem_nil

theorem Wd.md_ge : ∀ (e : Wd) (j : ℕ) {a : ℕ} {b : Bool}, e.md j = some (a,b) → b = false ∧ j ≤ a
  | .cat a b, j, _, _, h => by
    rw [Wd.md] at h
    have := b.md_ge _ h
    exact ⟨this.1,by omega⟩
  | .one _, _, _, _, h => by rw [Wd.md] at h; cases h; exact ⟨rfl,le_rfl⟩
  | .put _ X, _, _, _, h => by rw [Wd.md] at h; split at h <;> cases h; exact ⟨rfl,le_rfl⟩
  | .sm _ X _, _, _, _, h => by rw [Wd.md] at h; split at h <;> cases h; exact ⟨rfl,le_rfl⟩
  | .cap _ _, _, _, _, h => by cases h
  | .inn _ _, _, _, _, h => by cases h
  | .ptr _ _ _, _, _, _, h => by cases h
  | .ovr _ _ _ _, _, _, _, h => by cases h
  | .nst _ _ _ _, _, _, _, h => by cases h
  | .hi _ _ _, _, _, _, h => by cases h
  | .mk _ _ _ _, _, _, _, h => by cases h

theorem Wd.dep_lt : ∀ (e : Wd) (p : List Dir) (o : Bool) (j : ℕ) {d : ℕ}, e.dep p o = some d →
    e.mkpos p j < j+(e.den j).length
  | .cat a b, [], o, j, d, _ => by
    rw [Wd.mkpos,Wd.den,two,List.length_append]; have := b.pos (j+(a.den j).length); omega
  | .cat a b, .l::p, o, j, d, h => by
    rw [Wd.dep] at h
    rw [Wd.mkpos,Wd.den,two,List.length_append]; have := a.dep_lt p o j h; omega
  | .cat a b, .r::p, o, j, d, h => by
    rw [Wd.dep] at h
    rw [Wd.mkpos,Wd.den,two,List.length_append]; have := b.dep_lt p false (j+(a.den j).length) h; omega
  | .cap _ a, .c::p, o, j, d, h => by
    rw [Wd.dep] at h
    obtain ⟨d',h,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.mkpos,Wd.den,capStep,List.length_append]; have := a.dep_lt p true j h; omega
  | .cat _ _, .c::_, _, _, _, h => by simp [Wd.dep] at h
  | .cat _ _, .s::_, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, [], _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .l::_, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .r::_, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .s::_, _, _, _, h => by simp [Wd.dep] at h
  | .one _, _, _, _, _, h => by simp [Wd.dep] at h
  | .put _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .sm _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .inn _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .ptr _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .ovr _ _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .nst _ _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .hi _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .mk _ _ _ _, _, _, _, _, h => by simp [Wd.dep] at h

/-- The cut of a marked word is inside its first closed piece. -/
theorem Wd.cut_lt : ∀ (e : Wd) (p : List Dir) (j : ℕ) {t : ℕ × ℕ}, e.dS p = some t →
    e.mkpos p j < j+(e.den j).length ∧ (∀ y ∈ e.sts j, e.mkpos p j < y) ∧
      ∀ a b, e.md j = some (a,b) → e.mkpos p j ≤ a
  | .cat a b, .l::p, j, t, h => by
    rw [Wd.dS] at h
    obtain ⟨x,y,z⟩ := a.cut_lt p j h
    rw [Wd.mkpos,Wd.den,two,List.length_append,Wd.sts,Wd.md]
    refine ⟨by omega,fun u m => ?_,fun u v m => ?_⟩
    · rcases List.mem_append.mp m with m|m
      · have := b.sts_gt _ u m; omega
      · rcases List.mem_cons.mp m with rfl|m
        · exact x
        · exact y u m
    · have := (b.md_ge _ m).2; omega
  | .cap s a, .c::p, j, t, h => by
    refine ⟨?_,fun _ m => absurd m List.not_mem_nil,fun _ _ m => by cases m⟩
    rw [Wd.mkpos,Wd.den,capStep,List.length_append]
    rcases Wd.dS_cap.mp h with ⟨h,_⟩|h
    · have := a.dep_lt p true j h; omega
    · have := (a.cut_lt p j h).1; omega
  | .mk s w p v, [.s], j, t, h => by
    refine ⟨?_,fun _ m => absurd m List.not_mem_nil,fun _ _ m => by cases m⟩
    rw [Wd.dS] at h
    obtain ⟨u,h,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.mkpos,Wd.mk_den h,List.length_append]
    have := (w.cut_lt p j h).1; omega
  | .cat _ _, [], _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, [], _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, _, h => by simp [Wd.dS] at h
  | .one _, _, _, _, h => by simp [Wd.dS] at h
  | .put _ _, _, _, _, h => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .inn _ _, _, _, _, h => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _, _, h => by simp [Wd.dS] at h

/-- A closing over a word at `j`: its first row goes to `x`, the later rows not below `j`. -/
theorem marks_close {j x : ℕ} (hj : 4 < j) {l st : List ℕ} {md : Option (ℕ × Bool)} {r : Row × ℕ} {A : Pat} {pos : ℕ}
    (hx : tgt r = some x) (jx : j ≤ x) (hl : ∀ y ∈ l, x < y) (m3 : 3 ∉ r.1)
    (hm : ∀ a b, md = some (a,b) → b = false ∧ x ≤ a)
    (ht : ∀ s ∈ A, ∀ y, tgt s = some y → j ≤ y) : marks (r::A) pos ⟨l ++ j::st,md⟩ =
      (List.replicate (A.length+1) (some j),⟨j::st,none⟩) := by
  rw [marks,scan_close hj hx jx hl m3 (List.mem_of_find?_eq_some hx) hm]
  dsimp only
  rw [marks_tail hj st A _ ht]
  rfl

/-- The same for a placed letter. -/
theorem marks_letter {j d : ℕ} (hj : 4 < j) (hd : j-3 ≤ d) {l st : List ℕ} {md : Option (ℕ × Bool)} {X : Pat} {pos : ℕ}
    (h : Headed X) (ne : X ≠ []) (hl : ∀ y ∈ l, j < y) (hm : ∀ a b, md = some (a,b) → b = false ∧ j ≤ a) :
    marks (relabel (j-3) d X) pos ⟨l ++ j::st,md⟩ = (List.replicate X.length (some j),⟨j::st,none⟩) := by
  rcases h with h|h
  · exact absurd h ne
  cases X with
  | nil => exact absurd rfl ne
  | cons r X =>
    have h : tgt r = some 3 := h
    have low : ∀ s ∈ relabel (j-3) d (r::X), ∀ y, tgt s = some y → j ≤ y := by
      intro s m y q
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
      rw [tgt_map] at q
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp q
      have g : 3 ≤ z := by simpa using List.find?_some hz
      have := jump_ge (j-3) d z g
      omega
    have e : jump (j-3) d 3 = j := by simp only [jump,if_true]; omega
    change marks (mapRow _ r :: relabel (j-3) d X) pos _ = _
    rw [marks_close hj (A:=relabel (j-3) d X) (x:=j) (by rw [tgt_map,h]; exact congrArg some e) le_rfl hl ?_ hm
      (fun s m => low s (List.mem_cons_of_mem _ m))]
    · simp [relabel]
    · intro m
      obtain ⟨z,_,q⟩ := List.mem_map.mp m
      simp only [jump,sh] at q
      split_ifs at q <;> omega

theorem marks_rowsTo {j x : ℕ} (hj : 4 < j) (jx : j ≤ x) (v : ℕ) {l st : List ℕ} {md : Option (ℕ × Bool)} {pos : ℕ}
    (hl : ∀ y ∈ l, x < y) (hm : ∀ a b, md = some (a,b) → b = false ∧ x ≤ a) (hp : 3 < pos) :
    marks (rowsTo x pos (v+1)) pos ⟨l ++ j::st,md⟩ = (List.replicate (v+1) (some j),⟨j::st,none⟩) := by
  have len : ∀ (v p : ℕ), (rowsTo x p v).length = v := by
    intro v
    induction v with
    | zero => intro p; rfl
    | succ v ih => intro p; rw [rowsTo,List.length_cons,ih]
  have mem : ∀ (v p : ℕ), ∀ s ∈ rowsTo x p v, tgt s = some x := by
    intro v
    induction v with
    | zero => intro p s m; exact absurd m List.not_mem_nil
    | succ v ih =>
      intro p s m
      rw [rowsTo] at m
      rcases List.mem_cons.mp m with rfl|m
      · exact tgt_node (by omega)
      · exact ih _ s m
  rw [rowsTo,marks_close hj (tgt_node (by omega)) jx hl ?_ hm (fun s m y q => ?_),len]
  · intro m; have := (node_mem (by omega)).mp m; omega
  · rw [mem _ _ s m] at q; have := Option.some.inj q; omega

/-- **The marks of the rows are the marks of the word.** -/
theorem Wd.marks_eq : ∀ (e : Wd) {j : ℕ}, 4 < j → e.Rd → ∀ S : St,
    marks (e.den j) j S = (e.tags j,⟨e.sts j ++ j::S.st,e.md j⟩)
  | .one s, j, hj, _, S => by rw [Wd.den,s.stepM.marks hj]; rfl
  | .put s X, j, hj, h, S => by
    have p := s.pos j
    rw [Wd.Rd] at h
    rw [Wd.den,Product.placed,marks_append,s.stepM.marks hj]
    dsimp only
    by_cases ne : X.rows = []
    · rw [ne,Wd.tags,Wd.md,if_pos ne,ne]; simp [relabel,marks,Wd.sts]
    · have := marks_letter (st:=S.st) (md:=some (j,false)) (l:=[]) (pos:=j+(s.step j).length) (d:=j-4+(s.step j).length)
        hj (by omega) h ne (by simp) (fun a b q => by cases q; exact ⟨rfl,le_rfl⟩)
      rw [List.nil_append] at this
      rw [this,Wd.md,if_neg ne]; rfl
  | .sm s X n, j, hj, h, S => by
    have p := s.pos j
    rw [Wd.Rd] at h
    rw [Wd.den,Product.placed,marks_append,s.stepM.marks hj]
    dsimp only
    by_cases ne : X = []
    · rw [Wd.tags,Wd.md,if_pos ne,ne]; simp [relabel,marks,Wd.sts]
    · have := marks_letter (st:=S.st) (md:=some (j,false)) (l:=[]) (pos:=j+(s.step j).length) (d:=j-4+(s.step j).length)
        hj (by omega) h ne (by simp) (fun a b q => by cases q; exact ⟨rfl,le_rfl⟩)
      rw [List.nil_append] at this
      rw [this,Wd.md,if_neg ne]; rfl
  | .cat a b, j, hj, h, S => by
    rw [Wd.Rd] at h
    rw [Wd.den,two,marks_append,a.marks_eq hj h.1]
    dsimp only
    rw [b.marks_eq (by omega) h.2,Wd.tags,Wd.sts,Wd.md]
    simp
  | .cap s a, j, hj, h, S => by
    rw [Wd.Rd] at h
    have p := a.pos j
    rw [Wd.den,capStep,marks_append,a.marks_eq hj h]
    dsimp only
    rw [marks_close hj (x:=j) (tgt_node (by omega)) le_rfl (a.sts_gt j)
      (fun m => by have := (node_mem (by omega)).mp m; omega) (fun _ _ q => a.md_ge j q) (by simp)]
    rfl
  | .inn s a, j, hj, h, S => by
    rw [Wd.Rd] at h
    have p := a.pos j
    rw [Wd.den,innStep,capStep,List.append_assoc,marks_append,a.marks_eq hj h]
    dsimp only
    rw [List.singleton_append,marks_close hj (x:=j) (tgt_node (by omega)) le_rfl (a.sts_gt j)
      (fun m => by have := (node_mem (by omega)).mp m; omega) (fun _ _ q => a.md_ge j q) (fun r m y q => by
        rw [List.mem_singleton.mp m,tgt_node (by omega)] at q; have := Option.some.inj q; omega)]
    rfl
  | .ovr s a X n, j, hj, h, S => by
    rw [Wd.Rd] at h
    have p := a.pos j
    rw [Wd.den,Product.placed,marks_append,a.marks_eq hj h.2]
    dsimp only
    rw [marks_letter hj (by omega) h.1.1 h.1.2 (a.sts_gt j) (fun _ _ q => a.md_ge j q)]
    rfl
  | .mk s w p v, j, hj, h, S => by
    rw [Wd.Rd] at h
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨_,y,z⟩ := w.cut_lt p j ht
    rw [Wd.mk_den ht,marks_append,w.marks_eq hj h.2]
    dsimp only
    rw [marks_rowsTo hj (w.mkpos_ge p j) v y (fun a b q => ⟨(w.md_ge j q).1,z a b q⟩) (by omega)]
    rfl

/-- **Two readable words with the same rows have the same marks.** -/
theorem Wd.tags_unique {e e' : Wd} {j : ℕ} (hj : 4 < j) (h : e.Rd) (h' : e'.Rd) (r : e.den j = e'.den j) :
    e.tags j = e'.tags j := by
  have a := e.marks_eq hj h ⟨[],none⟩
  rw [r,e'.marks_eq hj h' ⟨[],none⟩] at a
  exact (Prod.mk.inj a).1.symm

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

import LogicUnity.CrossRepo.RoadCrossRootNamesOrdELaw
import LogicUnity.CrossRepo.RoadCrossRootNamesMoreMain
/-!
# CROSS-ROOT: names for the class `OrdE`

`JumpP`: a program computes a name of `ε_(ix x + am k n)` from a name of x ≥ ω and k, n (`ix x`: the least c with `x < ε_c`; `am k n`: `ω^(ω·k+n)`, and 0 for k = n = 0). So `JumpP` for k = n = 0 is: the next epsilon number on names.

* **`ordE_iff`**: `Names OrdE ↔ NamesC ∧ JumpP`.
* `right_ordE`: under both, the program for `OrdE` is right on every tape.

How: words of steps are objects of their own beside the blocks (`Bool × Pat`; a word is given by its rows at place 5), and the "name" of a word is a list of simple steps with names (`SC`), as in `RoadCrossRootNamesOrdELaw`. Each way to build a block or a word has the condition `OpOk`; then `OpOk.cls` applies.
The converse writes the word `wr k n` behind a block of `OrdC` with rank `ω^(log x)`.

`NamesC` is open and is a hypothesis. The file uses results of Gemini where `RoadCrossRootNamesMoreB` does.
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.NOrdE
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open LogicUnity.CrossRepo.RoadCrossRoot.More
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith (total_search lead_program ord3 ord3_computable ord3_spec)
open OutsideFour (Obj In BlkE OrdE cat cap lap lim Lim sp Law.stub Law.mul Law.pow Law.cat Law.cap Law.lap)
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.CtoA (computable_foldl low ex_name eq_of eq_self lt_of ord_lt beq_comp mul_pow_of_namesC block_program om_low namesA_of_namesC)
open scoped Ordinal
set_option autoImplicit false
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {U V W P : Pat} {x y : O} {i j : CutAddr} {k n : ℕ}

/-- **The epsilon steps on names.** -/
def JumpP : Prop := ∃ g : CutAddr × ℕ × ℕ → CutAddr, Computable g ∧ ∀ i x k n, ω ≤ x → Nm i x → Nm (g (i,k,n)) (ε_ (ix x+am k n))

/-! ## Steps with names -/

/-- A tag (0 self-power, 1 product, 2 power, 3 maximum, 4 jump), a name, and the shape of a jump. -/
abbrev SC := ℕ × CutAddr × ℕ × ℕ
/-- `c` is a code of the step. -/
def SN (c : SC) : OS → Prop
  | .self => c.1 = 0
  | .mul y => c.1 = 1 ∧ Nm c.2.1 y
  | .pow y => c.1 = 2 ∧ Nm c.2.1 y
  | .mx y => c.1 = 3 ∧ Nm c.2.1 y
  | .jmp k n => c.1 = 4 ∧ c.2.2 = (k,n)
abbrev SL (l : List SC) (v : List OS) : Prop := List.Forall₂ SN l v

/-- The programs that are used. -/
structure Tools where
  mu : CutAddr × CutAddr → CutAddr
  po : CutAddr × CutAddr → CutAddr
  ju : CutAddr × ℕ × ℕ → CutAddr
  one : CutAddr
  om : CutAddr
  oo : CutAddr
structure Tools.Good (t : Tools) : Prop where
  cmu : Computable t.mu
  cpo : Computable t.po
  cju : Computable t.ju
  hmu : ∀ i j x y, Nm i x → Nm j y → Nm (t.mu (i,j)) (x*y)
  hpo : ∀ i j x y, Nm i x → Nm j y → Nm (t.po (i,j)) (x^y)
  hju : ∀ i x k n, ω ≤ x → Nm i x → Nm (t.ju (i,k,n)) (ε_ (ix x+am k n))
  hone : Nm t.one 1
  hom : Nm t.om ω
  hoo : Nm t.oo (ω^(ω:O))

theorem tools (h : NamesC) (g : JumpP) : ∃ t : Tools, t.Good := by
  obtain ⟨m,p,cm,cp,hm,hp⟩ := mul_pow_of_namesC h
  obtain ⟨j,cj,hj⟩ := g
  obtain ⟨w,hw⟩ := ex_name om_low
  obtain ⟨u,hu⟩ := ex_name (one_lt_omega0.trans om_low)
  exact ⟨⟨m,p,j,u,w,p (w,w)⟩,cm,cp,cj,hm,hp,hj,hu,hw,hp _ _ _ _ hw hw⟩

/-- The larger of two names. -/
def mxN (q : CutAddr × CutAddr) : CutAddr := cond (ord3 q == 0) q.2 q.1
theorem mxN_computable : Computable mxN := Computable.cond (beq_comp ord3_computable 0) .snd .fst
theorem mxN_spec (hi : Nm i x) (hj : Nm j y) : Nm (mxN (i,j)) (max x y) := by
  unfold mxN
  rcases ord3_spec hi hj with ⟨e,l⟩|⟨e,l⟩|⟨e,l⟩
  · rw [e,max_eq_right l.le]; exact hj
  · rw [e,l,max_self]; exact l ▸ hi
  · rw [e,max_eq_left (le_of_lt l)]; exact hi

section Prog
variable (t : Tools)
/-- One step on a name. -/
def stN (q : CutAddr × SC) : CutAddr :=
  cond (q.2.1 == 0) (t.po (q.1,q.1)) <| cond (q.2.1 == 1) (t.mu (q.1,q.2.2.1)) <| cond (q.2.1 == 2) (t.po (q.1,q.2.2.1)) <|
    cond (q.2.1 == 3) (mxN (q.1,q.2.2.1)) (t.ju (q.1,q.2.2.2))
/-- The effect of a word on a name. -/
def evN (q : List SC × CutAddr) : CutAddr := q.1.foldl (fun i c => stN t (i,c)) q.2

variable {t} (T : t.Good)
include T
theorem stN_computable : Computable (stN t) := by
  have g : Computable fun q : CutAddr × SC => q.2.1 := Computable.fst.comp .snd
  have i : Computable fun q : CutAddr × SC => q.1 := .fst
  have j : Computable fun q : CutAddr × SC => q.2.2.1 := Computable.fst.comp (Computable.snd.comp .snd)
  have s : Computable fun q : CutAddr × SC => q.2.2.2 := Computable.snd.comp (Computable.snd.comp .snd)
  exact Computable.cond (beq_comp g 0) (T.cpo.comp (i.pair i)) (Computable.cond (beq_comp g 1) (T.cmu.comp (i.pair j))
    (Computable.cond (beq_comp g 2) (T.cpo.comp (i.pair j)) (Computable.cond (beq_comp g 3) (mxN_computable.comp (i.pair j)) (T.cju.comp (i.pair s)))))
theorem stN_spec {c : SC} {s : OS} (h : SN c s) (l : ω ≤ x) (hi : Nm i x) : Nm (stN t (i,c)) (s.f x) := by
  unfold stN
  cases s with
  | self => rw [show c.1 = 0 from h]; exact T.hpo _ _ _ _ hi hi
  | mul y => rw [h.1]; exact T.hmu _ _ _ _ hi h.2
  | pow y => rw [h.1]; exact T.hpo _ _ _ _ hi h.2
  | mx y => rw [h.1]; exact mxN_spec hi h.2
  | jmp k n => rw [h.1,h.2]; exact T.hju _ _ _ _ l hi
theorem evN_computable : Computable (evN t) :=
  computable_foldl (f:=fun q : List SC × CutAddr => q.1) (g:=fun q => q.2) (h:=fun q => stN t q.2) .fst .snd ((stN_computable T).comp .snd)
theorem evN_spec {l : List SC} {v : List OS} (h : SL l v) : ∀ {i : CutAddr} {x : O}, OkL v → ω ≤ x → Nm i x → Nm (evN t (l,i)) (run v x) := by
  induction h with
  | nil => exact fun _ _ d => d
  | @cons c s l v a _ ih => exact fun {i x} ok o d => ih (i:=stN t (i,c)) ok.tail (o.trans (OS.grow (ok s List.mem_cons_self) o)) (stN_spec T a o d)

/-! ## The closing rows on codes -/

omit T in
theorem computable_foldr {σ : Type} [Primcodable σ] {h : SC × σ → σ} (s : σ) (hh : Computable h) : Computable fun l : List SC => l.foldr (fun c a => h (c,a)) s :=
  (computable_foldl (f:=fun l : List SC => l.reverse) (g:=fun _ => s) (h:=fun q => h (q.2.2,q.2.1)) Primrec.list_reverse.to_comp (Computable.const s)
    (hh.comp ((Computable.snd.comp .snd).pair (Computable.fst.comp .snd)))).of_eq fun l => by rw [List.foldl_reverse]

variable (t) in
/-- The name in a code with tag `g`, and a name of 1 else. -/
def nmAt (g : ℕ) (c : SC) : CutAddr := cond (c.1 == g) c.2.1 t.one
omit T in
theorem nmAt_computable (g : ℕ) : Computable (nmAt t g) := Computable.cond (beq_comp .fst g) (Computable.fst.comp .snd) (Computable.const _)
theorem nm_cm {c : SC} {s : OS} (h : SN c s) : Nm (nmAt t 1 c) (cm s) := by
  unfold nmAt
  cases s with
  | self => rw [show c.1 = 0 from h]; exact T.hone
  | mul y => rw [h.1]; exact h.2
  | _ => rw [h.1]; exact T.hone
theorem nm_cp {c : SC} {s : OS} (h : SN c s) : Nm (nmAt t 2 c) (cp s) := by
  unfold nmAt
  cases s with
  | self => rw [show c.1 = 0 from h]; exact T.hone
  | pow y => rw [h.1]; exact h.2
  | _ => rw [h.1]; exact T.hone
theorem nm_cx {c : SC} {s : OS} (h : SN c s) : Nm (nmAt t 3 c) (cx s) := by
  unfold nmAt
  cases s with
  | self => rw [show c.1 = 0 from h]; exact T.hone
  | mx y => rw [h.1]; exact h.2
  | _ => rw [h.1]; exact T.hone

variable (t) in
def bigN (g : ℕ) (l : List SC) : CutAddr := l.foldr (fun c a => mxN (nmAt t g c,a)) t.one
variable (t) in
def prodN (g : ℕ) (l : List SC) : CutAddr := l.foldr (fun c a => t.mu (nmAt t g c,a)) t.one
omit T in
theorem bigN_computable (g : ℕ) : Computable (bigN t g) :=
  computable_foldr (h:=fun q => mxN (nmAt t g q.1,q.2)) _ (mxN_computable.comp (((nmAt_computable g).comp .fst).pair .snd))
theorem prodN_computable (g : ℕ) : Computable (prodN t g) :=
  computable_foldr (h:=fun q => t.mu (nmAt t g q.1,q.2)) _ (T.cmu.comp (((nmAt_computable g).comp .fst).pair .snd))
theorem bigN_spec {g : ℕ} {co : OS → O} (H : ∀ c s, SN c s → Nm (nmAt t g c) (co s)) {l : List SC} {v : List OS} (h : SL l v) : Nm (bigN t g l) (big (v.map co)) := by
  induction h with
  | nil => exact T.hone
  | cons a _ ih => exact mxN_spec (H _ _ a) ih
theorem prodN_spec {g : ℕ} {co : OS → O} (H : ∀ c s, SN c s → Nm (nmAt t g c) (co s)) {l : List SC} {v : List OS} (h : SL l v) : Nm (prodN t g l) (v.map co).prod := by
  induction h with
  | nil => exact T.hone
  | cons a _ ih => rw [List.map_cons,List.prod_cons]; exact T.hmu _ _ _ _ (H _ _ a) ih

omit T in
theorem lm_computable : Computable fun q : Option (ℕ × ℕ) × Option (ℕ × ℕ) => lm q.1 q.2 := by
  have test : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 < q.2.1 ∨ (q.1.1 = q.2.1 ∧ q.1.2 ≤ q.2.2) := by
    have a : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 := Primrec.fst.comp .fst
    have b : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2 := Primrec.snd.comp .fst
    have c : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 := Primrec.fst.comp .snd
    have d : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2 := Primrec.snd.comp .snd
    exact (Primrec.nat_lt.comp a c).or ((Primrec.eq.comp a c).and (Primrec.nat_le.comp b d))
  have both : Primrec₂ fun (r : (Option (ℕ × ℕ) × Option (ℕ × ℕ)) × (ℕ × ℕ)) (q : ℕ × ℕ) => if r.2.1 < q.1 ∨ (r.2.1 = q.1 ∧ r.2.2 ≤ q.2) then some q else some r.2 :=
    Primrec.ite (test.comp ((Primrec.snd.comp .fst).pair .snd)) (Primrec.option_some.comp .snd) (Primrec.option_some.comp (Primrec.snd.comp .fst))
  have inner : Primrec₂ fun (q : Option (ℕ × ℕ) × Option (ℕ × ℕ)) (p : ℕ × ℕ) =>
      Option.casesOn (motive:=fun _ => Option (ℕ × ℕ)) q.2 (some p) fun s => if p.1 < s.1 ∨ (p.1 = s.1 ∧ p.2 ≤ s.2) then some s else some p :=
    Primrec.option_casesOn (Primrec.snd.comp .fst) (Primrec.option_some.comp .snd) both
  exact (Primrec.option_casesOn .fst .snd inner).to_comp.of_eq fun q => by
    obtain ⟨_|a,_|b⟩ := q <;> rfl

def dgN (c : SC) : Option (ℕ × ℕ) := cond (c.1 == 4) (some c.2.2) none
def degN (l : List SC) : Option (ℕ × ℕ) := l.foldr (fun c a => lm (dgN c) a) none
def anyE (l : List SC) : Bool := l.foldr (fun c a => (c.1 == 0 || c.1 == 4) || a) false
def anyP (l : List SC) : Bool := l.foldr (fun c a => c.1 == 2 || a) false
omit T in
theorem dgN_computable : Computable dgN := Computable.cond (beq_comp .fst 4) (Computable.option_some.comp (Computable.snd.comp .snd)) (Computable.const none)
omit T in
theorem degN_computable : Computable degN := by
  obtain ⟨L,cL,hL⟩ : ∃ L : Option (ℕ × ℕ) × Option (ℕ × ℕ) → Option (ℕ × ℕ), Computable L ∧ ∀ a b, L (a,b) = lm a b := ⟨_,lm_computable,fun _ _ => rfl⟩
  obtain ⟨G,cG,hG⟩ : ∃ G : SC → Option (ℕ × ℕ), Computable G ∧ ∀ c, G c = dgN c := ⟨_,dgN_computable,fun _ => rfl⟩
  have h : Computable fun q : SC × Option (ℕ × ℕ) => L (G q.1,q.2) := cL.comp ((cG.comp .fst).pair .snd)
  exact (computable_foldr none h).of_eq fun l => by unfold degN; simp only [hL,hG]
omit T in
theorem anyE_computable : Computable anyE :=
  computable_foldr (h:=fun q => (q.1.1 == 0 || q.1.1 == 4) || q.2) _ (Primrec.or.to_comp.comp
    (Primrec.or.to_comp.comp (beq_comp (Computable.fst.comp .fst) 0) (beq_comp (Computable.fst.comp .fst) 4)) .snd)
omit T in
theorem anyP_computable : Computable anyP :=
  computable_foldr (h:=fun q => q.1.1 == 2 || q.2) _ (Primrec.or.to_comp.comp (beq_comp (Computable.fst.comp .fst) 2) .snd)
omit T in
theorem deg_spec {l : List SC} {v : List OS} (h : SL l v) : degN l = deg v := by
  induction h with
  | nil => rfl
  | @cons c s l v a _ ih =>
    change lm (dgN c) (degN l) = lm (dg s) (deg v)
    rw [ih]; congr 1
    unfold dgN
    cases s with
    | self => rw [show c.1 = 0 from a]; rfl
    | jmp k n => rw [a.1,a.2]; rfl
    | _ => rw [a.1]; rfl
omit T in
theorem anyE_spec {l : List SC} {v : List OS} (h : SL l v) : anyE l = v.any isE := by
  induction h with
  | nil => rfl
  | @cons c s l v a _ ih =>
    change ((c.1 == 0 || c.1 == 4) || anyE l) = (isE s || v.any isE)
    rw [ih]; congr 1
    cases s with
    | self => rw [show c.1 = 0 from a]; rfl
    | _ => rw [a.1]; rfl
omit T in
theorem anyP_spec {l : List SC} {v : List OS} (h : SL l v) : anyP l = v.any isP := by
  induction h with
  | nil => rfl
  | @cons c s l v a _ ih =>
    change (c.1 == 2 || anyP l) = (isP s || v.any isP)
    rw [ih]; congr 1
    cases s with
    | self => rw [show c.1 = 0 from a]; rfl
    | _ => rw [a.1]; rfl

variable (t) in
def mk (g : ℕ) (i : CutAddr) : SC := (g,i,0,0)
variable (t) in
/-- `clV` on codes. -/
def clN (w : CutAddr) (q : Option (ℕ × ℕ) → ℕ × ℕ) (l : List SC) : List SC :=
  cond (anyE l) [mk 3 (bigN t 3 l),mk 3 (bigN t 1 l),mk 3 (bigN t 2 l),(4,t.one,q (degN l))]
    (cond (anyP l) [mk 3 (bigN t 3 l),mk 3 (bigN t 1 l),mk 2 (t.po (prodN t 2 l,w))] [mk 3 (bigN t 3 l),mk 1 (t.po (prodN t 1 l,w))])
theorem clN_computable (w : CutAddr) {q : Option (ℕ × ℕ) → ℕ × ℕ} (cq : Computable q) : Computable (clN t w q) := by
  have m : ∀ (g : ℕ) {f : List SC → CutAddr}, Computable f → Computable fun l => mk g (f l) := fun g _ c =>
    (Computable.const g).pair (c.pair (Computable.const (0,0)))
  have two : ∀ {a b : List SC → SC}, Computable a → Computable b → Computable fun l => [a l,b l] := fun ca cb =>
    Computable.list_cons.comp ca (Computable.list_cons.comp cb (Computable.const []))
  have p : ∀ g, Computable fun l => t.po (prodN t g l,w) := fun g => T.cpo.comp ((prodN_computable T g).pair (Computable.const w))
  exact Computable.cond anyE_computable
    (Computable.list_cons.comp (m 3 (bigN_computable 3)) (Computable.list_cons.comp (m 3 (bigN_computable 1))
      (two (m 3 (bigN_computable 2)) ((Computable.const 4).pair ((Computable.const t.one).pair (cq.comp degN_computable))))))
    (Computable.cond anyP_computable (Computable.list_cons.comp (m 3 (bigN_computable 3)) (two (m 3 (bigN_computable 1)) (m 2 (p 2))))
      (two (m 3 (bigN_computable 3)) (m 1 (p 1))))
theorem clN_spec {w : CutAddr} {c : O} (hw : Nm w c) (q : Option (ℕ × ℕ) → ℕ × ℕ) {l : List SC} {v : List OS} (h : SL l v) : SL (clN t w q l) (clV c q v) := by
  have b3 := bigN_spec T (fun _ _ => nm_cx T) h
  have b1 := bigN_spec T (fun _ _ => nm_cm T) h
  have b2 := bigN_spec T (fun _ _ => nm_cp T) h
  unfold clN clV
  rw [anyE_spec h,anyP_spec h,deg_spec h]
  cases v.any isE with
  | true => exact .cons ⟨rfl,b3⟩ (.cons ⟨rfl,b1⟩ (.cons ⟨rfl,b2⟩ (.cons ⟨rfl,rfl⟩ .nil)))
  | false =>
    cases v.any isP with
    | true => exact .cons ⟨rfl,b3⟩ (.cons ⟨rfl,b1⟩ (.cons ⟨rfl,T.hpo _ _ _ _ (prodN_spec T (fun _ _ => nm_cp T) h) hw⟩ .nil))
    | false => exact .cons ⟨rfl,b3⟩ (.cons ⟨rfl,T.hpo _ _ _ _ (prodN_spec T (fun _ _ => nm_cm T) h) hw⟩ .nil)
end Prog

theorem nx_computable : Computable nx :=
  ((Primrec.option_casesOn .id (Primrec.const (0,0)) ((Primrec.fst.comp .snd).pair (Primrec.succ.comp (Primrec.snd.comp .snd))).to₂)).to_comp.of_eq fun o => by cases o <;> rfl
theorem lx_computable : Computable lx :=
  ((Primrec.option_casesOn .id (Primrec.const (1,0)) ((Primrec.succ.comp (Primrec.fst.comp .snd)).pair (Primrec.const 0)).to₂)).to_comp.of_eq fun o => by cases o <;> rfl

/-! ## Two forms of the condition `OpOk` -/

section Forms
variable {α β : Type} [Primcodable α] [Primcodable β] {R : α → β → Prop}
theorem ok_none {a0 : α} {b0 : β} (h : R a0 b0) : OpOk R fun a ps => ps = [] ∧ a = a0 := by
  classical
  have e : Computable fun q : ℕ × α => cond (decide (q.2 = a0)) (some ([] : List α)) none :=
    Computable.cond (((Primrec.eq.comp Primrec.snd (Primrec.const a0)).decide.to_comp).of_eq fun q => by congr) (Computable.const _) (Computable.const _)
  refine .of_parts (g:=fun _ => b0) e (Computable.const _) (fun c a ps bs h' _ => ?_) fun a ps d => ⟨0,by simp [d.1,d.2]⟩
  by_cases q : a = a0
  · rw [q]; exact h
  · simp [q] at h'
theorem ok_one {b0 : β} {t : α → Bool} {h : α → α} {g : β → β} (ct : Computable t) (ch : Computable h) (cg : Computable g)
    (s : ∀ p b, t p = true → R p b → R (h p) (g b)) : OpOk R fun a ps => ∃ p, ps = [p] ∧ t p = true ∧ a = h p := by
  classical
  have e : Computable fun q : ℕ × α => (Encodable.decode (α:=α) q.1).bind fun p => cond (t p && decide (q.2 = h p)) (some [p]) none := by
    have eqd : Computable fun q : α × α => decide (q.1 = q.2) := (Primrec.eq.decide.to_comp).of_eq fun q => by congr
    exact Computable.option_bind (Computable.decode.comp .fst) (Computable.cond (Primrec.and.to_comp.comp (ct.comp .snd) (eqd.comp ((Computable.snd.comp .fst).pair (ch.comp .snd))))
      (Computable.option_some.comp (Computable.list_cons.comp .snd (Computable.const []))) (Computable.const none)).to₂
  refine .of_parts (g:=fun q => g ((q.2[0]?).getD b0)) e (cg.comp (Computable.option_getD (Computable.list_getElem?.comp .snd (Computable.const 0)) (Computable.const b0)))
    (fun c a ps bs q k => ?_) fun a ps ⟨p,d,l,q⟩ => ⟨Encodable.encode p,by simp [d,l,q]⟩
  obtain ⟨p,_,q⟩ := Option.bind_eq_some_iff.mp q
  dsimp only at q
  cases u : t p && decide (a = h p) with
  | false => rw [u] at q; cases q
  | true =>
    rw [u] at q; cases q
    obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp u
    cases k with
    | cons r z => cases z; rw [of_decide_eq_true w]; exact s p _ u r
theorem ok_two {b0 : β} {t : α × α → Bool} {h : α × α → α} {g : β × β → β} (ct : Computable t) (ch : Computable h) (cg : Computable g)
    (s : ∀ p p' b b', t (p,p') = true → R p b → R p' b' → R (h (p,p')) (g (b,b'))) : OpOk R fun a ps => ∃ p p', ps = [p,p'] ∧ t (p,p') = true ∧ a = h (p,p') := by
  classical
  have e : Computable fun q : ℕ × α => (Encodable.decode (α:=α × α) q.1).bind fun p => cond (t p && decide (q.2 = h p)) (some [p.1,p.2]) none := by
    have eqd : Computable fun q : α × α => decide (q.1 = q.2) := (Primrec.eq.decide.to_comp).of_eq fun q => by congr
    exact Computable.option_bind (Computable.decode.comp .fst) (Computable.cond (Primrec.and.to_comp.comp (ct.comp .snd) (eqd.comp ((Computable.snd.comp .fst).pair (ch.comp .snd))))
      (Computable.option_some.comp (Computable.list_cons.comp (Computable.fst.comp .snd) (Computable.list_cons.comp (Computable.snd.comp .snd) (Computable.const [])))) (Computable.const none)).to₂
  have at' : ∀ m : ℕ, Computable fun q : α × List β => (q.2[m]?).getD b0 := fun m => Computable.option_getD (Computable.list_getElem?.comp .snd (Computable.const m)) (Computable.const b0)
  refine .of_parts (g:=fun q => g ((q.2[0]?).getD b0,(q.2[1]?).getD b0)) e (cg.comp ((at' 0).pair (at' 1)))
    (fun c a ps bs q k => ?_) fun a ps ⟨p,p',d,l,q⟩ => ⟨Encodable.encode (p,p'),by simp [d,l,q]⟩
  obtain ⟨p,_,q⟩ := Option.bind_eq_some_iff.mp q
  dsimp only at q
  cases u : t p && decide (a = h p) with
  | false => rw [u] at q; cases q
  | true =>
    rw [u] at q; cases q
    obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp u
    cases k with
    | cons r z =>
      cases z with
      | cons r' z => cases z; rw [of_decide_eq_true w]; exact s p.1 p.2 _ _ u r r'
end Forms

/-! ## Blocks and words as objects -/

/-- A block (`true`), or a word given by its rows at place 5 (`false`). -/
abbrev Ob := Bool × Pat
/-- The name in the code of a block. -/
def hd (l : List SC) : CutAddr := ((l[0]?).getD (0,(0,[]),0,0)).2.1
theorem hd_computable : Computable hd :=
  Computable.fst.comp (Computable.snd.comp (Computable.option_getD (Computable.list_getElem?.comp .id (Computable.const 0)) (Computable.const _)))
def nmL (i : CutAddr) : List SC := [(0,i,0,0)]
theorem nmL_computable : Computable nmL := Computable.list_cons.comp ((Computable.const 0).pair (Computable.id.pair (Computable.const (0,0)))) (Computable.const [])
/-- What is right for a word. -/
def WR (Q : Pat) (l : List SC) : Prop := ∃ T F m k v, OutsideFour.Law T F m k ∧ T 5 = Q ∧ SL l v ∧ OkL v ∧ ∀ x, ω ≤ x → F x = run v x
def RO (a : Ob) (l : List SC) : Prop := (a.1 = true ∧ BN a.2 (hd l)) ∨ (a.1 = false ∧ WR a.2 l)
theorem RO.bl {l : List SC} (h : RO (true,U) l) : BN U (hd l) := h.elim (fun h => h.2) fun h => by cases h.1
theorem RO.wo {l : List SC} (h : RO (false,U) l) : WR U l := h.elim (fun h => by cases h.1) fun h => h.2

/-- The rows of a word at a place, from those at place 5. -/
def putR (q : Pat × ℕ) : Pat := liftAt 5 (q.2-5) q.1
theorem putR_computable : Computable putR := by unfold putR; comp
theorem law_put {T : ℕ → Pat} {F : O → O} {m k' : O} (h : OutsideFour.Law T F m k') {j : ℕ} (l : 4 < j) : T j = putR (T 5,j) := by
  have e := h.shift 5 (by omega) 5 (by omega) le_rfl (j-5)
  rw [show 5+(j-5) = j by omega] at e
  exact e.symm

section Ops
variable {t : Tools} (T : t.Good)
include T

def appH (q : Ob × Ob) : Ob := (true,q.1.2++putR (q.2.2,slot q.1.2))
theorem op_app : OpOk RO fun a ps => ∃ p p', ps = [p,p'] ∧ (p.1 && !p'.1 && decide (p.2 ≠ [])) = true ∧ a = appH (p,p') := by
  have ch : Computable appH := by
    have h : Computable fun q : Ob × Ob => q.1.2++putR (q.2.2,slot q.1.2) := by unfold putR; comp
    exact (Computable.const true).pair h
  have ct : Computable fun q : Ob × Ob => q.1.1 && !q.2.1 && decide (q.1.2 ≠ []) := by comp
  refine ok_two (b0:=[]) (t:=fun q => q.1.1 && !q.2.1 && decide (q.1.2 ≠ [])) (g:=fun q => nmL (evN t (q.2,hd q.1))) ct ch
    (nmL_computable.comp ((evN_computable T).comp (Computable.snd.pair (hd_computable.comp .fst)))) ?_
  rintro ⟨a,U⟩ ⟨b,Q⟩ l l' u r r'
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at u
  obtain ⟨⟨rfl,rfl⟩,ne⟩ := u
  obtain ⟨x,bx,nx⟩ := r.bl
  obtain ⟨S,F,m,k,v,law,rfl,sl,ok,e⟩ := r'.wo
  have pos := List.length_pos_iff.mpr ne
  have o := Compose.omega_le bx pos
  refine .inl ⟨rfl,F x,?_,?_⟩
  · have h := law.act bx pos
    rwa [law_put law (slot_gt pos)] at h
  · rw [e x o]; exact evN_spec T sl ok o nx

omit T in
theorem op_back : OpOk RO fun a ps => ∃ v, ps = [v] ∧ (a.1 = true ∧ v.1 = true ∧ OutsideFour.Back a.2 v.2) := by
  have c : Computable fun q : ℕ × Ob => bif q.2.1 then (if Back.preB q.2.2 = true then Back.next5 q.2.2 else none).map (fun W => ((true,W) : Ob)) else none := by
    have h : Computable fun q : ℕ × Ob => if Back.preB q.2.2 = true then Back.next5 q.2.2 else none := by comp
    exact Computable.cond (Computable.fst.comp .snd) (Computable.option_map h ((Computable.const true).pair .snd).to₂) (Computable.const none)
  refine .of_same c (fun _ a v b h r => ?_) fun a v h => ⟨0,?_⟩
  · obtain ⟨a,U⟩ := a
    cases a with
    | false => cases h
    | true =>
      obtain ⟨W,h2,q2⟩ := Option.map_eq_some_iff.mp (show (if Back.preB U = true then Back.next5 U else none).map (fun W => ((true,W) : Ob)) = some v from h)
      by_cases p : Back.preB U = true
      · rw [if_pos p] at h2
        have p := Back.preB_iff.mp p
        have s := Back.next5_iff.mp h2
        subst q2
        obtain ⟨x,b,n⟩ := r.bl
        exact .inl ⟨rfl,x,Count.block_back p.linked p.valid p.stable s.1 s.2 b,n⟩
      · rw [if_neg p] at h2; cases h2
  · obtain ⟨a,U⟩ := a
    obtain ⟨b,W⟩ := v
    obtain ⟨rfl,rfl,h⟩ := h
    dsimp only
    rw [if_pos (Back.preB_iff.mpr ⟨h.linked,h.valid,h.stable⟩),Back.next5_iff.mpr ⟨h.isM,h.step⟩]; rfl

omit T in
theorem op_selfW : OpOk RO fun a ps => ps = [] ∧ a = (false,[stub 5]) :=
  ok_none (b0:=nmL (0,[])) (.inr ⟨rfl,_,_,_,_,[.self],Law.stub,rfl,.cons rfl .nil,fun s m => by rw [List.mem_singleton.mp m]; trivial,fun _ _ => rfl⟩)

omit T in
theorem op_coef {p g : ℕ} (hp : p = 0 ∧ g = 1 ∨ p = 1 ∧ g = 2) :
    OpOk RO fun a ps => ∃ v : Ob, ps = [v] ∧ (v.1 && decide (v.2 ≠ [])) = true ∧ a = (false,relabel p 1 v.2) := by
  have ct : Computable fun v : Ob => v.1 && decide (v.2 ≠ []) := by comp
  have ch : Computable fun v : Ob => ((false,relabel p 1 v.2) : Ob) := by
    have h : Computable fun v : Ob => relabel p 1 v.2 := by comp
    exact (Computable.const false).pair h
  refine ok_one (b0:=[]) (g:=fun l => [mk g (hd l)]) ct ch (Computable.list_cons.comp ((Computable.const g).pair (hd_computable.pair (Computable.const (0,0)))) (Computable.const [])) ?_
  rintro ⟨a,V⟩ l u r
  simp only [Bool.and_eq_true,decide_eq_true_eq] at u
  obtain ⟨rfl,ne⟩ := u
  obtain ⟨y,b,n⟩ := r.bl
  have pos := List.length_pos_iff.mpr ne
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨rfl,_,_,_,_,[.mul y],Law.mul b pos,rfl,.cons ⟨rfl,n⟩ .nil,fun s m => by rw [List.mem_singleton.mp m]; exact (b.large pos).le,fun _ _ => rfl⟩
  · exact .inr ⟨rfl,_,_,_,_,[.pow y],Law.pow b pos,rfl,.cons ⟨rfl,n⟩ .nil,fun s m => by rw [List.mem_singleton.mp m]; exact b.large pos,fun _ _ => rfl⟩

omit T in
theorem op_catW : OpOk RO fun a ps => ∃ p p' : Ob, ps = [p,p'] ∧ (!p.1 && !p'.1) = true ∧ a = (false,p.2++putR (p'.2,5+p.2.length)) := by
  have ct : Computable fun q : Ob × Ob => !q.1.1 && !q.2.1 := by comp
  have ch : Computable fun q : Ob × Ob => ((false,q.1.2++putR (q.2.2,5+q.1.2.length)) : Ob) := by
    have h : Computable fun q : Ob × Ob => q.1.2++putR (q.2.2,5+q.1.2.length) := by unfold putR; comp
    exact (Computable.const false).pair h
  refine ok_two (b0:=[]) (t:=fun q : Ob × Ob => !q.1.1 && !q.2.1) (g:=fun q => q.1++q.2) ct ch (Computable.list_append.comp .fst .snd) ?_
  rintro ⟨a,Q⟩ ⟨b,Q'⟩ l l' u r r'
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at u
  obtain ⟨rfl,rfl⟩ := u
  obtain ⟨S,F,m,k,v,law,rfl,sl,ok,e⟩ := r.wo
  obtain ⟨S',F',m',k',v',law',rfl,sl',ok',e'⟩ := r'.wo
  refine .inr ⟨rfl,_,_,_,_,v++v',law.cat law',?_,List.rel_append sl sl',fun s m => (List.mem_append.mp m).elim (ok s) (ok' s),fun x o => ?_⟩
  · unfold OutsideFour.cat; rw [law_put law' (show 4 < 5+(S 5).length by omega)]
  · change F' (F x) = _
    rw [e x o,e' _ (omega_run ok o)]; unfold run; rw [List.foldl_append]

omit T in
theorem Lim_congr {F G : O → O} (e : ∀ z, ω ≤ z → F z = G z) (g : ∀ z, ω ≤ z → ω ≤ G z) (o : ω ≤ x) : Lim F x = Lim G x := by
  refine iSup_congr fun n => ?_
  have : ∀ n, ∀ z, ω ≤ z → (lim^[n] F) z = (lim^[n] G) z ∧ ω ≤ (lim^[n] G) z := by
    intro n
    induction n with
    | zero => exact fun z l => ⟨e z l,g z l⟩
    | succ n ih =>
      intro z l
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨lim_congr (fun z l => (ih z l).1) (fun z l => (ih z l).2) l,l.trans (le_iter (F:=(lim^[n] G)) 0)⟩
  exact (this n x o).1

def capR (R : Pat) : Pat := R ++ [nodeRow 5 (5+R.length)]
def lapR (R : Pat) : Pat := R ++ [nodeRow 5 (5+R.length)] ++ [nodeRow (5+R.length) (5+R.length+1)]
omit T in
theorem capR_computable : Computable capR := by unfold capR; comp
omit T in
theorem lapR_computable : Computable lapR := by unfold lapR; comp
theorem op_capW : OpOk RO fun a ps => ∃ v : Ob, ps = [v] ∧ (!v.1) = true ∧ a = (false,capR v.2) := by
  refine ok_one (b0:=[]) (t:=fun v : Ob => !v.1) (g:=clN t t.om nx) (Primrec.not.to_comp.comp .fst) ((Computable.const false).pair (capR_computable.comp .snd)) (clN_computable T _ nx_computable) ?_
  rintro ⟨a,Q⟩ l u r
  obtain rfl : a = false := by simpa using u
  obtain ⟨S,F,m,k,v,law,rfl,sl,ok,e⟩ := r.wo
  exact .inr ⟨rfl,_,_,_,_,_,law.cap,rfl,clN_spec T T.hom nx sl,ok_cl ok omega0_ne_zero _,fun x o => (lim_congr e (fun z l => omega_run ok l) o).trans (cap_law ok o)⟩
theorem op_lapW : OpOk RO fun a ps => ∃ v : Ob, ps = [v] ∧ (!v.1) = true ∧ a = (false,lapR v.2) := by
  refine ok_one (b0:=[]) (t:=fun v : Ob => !v.1) (g:=clN t t.oo lx) (Primrec.not.to_comp.comp .fst) ((Computable.const false).pair (lapR_computable.comp .snd)) (clN_computable T _ lx_computable) ?_
  rintro ⟨a,Q⟩ l u r
  obtain rfl : a = false := by simpa using u
  obtain ⟨S,F,m,k,v,law,rfl,sl,ok,e⟩ := r.wo
  exact .inr ⟨rfl,_,_,_,_,_,law.lap,rfl,clN_spec T T.hoo lx sl,ok_cl ok (opow_pos _ omega0_pos).ne' _,fun x o => (Lim_congr e (fun z l => omega_run ok l) o).trans (lap_law ok o)⟩
end Ops

/-! ## The class -/

/-- All ways to build a block or a word of `OrdE`. -/
def DE (a : Ob) (ps : List Ob) : Prop :=
  (ps = [] ∧ (a.1 = true ∧ Wide.BlkA a.2)) ∨
  (∃ p p', ps = [p,p'] ∧ (p.1 && !p'.1 && decide (p.2 ≠ [])) = true ∧ a = appH (p,p')) ∨
  (∃ v, ps = [v] ∧ (a.1 = true ∧ v.1 = true ∧ OutsideFour.Back a.2 v.2)) ∨
  (ps = [] ∧ a = (false,[stub 5])) ∨
  (∃ v : Ob, ps = [v] ∧ (v.1 && decide (v.2 ≠ [])) = true ∧ a = (false,relabel 0 1 v.2)) ∨
  (∃ v : Ob, ps = [v] ∧ (v.1 && decide (v.2 ≠ [])) = true ∧ a = (false,relabel 1 1 v.2)) ∨
  (∃ p p' : Ob, ps = [p,p'] ∧ (!p.1 && !p'.1) = true ∧ a = (false,p.2++putR (p'.2,5+p.2.length))) ∨
  (∃ v : Ob, ps = [v] ∧ (!v.1) = true ∧ a = (false,capR v.2)) ∨
  (∃ v : Ob, ps = [v] ∧ (!v.1) = true ∧ a = (false,lapR v.2))

theorem blkA_re : REPred Wide.BlkA := by
  have h : Computable fun U : Pat => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U := by comp
  refine (pred_of (p:=Wide.BlkA) h fun U => ?_).to_re
  rw [← Wide.blkA_iff,Wide.blkAQ,show Wide.leafAB = fun U => leafCB U || (rdP U).isSome from funext leafAB_plain]
theorem right_blkA (h : NamesC) : Right RO fun a : Ob => a.1 = true ∧ Wide.BlkA a.2 := by
  obtain ⟨f,c,n⟩ := namesA_of_namesC h
  have s : Computable fun U : Pat => stem ++ U := by comp
  have key : Right BN Wide.BlkA := right_of_re blkA_re (c.comp s) fun U k => by
    obtain ⟨x,b,l⟩ := Wide.BlkA.block k
    obtain ⟨i,m,d⟩ := n (stem++U) x (.extra b.root.valid (.inr ⟨U,rfl,k⟩)) b.root.valid b.rank l
    exact ⟨i,m,x,b,d⟩
  obtain ⟨p,cp,s,t⟩ := key
  refine ⟨fun k a => cond a.1 ((p k a.2).map nmL) none,Computable.cond (Computable.fst.comp .snd)
    (Computable.option_map (cp.comp .fst (Computable.snd.comp .snd)) (nmL_computable.comp .snd).to₂) (Computable.const none),fun k a l e => ?_,fun a k => ?_⟩
  · obtain ⟨a,U⟩ := a
    cases a with
    | false => cases e
    | true =>
      obtain ⟨i,e',rfl⟩ := Option.map_eq_some_iff.mp (show (p k U).map nmL = some l from e)
      exact .inl ⟨rfl,s _ _ _ e'⟩
  · obtain ⟨a,U⟩ := a
    obtain ⟨rfl,k⟩ := k
    obtain ⟨n,e⟩ := t U k
    exact ⟨n,by simpa using e⟩

/-- **Blocks and words of the class are well named**, if `NamesC` and `JumpP` hold. -/
theorem right_DE (h : NamesC) (g : JumpP) : Right RO (Cls DE) := by
  obtain ⟨t,T⟩ := tools h g
  exact ((right_blkA h).leaf.or ((op_app T).or (op_back.or (op_selfW.or ((op_coef (g:=1) (.inl ⟨rfl,rfl⟩)).or
    ((op_coef (g:=2) (.inr ⟨rfl,rfl⟩)).or (op_catW.or ((op_capW T).or (op_lapW T))))))))).cls

def obj : Obj → Ob
  | .bl U => (true,U)
  | .wo T => (false,T 5)
theorem one_mem {α : Type} {p : α → Prop} {a : α} (h : p a) : ∀ v ∈ [a], p v := fun _ m => List.mem_singleton.mp m ▸ h
theorem two_mem {α : Type} {p : α → Prop} {a b : α} (h : p a) (k : p b) : ∀ v ∈ [a,b], p v := fun v m => by
  rcases List.mem_cons.mp m with rfl|m
  · exact h
  · exact one_mem k v m
theorem in_cls {o : Obj} (h : In Wide.BlkA o) : Cls DE (obj o) := by
  induction h with
  | leaf h => exact .mk (ps:=[]) (.inl ⟨rfl,rfl,h⟩) fun _ m => by cases m
  | @app U S _ hw l u w =>
    obtain ⟨F,m,k,law,_⟩ := In.good (fun _ h => Wide.BlkA.block h) hw
    refine .mk (ps:=[(true,U),(false,S 5)]) (.inr (.inl ⟨_,_,rfl,by simpa using List.length_pos_iff.mp l,?_⟩)) (two_mem u w)
    change (true,U++S (slot U)) = (true,U++putR (S 5,slot U))
    rw [law_put law (slot_gt l)]
  | @back U W s _ w => exact .mk (ps:=[(true,W)]) (.inr (.inr (.inl ⟨_,rfl,rfl,rfl,s⟩))) (one_mem w)
  | self => exact .mk (ps:=[]) (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) fun _ m => by cases m
  | @mul V _ l v => exact .mk (ps:=[(true,V)]) (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,by simpa using List.length_pos_iff.mp l,rfl⟩))))) (one_mem v)
  | @pow V _ l v => exact .mk (ps:=[(true,V)]) (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,by simpa using List.length_pos_iff.mp l,rfl⟩)))))) (one_mem v)
  | @cat S S' _ hw u w =>
    obtain ⟨F,m,k,law,_⟩ := In.good (fun _ h => Wide.BlkA.block h) hw
    refine .mk (ps:=[(false,S 5),(false,S' 5)]) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,rfl,?_⟩))))))) (two_mem u w)
    change (false,S 5++S' (5+(S 5).length)) = (false,S 5++putR (S' 5,5+(S 5).length))
    rw [law_put law (show 4 < 5+(S 5).length by omega)]
  | @cap S _ u => exact .mk (ps:=[(false,S 5)]) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,rfl,rfl⟩)))))))) (one_mem u)
  | @lap S _ u => exact .mk (ps:=[(false,S 5)]) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,rfl,rfl,rfl⟩)))))))) (one_mem u)

theorem right_blkE (h : NamesC) (g : JumpP) : Right BN BlkE := by
  obtain ⟨p,c,s,t⟩ := right_DE h g
  refine ⟨fun k U => (p k (true,U)).map hd,Computable.option_map (c.comp .fst ((Computable.const true).pair .snd)) (hd_computable.comp .snd).to₂,fun k U i e => ?_,fun U k => ?_⟩
  · obtain ⟨l,e',rfl⟩ := Option.map_eq_some_iff.mp e
    exact (s _ _ _ e').bl
  · obtain ⟨n,e⟩ := t (true,U) (in_cls k)
    exact ⟨n,by simpa using e⟩
/-- **One program names the ranks of all tapes of `OrdE`, and it is never wrong**, if `NamesC` and `JumpP` hold. -/
theorem right_ordE (h : NamesC) (g : JumpP) : Right TN OrdE := right_ordOf (right_blkE h g)

/-! ## The converse -/

theorem total_of_partial {α σ : Type} [Primcodable α] [Primcodable σ] {f : α →. σ} (hf : Partrec f) {t : α → Bool} (ct : Computable t) (d : σ)
    (h : ∀ a, t a = true → (f a).Dom) : ∃ g : α → σ, Computable g ∧ ∀ a, t a = true → g a ∈ f a := by
  classical
  have dom : ∀ a, (cond (t a) (f a) (Part.some d)).Dom := fun a => by
    cases e : t a with
    | false => trivial
    | true => exact h a e
  refine ⟨fun a => (cond (t a) (f a) (Part.some d)).get (dom a),?_,fun a e => ?_⟩
  · exact (Partrec.cond ct hf (Computable.const d).partrec).of_eq_tot fun a => Part.get_mem _
  · have s : ∀ w, w ∈ cond (t a) (f a) (Part.some d) → w ∈ f a := by rw [e]; exact fun _ h => h
    exact s _ (Part.get_mem (dom a))

/-- The rows of a word with the effect of the jump k, n. -/
def wr (q : ℕ × ℕ) : Pat := capR^[q.2] (lapR^[q.1] (capR [stub 5]))
theorem wr_computable : Computable wr := by
  have a : Computable fun q : ℕ × ℕ => lapR^[q.1] (capR [stub 5]) := (iterate_comp lapR_computable).comp ((Computable.const _).pair .fst)
  exact (iterate_comp capR_computable).comp (a.pair .snd)
theorem wr_word (k n : ℕ) : ∃ S F m m', In Wide.BlkA (.wo S) ∧ OutsideFour.Law S F m m' ∧ S 5 = wr (k,n) ∧ ∀ x, ω ≤ x → F x = ε_ (ix x+am k n) := by
  have base : ∃ S F m m', In Wide.BlkA (.wo S) ∧ OutsideFour.Law S F m m' ∧ S 5 = wr (k,0) ∧ ∀ x, ω ≤ x → F x = ε_ (ix x+am k 0) := by
    induction k with
    | zero => exact ⟨_,_,_,_,.cap .self,Law.stub.cap,rfl,fun x o => by rw [am_zero,add_zero]; exact lim_sp o⟩
    | succ k ih =>
      obtain ⟨S,F,m,m',i,law,e,v⟩ := ih
      refine ⟨_,_,_,_,.lap i,law.lap,?_,fun x o => ?_⟩
      · change lapR (S 5) = lapR^[k+1] (capR [stub 5])
        rw [Function.iterate_succ_apply',e]; rfl
      · have ok : OkL [.jmp k 0] := fun s m => by rw [List.mem_singleton.mp m]; trivial
        have hx := one_lt_omega0.le.trans o
        rw [Lim_congr (G:=run [.jmp k 0]) v (fun z l => omega_run ok l) o,lap_law ok o]
        simp [lapV,clV,isE,run,OS.f,Dx,Dm,Dp,big,cx,cm,cp,deg,top,dg,lm,lx,hx]
  induction n with
  | zero => exact base
  | succ n ih =>
    obtain ⟨S,F,m,m',i,law,e,v⟩ := ih
    refine ⟨_,_,_,_,.cap i,law.cap,?_,fun x o => ?_⟩
    · change capR (S 5) = capR^[n+1] _
      rw [Function.iterate_succ_apply',e]; rfl
    · have hx := one_lt_omega0.le.trans o
      rw [lim_formE (D:=1) le_rfl (fun z l => by rw [v z l,max_eq_left (one_lt_omega0.le.trans l)]) o,max_eq_left hx]

theorem ix_top (h : ω ≤ x) : ix (ω^Ordinal.log ω x) = ix x := by
  have x0 : x ≠ 0 := (omega0_pos.trans_le h).ne'
  refine le_antisymm (ix_mono (opow_log_le_self _ x0)) (lt_iff.mp ?_)
  set c := ix (ω^Ordinal.log ω x) with hc
  have l : (ω:O)^Ordinal.log ω x < ε_ c := ix_lt _
  have l2 : (ω:O)^Ordinal.log ω x*ω < ε_ c := OutsideFour.eps_mul_lt l (omega0_lt_epsilon _)
  refine (lt_opow_succ_log_self one_lt_omega0 x).trans_le ?_
  rw [Order.succ_eq_add_one,opow_add,opow_one]; exact l2.le

theorem jump_of_names (h : Names OrdE) : JumpP := by
  have hC : NamesC := h.mono fun _ k => OutsideFour.toE (Wide.OrdC.toA k)
  obtain ⟨f,cf,hf⟩ := h
  obtain ⟨B,cB,hB⟩ := block_program hC
  obtain ⟨L,cL,hL⟩ := lead_program
  obtain ⟨w,hw⟩ := ex_name om_low
  let tp : CutAddr × ℕ × ℕ → Pat := fun q => stem++(B (L q.1)++putR (wr q.2,slot (B (L q.1))))
  have ctp : Computable tp := by
    have h : Computable fun q : Pat × Pat => stem++(q.1++putR (q.2,slot q.1)) := by unfold putR; comp
    exact h.comp ((cB.comp (cL.comp .fst)).pair (wr_computable.comp .snd))
  let t : CutAddr × ℕ × ℕ → Bool := fun q => isName q.1 && !(ord3 (q.1,w) == 0)
  have ct : Computable t := by
    have a : Computable fun i : CutAddr => isName i := by comp
    exact Primrec.and.to_comp.comp (a.comp .fst) (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (Computable.fst.pair (Computable.const w))) 0))
  have key : ∀ i x k n, ω ≤ x → Nm i x → ∃ j ∈ f (tp (i,k,n)), Nm j (ε_ (ix x+am k n)) := by
    intro i x k n o d
    have x0 : x ≠ 0 := (omega0_pos.trans_le o).ne'
    obtain ⟨mU,bU⟩ := hB _ _ (hL i x d x0)
    have big : ω ≤ (ω:O)^Ordinal.log ω x := by
      have := (opow_le_iff_le_log one_lt_omega0 x0).mp (show (ω:O)^(1:O) ≤ x by rwa [opow_one])
      simpa using opow_le_opow_right omega0_pos this
    have pos : 0 < (B (L i)).length := by
      refine List.length_pos_iff.mpr fun e => ?_
      rw [e] at bU
      have := hasRankRaw_unique bU.rank BOPath.Above.Product.unit.rank
      exact absurd (one_lt_omega0.trans_le big) (by rw [this]; exact lt_irrefl _)
    obtain ⟨S,F,m,m',iS,law,e,v⟩ := wr_word k n
    have iU : BlkE (B (L i)) := .leaf (Wide.BlkC.toA mU)
    have iE : BlkE (B (L i)++putR (wr (k,n),slot (B (L i)))) := by
      have q := In.app iU iS pos
      rwa [law_put law (slot_gt pos),e] at q
    have b := law.act bU pos
    rw [law_put law (slot_gt pos),e,v _ big,ix_top o] at b
    obtain ⟨y,b',l⟩ := OutsideFour.BlkE.low iE
    rw [hasRankRaw_unique b'.rank b.rank] at l
    exact hf _ _ (OutsideFour.BlkE.ordE iE) b.root.valid b.rank l
  obtain ⟨g,cg,hg⟩ := total_of_partial (cf.comp ctp) ct w fun q e => by
    obtain ⟨i,k,n⟩ := q
    simp only [t,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at e
    obtain ⟨x,d⟩ := isName_iff.mp e.1
    have o : ω ≤ x := not_lt.mp fun l => e.2 (ord_lt l d hw)
    obtain ⟨j,m,_⟩ := key i x k n o d
    exact Part.dom_iff_mem.mpr ⟨j,m⟩
  refine ⟨g,cg,fun i x k n o d => ?_⟩
  obtain ⟨j,m,q⟩ := key i x k n o d
  have e : t (i,k,n) = true := by
    have : ord3 (i,w) ≠ 0 := fun h => absurd (lt_of h d hw) o.not_gt
    simp [t,isName_iff.mpr ⟨x,d⟩,this]
  rw [Part.mem_unique (hg _ e) m]; exact q

/-- **Names for `OrdE` are names for `OrdC` and the epsilon steps on names.** -/
theorem ordE_iff : Names OrdE ↔ NamesC ∧ JumpP :=
  ⟨fun h => ⟨h.mono fun _ k => OutsideFour.toE (Wide.OrdC.toA k),jump_of_names h⟩,fun h => (right_ordE h.1 h.2).names⟩
end LogicUnity.CrossRepo.RoadCrossRoot.NOrdE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.ordE_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.right_ordE

import LogicUnity.CrossRepo.RoadCrossRootTreeFast

/-!
# CROSS-ROOT: the recursive class contains the earlier trees and every closing over described steps

`Syn.tr`: every described tree of the earlier class has the same rows and description here.
`every_row`: a closed row over any word of described steps, the ε-step included, over a described
base, is a described tree, whatever the size of parts and letters. The row may have an interior
pointer to any cut of the word, and so may the closed rows inside the word.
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
variable {U V X : Pat} {D E : Desc} {i n : ℕ} {o : Op} {c d : Cnf} {u v w : Expr}
variable {k k' : SKey}

theorem absorbS_same (g : KGoodS k) : absorbS D k k c = some c := by
  cases k with
  | none => rfl
  | some k => exact absorb_same g

theorem sameS_refl (g : KGoodS k) : sameS k k = true := by
  cases k with
  | none => rfl
  | some k => exact sameK_refl g

/-! ## The earlier trees -/

def repW (e : Wd) : ℕ → Wd
  | 0 => e
  | m+1 => .cat (repW e m) e

theorem repW_den (e : Wd) : ∀ m, (repW e m).den = many e.den m
  | 0 => rfl
  | m+1 => by rw [repW,Wd.den,repW_den e m]; rfl

theorem repW_inc {e : Wd} (h : e.inc D k = some c) : ∀ m, (repW e m).inc D k = some (repAdd c m)
  | 0 => h
  | m+1 => by rw [repW,Wd.inc,repW_inc h m,Option.bind_some,h]; rfl

theorem repW_fin {e : Wd} (h : e.fin k = true) : ∀ m, (repW e m).fin k = true
  | 0 => h
  | m+1 => by rw [repW,Wd.fin]; exact h

mutual
def Syn.tr : Syn → Tr
  | .leaf U n => .leaf U n
  | .src p => .src p
  | .eps o U e => .row o U.tr .eps (e.wd .eps)
  | .stub U => .stub U.tr
  | .step i o U p q e => .row o U.tr (.ins i p.tr q.tr) (e.wd (.ins i p.tr q.tr))
def Wrd.wd : Wrd → Sp → Wd
  | .one, s => .one s
  | .put X, s => .put s X.tr
  | .sm X n, s => .sm s X n
  | .cat a b, s => .cat (a.wd s) (b.wd s)
  | .rep a m, s => repW (a.wd s) m
  | .cap a, s => .cap s (a.wd s)
end

mutual
theorem Syn.tr_rows : ∀ s : Syn, s.tr.rows = s.rows
  | .leaf _ _ => by rw [Syn.tr,Tr.rows,Syn.rows]
  | .src _ => by rw [Syn.tr,Tr.rows,Syn.rows]
  | .eps o U e => by
    rw [Syn.tr,Tr.rows,Syn.rows,Syn.tr_rows U,Wrd.wd_den e,Sp.step]
  | .stub U => by rw [Syn.tr,Tr.rows,Syn.rows,Syn.tr_rows U]
  | .step i o U p q e => by
    rw [Syn.tr,Tr.rows,Syn.rows,Syn.tr_rows U,Wrd.wd_den e,Sp.step,Syn.tr_rows p,Syn.tr_rows q]
theorem Wrd.wd_den : ∀ (e : Wrd) (s : Sp), (e.wd s).den = e.den s.step
  | .one, s => by rw [Wrd.wd,Wd.den,Wrd.den]
  | .put X, s => by rw [Wrd.wd,Wd.den,Wrd.den,Syn.tr_rows X]
  | .sm X n, s => by rw [Wrd.wd,Wd.den,Wrd.den]
  | .cat a b, s => by rw [Wrd.wd,Wd.den,Wrd.den,Wrd.wd_den a,Wrd.wd_den b]
  | .rep a m, s => by rw [Wrd.wd,repW_den,Wrd.den,Wrd.wd_den a]
  | .cap a, s => by rw [Wrd.wd,Wd.den,Wrd.den,Wrd.wd_den a]
end

theorem Wrd.wd_fin (g : KGoodS k) {s : Sp} (hk : s.key = some k) : ∀ e : Wrd, (e.wd s).fin k = true
  | .one => by rw [Wrd.wd,Wd.fin,key_fin hk,sameS_refl g]
  | .put X => by rw [Wrd.wd,Wd.fin,key_fin hk,sameS_refl g]
  | .sm X n => by rw [Wrd.wd,Wd.fin,key_fin hk,sameS_refl g]
  | .cat a b => by rw [Wrd.wd,Wd.fin]; exact Wrd.wd_fin g hk b
  | .rep a m => by rw [Wrd.wd]; exact repW_fin (Wrd.wd_fin g hk a) m
  | .cap a => by rw [Wrd.wd,Wd.fin,key_fin hk,sameS_refl g]

theorem nonempty_of (e : Wrd) (h : e.inc = some c) : c.isEmpty ≠ true := by
  intro q
  rw [List.isEmpty_iff] at q
  have := (Wrd.spec e h).2.1
  rw [q] at this
  exact absurd this (lt_irrefl _)

mutual
theorem Syn.tr_desc : ∀ (s : Syn) {D : Desc}, s.desc = some D → s.tr.desc = some D
  | .leaf _ _, D, h => by rw [Syn.desc] at h; rw [Syn.tr,Tr.desc]; exact h
  | .src _, D, h => by rw [Syn.desc] at h; rw [Syn.tr,Tr.desc]; exact h
  | .stub U, D, h => by
    rw [Syn.desc] at h
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Syn.tr,Tr.desc,Syn.tr_desc U hE]; rfl
  | .eps o U e, D, h => by
    rw [Syn.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    have hk : Sp.key .eps = some none := by rw [Sp.key]
    have f := Wrd.wd_fin (k:=none) trivial hk e
    rw [Syn.tr,Tr.desc,Syn.tr_desc U hE,Option.bind_some,hk,Option.bind_some,
      Wrd.wd_inc e (k:=none) trivial hk hc,Option.bind_some,if_neg (by rw [f]; simp)]
    unfold finS
    rw [if_neg (nonempty_of e hc)]
    exact h
  | .step i o U p q e, D, h => by
    rw [Syn.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have hk : Sp.key (.ins i p.tr q.tr) = some (some (i,u,v)) := by
      rw [Sp.key,Syn.tr_desc p hp,Syn.tr_desc q hq,Option.bind_some,Option.bind_some,hu,hv]; rfl
    have g := (Sp.jumps _ hk).1
    have f := Wrd.wd_fin g hk e
    rw [Syn.tr,Tr.desc,Syn.tr_desc U hE,Option.bind_some,hk,Option.bind_some,
      Wrd.wd_inc e g hk hc,Option.bind_some,if_neg (by rw [f]; simp)]
    unfold finS
    rw [if_neg (nonempty_of e hc)]
    exact h
theorem Wrd.wd_inc : ∀ (e : Wrd) {s : Sp} {k : SKey} {D : Desc} {c : Cnf}, KGoodS k →
    s.key = some k → e.inc = some c → (e.wd s).inc D k = some c
  | .one, s, k, D, c, g, hk, h => by
    rw [Wrd.inc] at h
    rw [Wrd.wd,Wd.inc,hk,Option.bind_some,absorbS_same g]; exact h
  | .put X, s, k, D, c, g, hk, h => by
    rw [Wrd.inc] at h
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    rw [Wrd.wd,Wd.inc,hk,Option.bind_some,Syn.tr_desc X hx,Option.bind_some,hw,Option.bind_some,
      absorbS_same g]
  | .sm X n, s, k, D, c, g, hk, h => by
    rw [Wrd.inc] at h
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wrd.wd,Wd.inc,hk,Option.bind_some,hf,Option.bind_some,absorbS_same g]
  | .cat a b, s, k, D, c, g, hk, h => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wrd.wd,Wd.inc,Wrd.wd_inc a g hk hx,Option.bind_some,Wrd.wd_inc b g hk hy]; rfl
  | .rep a m, s, k, D, c, g, hk, h => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wrd.wd]; exact repW_inc (Wrd.wd_inc a g hk hx) m
  | .cap a, s, k, D, c, g, hk, h => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wrd.wd,Wd.inc,hk,Option.bind_some,Wrd.wd_inc a g hk hx,Option.bind_some,
      if_neg (nonempty_of a hx),absorbS_same g]
end

/-- **The earlier class is included**, with the same descriptions. -/
theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.GenBase.tree (h : GenBase U) :
    TreeBase U := by
  obtain ⟨s,rfl,h⟩ := h
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  exact ⟨s.tr,s.tr_rows,by rw [s.tr_desc h]; rfl⟩

/-! ## Small steps -/

def SmallS (D : Desc) : SKey → Prop
  | none => True
  | some k => SmallK D k

def fineS : SKey → Cnf → Prop
  | none, _ => True
  | some k, c => fineSumB k.1 c = true

/-- A step with its letter is small: the parts and the letter are at most the base. -/
def SmallAt (D : Desc) (s : Sp) (c : Cnf) : Prop :=
  ∃ k, s.key = some k ∧ SmallS D k ∧ LeadB D c ∧ fineS k c

/-- Every step of the word is small. The marks on closings are not used. -/
def Wd.Small (D : Desc) : Wd → Prop
  | .one s => SmallAt D s [(none,0)]
  | .put s X => ∃ w, X.desc.bind asExpr = some w ∧ SmallAt D s [(some w,0)]
  | .sm s X n => ∃ f, smallG n X = some f ∧ SmallAt D s [(none,f)]
  | .cat a b => a.Small D ∧ b.Small D
  | .cap _ a => a.Small D
  | .inn _ a => a.Small D
  | .ptr _ a b => a.Small D ∧ b.Small D
  | .ovr _ a X n => (∃ f, smallG n X = some f ∧ f ≠ 0) ∧ a.Small D
  | .nst _ a b c => (a.Small D ∧ b.Small D) ∧ c.Small D
  | .hi _ w N => N+2 ≤ w.wide ∧ w.Small D
  | .mk _ w p _ => (w.dS p).isSome = true ∧ w.Small D

def SLt : SKey → SKey → Prop
  | none, some _ => True
  | some a, some b => KLt a b
  | _, none => False

theorem SLt.trans {a b c : SKey} (h : SLt a b) (h' : SLt b c) : SLt a c := by
  cases a <;> cases b <;> cases c <;> first | exact absurd h id | exact absurd h' id | trivial | skip
  exact KLt.trans h h'

theorem slt_total (g : KGoodS k) (g' : KGoodS k') : SLt k k' ∨ k = k' ∨ SLt k' k := by
  cases k with
  | none => cases k' with
    | none => exact .inr (.inl rfl)
    | some _ => exact .inl trivial
  | some k => cases k' with
    | none => exact .inr (.inr trivial)
    | some k' =>
      rcases klt_total g g' with h|h|h
      · exact .inl h
      · exact .inr (.inl (congrArg some h))
      · exact .inr (.inr h)

theorem absorbS_low (g : KGoodS k) (g' : KGoodS k') (s : SmallS D k') (l : LeadB D c)
    (h : SLt k' k) : absorbS D k k' c = some [] := by
  cases k with
  | none => cases k' <;> exact absurd h id
  | some k => cases k' with
    | none =>
      have t : lowLead D k.2.1 k.2.2 c = true := by
        rcases c with _|⟨⟨_|w,e⟩,t⟩
        · rfl
        · rfl
        · exact under_of l
      change (if lowLead D k.2.1 k.2.2 c = true then some [] else none) = _
      rw [if_pos t]
    | some k' => exact absorb_low g g' s l h

structure SmallT (D : Desc) (k : SKey) (c : Cnf) : Prop where
  lead : LeadB D c
  fine : fineS k c
  ne : c.isEmpty ≠ true

theorem SmallT.toC {k : Key} (h : SmallT D (some k) c) : SmallC D k c := ⟨h.lead,h.fine,h.ne⟩

theorem lead_add (h : LeadB D c) (h' : LeadB D d) : LeadB D (cnfAdd c d) := by
  rcases d with _|⟨⟨o,e⟩,t⟩
  · exact h
  rcases c with _|⟨⟨o',e'⟩,t'⟩
  · exact h'
  rw [cnfAdd,cnfAddOnto]
  split
  · exact h'
  · cases o' <;> exact h

theorem ne_add (ne' : d.isEmpty ≠ true) : (cnfAdd c d).isEmpty ≠ true := by
  rcases d with _|⟨⟨o,e⟩,t⟩
  · exact absurd rfl ne'
  rcases c with _|⟨⟨o',e'⟩,t'⟩
  · exact ne'
  rw [cnfAdd,cnfAddOnto]
  split <;> exact Bool.false_ne_true

theorem SmallT.add (h : SmallT D k c) (h' : SmallT D k d) : SmallT D k (cnfAdd c d) := by
  refine ⟨lead_add h.lead h'.lead,?_,ne_add h'.ne⟩
  cases k with
  | none => trivial
  | some k => exact mem_all_add h.fine h'.fine

theorem SmallT.mul (h : SmallT D k c) (f : NONote) : SmallT D k (cnfMulPow c f) := by
  obtain ⟨l,fi,ne⟩ := h
  rcases c with _|⟨⟨o,e⟩,t⟩
  · exact absurd rfl ne
  rw [cnfMulPow]
  split
  · refine ⟨by cases o <;> exact l,?_,Bool.false_ne_true⟩
    cases k with
    | none => trivial
    | some k =>
      have fi : fineSumB k.1 ((o,e)::t) = true := fi
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp fi).1,rfl⟩
  · exact ⟨l,fi,ne⟩

/-- A word together with its largest step, its sum there, and nothing in larger steps. -/
structure Top (D : Desc) (e e' : Wd) (s : Sp) (k : SKey) (c : Cnf) : Prop where
  den : e'.den = e.den
  has : ∀ X, e'.has X = e.has X
  key : s.key = some k
  small : SmallS D k
  inc : e'.inc D k = some c
  sum : SmallT D k c
  low : ∀ k', KGoodS k' → SLt k k' → e'.inc D k' = some []
  shut : e'.shut = e.shut
  one : e.shut = true → e'.fin k = true ∧ opAmt .opn c = some c

theorem opAmt_mul {f : NONote} (h : 0 < f) (c : Cnf) :
    opAmt .opn (cnfMulPow c f) = some (cnfMulPow c f) := by
  refine if_pos (List.all_eq_true.mpr fun d m => ?_)
  rcases d with ⟨_|w,e⟩
  · have q : (0:NONote) < e := pos_mul h c e m
    simpa using q
  · rfl

theorem Top.cat {a b a' b' : Wd} {s s1 : Sp} {k k1 : SKey} {c c1 : Cnf} (t : Top D a a' s k c)
    (t1 : Top D b b' s1 k1 c1) : ∃ s2 k2 c2, Top D (.cat a b) (.cat a' b') s2 k2 c2 ∧
      ∃ x y, a'.inc D k2 = some x ∧ b'.inc D k2 = some y ∧ cnfAdd x y = c2 := by
  have g := (s.jumps t.key).1
  have g1 := (s1.jumps t1.key).1
  have den : Wd.den (.cat a' b') = Wd.den (.cat a b) := by rw [Wd.den,Wd.den,t.den,t1.den]
  have has : ∀ X, Wd.has X (.cat a' b') = Wd.has X (.cat a b) := fun X => by
    rw [Wd.has,Wd.has,t.has,t1.has]
  rcases slt_total g g1 with l|rfl|l
  · refine ⟨s1,k1,c1,⟨den,has,t1.key,t1.small,?_,t1.sum,fun k' g' l' => ?_,rfl,fun q => by cases q⟩,
      _,_,t.low k1 g1 l,t1.inc,add_nil_left _⟩
    · rw [Wd.inc,t.low k1 g1 l,Option.bind_some,t1.inc,Option.map_some,add_nil_left]
    · rw [Wd.inc,t.low k' g' (l.trans l'),Option.bind_some,t1.low k' g' l']; rfl
  · refine ⟨s,k,cnfAdd c c1,⟨den,has,t.key,t.small,?_,t.sum.add t1.sum,fun k' g' l' => ?_,rfl,
      fun q => by cases q⟩,_,_,t.inc,t1.inc,rfl⟩
    · rw [Wd.inc,t.inc,Option.bind_some,t1.inc]; rfl
    · rw [Wd.inc,t.low k' g' l',Option.bind_some,t1.low k' g' l']; rfl
  · refine ⟨s,k,c,⟨den,has,t.key,t.small,?_,t.sum,fun k' g' l' => ?_,rfl,fun q => by cases q⟩,
      _,_,t.inc,t1.low k g l,rfl⟩
    · rw [Wd.inc,t.inc,Option.bind_some,t1.low k g l]; rfl
    · rw [Wd.inc,t.low k' g' l',Option.bind_some,t1.low k' g' (l.trans l')]; rfl

theorem small_pos {f : NONote} (h : f ≠ 0) : 0 < f := by
  change (0:NONote).repr < f.repr
  exact pos_iff_ne_zero.mpr (small_ne_zero h)

theorem tow_ne : towNote ≠ 0 := by decide

mutual
/-- **Every word of small steps has a sum in its largest step.** -/
theorem small_top : ∀ e : Wd, e.Small D → ∃ e' s k c, Top D e e' s k c
  | .one s, h => by
    obtain ⟨k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.one s,s,k,_,rfl,fun _ => rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => by cases q⟩
    · rw [Wd.inc,hk,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,absorbS_low g' g sk l lt]
  | .put s X, h => by
    obtain ⟨w,hw,k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.put s X,s,k,_,rfl,fun _ => rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => by cases q⟩
    · rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_low g' g sk l lt]
  | .sm s X n, h => by
    obtain ⟨t,ht,k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.sm s X n,s,k,_,rfl,fun _ => rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => by cases q⟩
    · rw [Wd.inc,hk,Option.bind_some,ht,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,ht,Option.bind_some,absorbS_low g' g sk l lt]
  | .cap _ a, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h
    have g := (s.jumps t.key).1
    refine ⟨.cap s a',s,k,cnfMulPow c nOne,by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_,rfl,fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],
        opAmt_mul nOne_pos c⟩⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
  | .inn _ a, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h
    have g := (s.jumps t.key).1
    refine ⟨.inn s a',s,k,cnfMulPow c omegaNote,by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_,rfl,fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],
        opAmt_mul omega_pos_note c⟩⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
  | .ovr _ a X n, h => by
    rw [Wd.Small] at h
    obtain ⟨⟨f,hf,f0⟩,h⟩ := h
    obtain ⟨a',s,k,c,t⟩ := small_top a h
    have g := (s.jumps t.key).1
    have ne : ¬ (c.isEmpty = true ∨ f = 0) := not_or.mpr ⟨t.sum.ne,f0⟩
    refine ⟨.ovr s a' X n,s,k,cnfMulPow c f,by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_,rfl,fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],
        opAmt_mul (small_pos f0) c⟩⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,hf,Option.bind_some,if_neg ne,
        absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,hf,Option.bind_some,if_neg ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
  | .cat a b, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2⟩
  | .mk s w p v, h => by
    rw [Wd.Small] at h
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w',s2,k2,c2,t2,hd,hp⟩ := small_same w p hm h.2
    have g := (s2.jumps t2.key).1
    have q : ∀ k', Wd.inc (.mk s2 w' p v) D k' = absorbS D k' k2 (cnfMulPow c2 (rpN m.1 (m.2+v))) := fun k' => by
      rw [Wd.inc,hd,Option.bind_some,t2.key,Option.bind_some,t2.inc,Option.bind_some,if_neg t2.sum.ne]
    refine ⟨.mk s2 w' p v,s2,k2,cnfMulPow c2 (rpN m.1 (m.2+v)),?_,fun X => by simp only [Wd.has]; exact t2.has X,
      t2.key,t2.small,?_,t2.sum.mul _,fun k' g' lt => ?_,rfl,fun _ =>
        ⟨by rw [Wd.fin,key_fin t2.key,sameS_refl g],opAmt_mul (small_pos (rpN_ne m.1 (m.2+v))) c2⟩⟩
    · funext j; rw [Wd.mk_den hd,Wd.mk_den hm,t2.den,hp]
    · rw [q,absorbS_same g]
    · rw [q,absorbS_low g' g t2.small (t2.sum.mul _).lead lt]
  | .hi s w N, h => by
    rw [Wd.Small] at h
    have wd := h.1
    obtain ⟨w',s2,k2,c2,t2,wd',pe,te⟩ := small_spine w (N+1) wd h.2
    have g := (s2.jumps t2.key).1
    have q : ∀ k', Wd.inc (.hi s2 w' N) D k' = absorbS D k' k2 (cnfMulPow c2 (towN N)) := fun k' => by
      rw [Wd.inc,t2.key,Option.bind_some,t2.inc,Option.bind_some,
        if_neg (not_or.mpr ⟨t2.sum.ne,not_not.mpr wd'⟩)]
    refine ⟨.hi s2 w' N,s2,k2,cnfMulPow c2 (towN N),?_,fun X => by simp only [Wd.has]; exact t2.has X,
      t2.key,t2.small,?_,t2.sum.mul _,fun k' g' lt => ?_,rfl,fun _ =>
        ⟨by rw [Wd.fin,key_fin t2.key,sameS_refl g],opAmt_mul (small_pos (towN_ne N)) c2⟩⟩
    · rw [Wd.den,Wd.den,if_pos wd,if_pos wd',te,highS_congr fun j l => pe j l]
    · rw [q,absorbS_same g]
    · rw [q,absorbS_low g' g t2.small (t2.sum.mul _).lead lt]
  | .nst _ a b d, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.1.2
    obtain ⟨d',s3,k3,c3,t3⟩ := small_top d h.2
    obtain ⟨s4,k4,c4,t4,_⟩ := t.cat t1
    obtain ⟨s2,k2,c2,t2,x,y,hx,hy,e⟩ := t4.cat t3
    rw [Wd.inc] at hx
    obtain ⟨u,hu,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hx
    have g := (s2.jumps t2.key).1
    have q : ∀ k', Wd.inc (.nst s2 a' b' d') D k' = absorbS D k' k2 (cnfMulPow c2 towNote) := fun k' => by
      rw [Wd.inc,t2.key,Option.bind_some,hu,Option.bind_some,hv,Option.bind_some,hy,Option.bind_some,e,
        if_neg t2.sum.ne]
    refine ⟨.nst s2 a' b' d',s2,k2,cnfMulPow c2 towNote,by rw [Wd.den,Wd.den,t.den,t1.den,t3.den],t2.has,
      t2.key,t2.small,?_,t2.sum.mul _,fun k' g' lt => ?_,rfl,fun _ =>
        ⟨by rw [Wd.fin,key_fin t2.key,sameS_refl g],opAmt_mul (small_pos tow_ne) c2⟩⟩
    · rw [q,absorbS_same g]
    · rw [q,absorbS_low g' g t2.small (t2.sum.mul _).lead lt]
  | .ptr _ a b, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,x,y,hx,hy,e⟩ := t.cat t1
    have g := (s2.jumps t2.key).1
    refine ⟨.ptr s2 a' b',s2,k2,cnfMulPow c2 omegaNote,by rw [Wd.den,Wd.den,t.den,t1.den],t2.has,
      t2.key,t2.small,?_,t2.sum.mul _,fun k' g' lt => ?_,rfl,fun _ =>
        ⟨by rw [Wd.fin,key_fin t2.key,sameS_refl g],opAmt_mul omega_pos_note c2⟩⟩
    · rw [Wd.inc,t2.key,Option.bind_some,hx,Option.bind_some,hy,Option.bind_some,e,
        if_neg t2.sum.ne,absorbS_same g]
    · rw [Wd.inc,t2.key,Option.bind_some,hx,Option.bind_some,hy,Option.bind_some,e,
        if_neg t2.sum.ne,absorbS_low g' g t2.small (t2.sum.mul _).lead lt]

theorem small_same : ∀ (e : Wd) (p : List Dir) {t : ℕ × ℕ}, e.dS p = some t → e.Small D →
    ∃ e' s k c, Top D e e' s k c ∧ e'.dS p = some t ∧ ∀ j, e'.mkpos p j = e.mkpos p j
  | .cat a b, .l::p, t, hm, h => by
    rw [Wd.Small] at h
    rw [Wd.dS] at hm
    obtain ⟨a',s,k,c,t,hd,hp⟩ := small_same a p hm h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dS]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
  | .cap s0 a, .c::p, u, hm, h => by
    rw [Wd.Small] at h
    have r : ∃ a' s k c, Top D a a' s k c ∧ (∀ s, (Wd.cap s a').dS (.c::p) = some u) ∧
        ∀ j, a'.mkpos p j = a.mkpos p j := by
      rcases Wd.dS_cap.mp hm with ⟨hm,z⟩|hm
      · obtain ⟨a',s,k,c,t,hd,hp⟩ := small_mark a p (some true) hm h
        exact ⟨a',s,k,c,t,fun _ => Wd.dS_cap.mpr (.inl ⟨hd,z⟩),hp⟩
      · obtain ⟨a',s,k,c,t,hd,hp⟩ := small_same a p hm h
        exact ⟨a',s,k,c,t,fun _ => Wd.dS_cap.mpr (.inr hd),hp⟩
    obtain ⟨a',s,k,c,t,hd,hp⟩ := r
    have g := (s.jumps t.key).1
    refine ⟨.cap s a',s,k,cnfMulPow c nOne,⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_,rfl,fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],
        opAmt_mul nOne_pos c⟩⟩,hd s,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
  | .mk s w p v, [.s], u, hq, h => by
    rw [Wd.Small] at h
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w',s2,k2,c2,t2,hd,hp⟩ := small_same w p hm h.2
    have g := (s2.jumps t2.key).1
    have q : ∀ k', Wd.inc (.mk s2 w' p v) D k' = absorbS D k' k2 (cnfMulPow c2 (rpN m.1 (m.2+v))) := fun k' => by
      rw [Wd.inc,hd,Option.bind_some,t2.key,Option.bind_some,t2.inc,Option.bind_some,if_neg t2.sum.ne]
    refine ⟨.mk s2 w' p v,s2,k2,cnfMulPow c2 (rpN m.1 (m.2+v)),⟨?_,fun X => by simp only [Wd.has]; exact t2.has X,
      t2.key,t2.small,?_,t2.sum.mul _,fun k' g' lt => ?_,rfl,fun _ =>
        ⟨by rw [Wd.fin,key_fin t2.key,sameS_refl g],opAmt_mul (small_pos (rpN_ne m.1 (m.2+v))) c2⟩⟩,by
        rw [Wd.dS,hd]; rw [Wd.dS,hm] at hq; exact hq,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
    · funext j; rw [Wd.mk_den hd,Wd.mk_den hm,t2.den,hp]
    · rw [q,absorbS_same g]
    · rw [q,absorbS_low g' g t2.small (t2.sum.mul _).lead lt]
  | .one _, _, _, h, _ => by simp [Wd.dS] at h
  | .put _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .inn _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, [], _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, [], _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _, h, _ => by simp [Wd.dS] at h
theorem small_mark : ∀ (e : Wd) (p : List Dir) (o : Option Bool) {m : ℕ}, e.dG p o = some m → e.Small D →
    ∃ e' s k c, Top D e e' s k c ∧ e'.dG p o = some m ∧ ∀ j, e'.mkpos p j = e.mkpos p j
  | .cat a b, [], o, m, hm, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    refine ⟨_,s2,k2,c2,t2,?_,fun j => by rw [Wd.mkpos,Wd.mkpos,t.den]⟩
    cases o with
    | none => simp [Wd.dG,Wd.depT] at hm
    | some o => rw [Wd.dG,Wd.dep] at hm ⊢; exact hm
  | .cat a b, .l::p, o, m, hm, h => by
    rw [Wd.Small] at h
    rw [Wd.dG_l] at hm
    obtain ⟨a',s,k,c,t,hd,hp⟩ := small_mark a p o hm h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dG_l]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
  | .cat a b, .r::p, o, m, hm, h => by
    rw [Wd.Small] at h
    cases o with
    | none => simp [Wd.dG,Wd.depT] at hm
    | some o =>
    rw [Wd.dG_r] at hm
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1,hd,hp⟩ := small_mark b p (some false) hm h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dG_r]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp,t.den]⟩
  | .cap s0 a, .c::p, o, m, hm, h => by
    rw [Wd.Small] at h
    obtain ⟨d',ed,hm⟩ := (Wd.dG_c s0 a p o).mp hm
    obtain ⟨a',s,k,c,t,hd,hp⟩ := small_mark a p (some true) hm h
    have g := (s.jumps t.key).1
    refine ⟨.cap s a',s,k,cnfMulPow c nOne,⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_,rfl,fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],
        opAmt_mul nOne_pos c⟩⟩,(Wd.dG_c s a' p o).mpr ⟨d',ed,hd⟩,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
  | .cat _ _, .c::_, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cat _ _, .s::_, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, [], o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .l::_, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .r::_, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .s::_, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .one _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .put _ _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .sm _ _ _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .inn _ _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .ptr _ _ _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .ovr _ _ _ _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .nst _ _ _ _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .hi _ _ _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .mk _ _ _ _, _, o, _, h, _ => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
theorem small_spine : ∀ (e : Wd) (m : ℕ), m+1 ≤ e.wide → e.Small D → ∃ e' s k c, Top D e e' s k c ∧
    m+1 ≤ e'.wide ∧ (∀ j, j ≤ m → e'.parts j = e.parts j) ∧ e'.tl m = e.tl m
  | .cat a b, 0, _, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    refine ⟨_,s2,k2,c2,t2,Nat.succ_le_succ (Nat.zero_le _),fun j l => ?_,by rw [Wd.tl,Wd.tl,t1.den]⟩
    obtain rfl := Nat.le_zero.mp l
    rw [Wd.parts,Wd.parts,t.den]
  | .cat a b, m+1, w, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1,w1,p1,e1⟩ := small_spine b m (Nat.succ_le_succ_iff.mp w) h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    refine ⟨_,s2,k2,c2,t2,Nat.succ_le_succ w1,fun j l => ?_,by rw [Wd.tl,Wd.tl,e1]⟩
    cases j with
    | zero => rw [Wd.parts,Wd.parts,t.den]
    | succ j => rw [Wd.parts,Wd.parts,p1 j (Nat.succ_le_succ_iff.mp l)]
  | .one _, _, w, _ => absurd w (by simp [Wd.wide])
  | .put _ _, _, w, _ => absurd w (by simp [Wd.wide])
  | .sm _ _ _, _, w, _ => absurd w (by simp [Wd.wide])
  | .cap _ _, _, w, _ => absurd w (by simp [Wd.wide])
  | .inn _ _, _, w, _ => absurd w (by simp [Wd.wide])
  | .ptr _ _ _, _, w, _ => absurd w (by simp [Wd.wide])
  | .ovr _ _ _ _, _, w, _ => absurd w (by simp [Wd.wide])
  | .nst _ _ _ _, _, w, _ => absurd w (by simp [Wd.wide])
  | .hi _ _ _, _, w, _ => absurd w (by simp [Wd.wide])
  | .mk _ _ _ _, _, w, _ => absurd w (by simp [Wd.wide])
end

/-! ## Any word of described steps -/

/-- The rows over a word with a sum in its largest step, over the base `N`. -/
theorem fin_some {k : SKey} (sk : SmallS D k) (t : SmallT D k c)
    (ho : o ≠ .opn ∨ opAmt .opn c = some c) :
    (finS o k D c).isSome = true := by
  unfold finS
  rw [if_neg t.ne]
  cases k with
  | none =>
    cases o with
    | opn => rw [ho.resolve_left fun q => q rfl]; rfl
    | cls => rfl
    | inn => rfl
  | some k =>
    have sk : SmallK D k := sk
    have fin : ∀ f, (fineB k.1 k.2.1 && fineB k.1 k.2.2 && fineSumB k.1 (cnfMulPow c f)) = true :=
      fun f => by rw [sk.finePos,sk.fineCoef,show fineSumB k.1 _ = true from (t.mul f).fine]; rfl
    change (finish o k.1 k.2.1 k.2.2 D c).isSome = true
    rw [finish]
    cases o with
    | opn =>
      have f0 : (fineB k.1 k.2.1 && fineB k.1 k.2.2 && fineSumB k.1 c) = true := by
        rw [sk.finePos,sk.fineCoef,show fineSumB k.1 c = true from t.fine]; rfl
      rw [ho.resolve_left fun q => q rfl,Option.bind_some,if_pos f0]; rfl
    | cls => rw [opAmt,Option.bind_some,if_pos (fin _)]; rfl
    | inn => rw [opAmt,Option.bind_some,if_pos (fin _)]; rfl

/-- A step with its letter is described: its parts are expression values fine at its stage, and
so is the letter. No size is asked for. -/
def FineAt (s : Sp) (c : Cnf) : Prop := ∃ k, s.key = some k ∧ fineS k c ∧ match k with
  | none => True
  | some k => fineB k.1 k.2.1 = true ∧ fineB k.1 k.2.2 = true

/-- Every step of the word is described. The marks on closings are not used. -/
def Wd.FineW : Wd → Prop
  | .one s => FineAt s [(none,0)]
  | .put s X => ∃ w, X.desc.bind asExpr = some w ∧ FineAt s [(some w,0)]
  | .sm s X n => ∃ f, smallG n X = some f ∧ FineAt s [(none,f)]
  | .cat a b => a.FineW ∧ b.FineW
  | .cap _ a => a.FineW
  | .inn _ a => a.FineW
  | .ptr _ a b => a.FineW ∧ b.FineW
  | .ovr _ a X n => (∃ f, smallG n X = some f ∧ f ≠ 0) ∧ a.FineW
  | .nst _ a b c => (a.FineW ∧ b.FineW) ∧ c.FineW
  | .hi _ w N => N+2 ≤ w.wide ∧ w.FineW
  | .mk _ w p _ => (w.dS p).isSome = true ∧ w.FineW

/-- `D` is at least every part and letter in the list. -/
def Bounds (D : Desc) (l : List Tr) : Prop := ∀ X ∈ l, ∀ w, X.desc.bind asExpr = some w → LeB D w

theorem FineAt.small {s : Sp} (h : FineAt s c) (b : Bounds D s.trees) (l : LeadB D c) :
    SmallAt D s c := by
  obtain ⟨k,hk,f,q⟩ := h
  refine ⟨k,hk,?_,l,f⟩
  cases k with
  | none => trivial
  | some k =>
    cases s with
    | eps => rw [Sp.key] at hk; cases hk
    | ins i P Q =>
      rw [Sp.key] at hk
      obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨v,hv,hk⟩ := Option.map_eq_some_iff.mp hk
      obtain rfl := Option.some.inj hk
      exact ⟨b P List.mem_cons_self u hu,b Q (List.mem_cons_of_mem _ (List.mem_singleton_self _)) v hv,
        q.1,q.2⟩

theorem fine_small : ∀ e : Wd, e.FineW → Bounds D e.trees → e.Small D
  | .one _, h, b => h.small b trivial
  | .put _ X, ⟨w,hw,h⟩, b =>
    ⟨w,hw,h.small (fun Y m => b Y (List.mem_cons_of_mem _ m)) (b X List.mem_cons_self w hw)⟩
  | .sm _ _ _, ⟨f,hf,h⟩, b => ⟨f,hf,h.small b trivial⟩
  | .cat x y, h, b => ⟨fine_small x h.1 fun X m => b X (List.mem_append_left _ m),
      fine_small y h.2 fun X m => b X (List.mem_append_right _ m)⟩
  | .cap _ x, h, b => fine_small x h b
  | .inn _ x, h, b => fine_small x h b
  | .ovr _ x _ _, h, b => ⟨h.1,fine_small x h.2 b⟩
  | .mk _ w _ _, h, b => by rw [Wd.Small]; exact ⟨h.1,fine_small w h.2 b⟩
  | .hi _ w _, h, b => by rw [Wd.Small]; exact ⟨h.1,fine_small w h.2 b⟩
  | .nst _ x y w, h, b => ⟨⟨fine_small x h.1.1 fun X m => b X (List.mem_append_left _
      (List.mem_append_left _ m)),fine_small y h.1.2 fun X m => b X (List.mem_append_left _
      (List.mem_append_right _ m))⟩,fine_small w h.2 fun X m => b X (List.mem_append_right _ m)⟩
  | .ptr _ x y, h, b => ⟨fine_small x h.1 fun X m => b X (List.mem_append_left _ m),
      fine_small y h.2 fun X m => b X (List.mem_append_right _ m)⟩

theorem leB_iff (ok : D.Ok) (g : GoodE w) : LeB D w ↔ w.val εF ≤ D.rank := by
  have q := cmpG_spec (pureD_ok g) ok
  rw [pureD_rank] at q
  unfold LeB
  cases e : cmpG (pureD w) D with
  | lt => rw [e] at q; exact ⟨fun _ => (show w.val εF < D.rank from q).le,fun _ => rfl⟩
  | eq => rw [e] at q; exact ⟨fun _ => (show w.val εF = D.rank from q).le,fun _ => rfl⟩
  | gt => rw [e] at q; exact ⟨(fun h => by cases h),fun h => absurd (show D.rank < w.val εF from q)
      (not_lt.mpr h)⟩

/-- The largest of a base and finitely many parts. -/
theorem max_exists (ok : D.Ok) : ∀ l : List Tr, ∃ N : Desc, N.Ok ∧ D.rank ≤ N.rank ∧ Bounds N l ∧
    (N = D ∨ ∃ X ∈ l, ∃ w, X.desc.bind asExpr = some w ∧ N = pureD w)
  | [] => ⟨D,ok,le_rfl,fun _ m => absurd m List.not_mem_nil,.inl rfl⟩
  | X::l => by
    obtain ⟨N,okN,le,b,q⟩ := max_exists ok l
    have q' : N = D ∨ ∃ Y ∈ X::l, ∃ w, Y.desc.bind asExpr = some w ∧ N = pureD w :=
      q.imp id fun ⟨Y,m,h⟩ => ⟨Y,List.mem_cons_of_mem _ m,h⟩
    cases h : X.desc.bind asExpr with
    | none =>
      refine ⟨N,okN,le,fun Y m w hw => ?_,q'⟩
      rcases List.mem_cons.mp m with rfl|m
      · rw [h] at hw; cases hw
      · exact b Y m w hw
    | some w =>
      obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g,_⟩ := (X.reads hx).ok.expr hw
      rcases le_total (w.val εF) N.rank with c|c
      · refine ⟨N,okN,le,fun Y m w' hw' => ?_,q'⟩
        rcases List.mem_cons.mp m with rfl|m
        · rw [h] at hw'
          obtain rfl := Option.some.inj hw'
          exact (leB_iff okN g).mpr c
        · exact b Y m w' hw'
      · refine ⟨pureD w,pureD_ok g,by rw [pureD_rank]; exact le.trans c,fun Y m w' hw' => ?_,
          .inr ⟨X,List.mem_cons_self,w,h,rfl⟩⟩
        obtain ⟨Dy,hy,hw2⟩ := Option.bind_eq_some_iff.mp hw'
        obtain ⟨g',_⟩ := (Y.reads hy).ok.expr hw2
        rw [leB_iff (pureD_ok g) g',pureD_rank]
        rcases List.mem_cons.mp m with rfl|m
        · rw [h] at hw'
          obtain rfl := Option.some.inj hw'
          exact le_rfl
        · exact ((leB_iff okN g').mp (b Y m w' hw')).trans c

theorem Sp.trees_has {s : Sp} {X : Tr} (h : X ∈ s.trees) : s.has X.rows = true := by
  cases s with
  | eps => exact absurd h List.not_mem_nil
  | ins i p q =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true rfl))
    · obtain rfl := List.mem_singleton.mp h
      exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true rfl))

theorem Wd.trees_has : ∀ (e : Wd) {X : Tr}, X ∈ e.trees → e.has X.rows = true
  | .one s, X, h => s.trees_has h
  | .put s Y, X, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true rfl))
    · exact Bool.or_eq_true_iff.mpr (.inl (s.trees_has h))
  | .sm s _ _, X, h => s.trees_has h
  | .cat a b, X, h => Bool.or_eq_true_iff.mpr
      ((List.mem_append.mp h).imp (Wd.trees_has a) (Wd.trees_has b))
  | .cap _ a, X, h => Wd.trees_has a h
  | .inn _ a, X, h => Wd.trees_has a h
  | .ovr _ a _ _, X, h => Wd.trees_has a h
  | .mk _ w _ _, X, h => by simp only [Wd.has]; exact Wd.trees_has w h
  | .hi _ w _, X, h => by simp only [Wd.has]; exact Wd.trees_has w h
  | .nst _ a b c, X, h => Bool.or_eq_true_iff.mpr ((List.mem_append.mp h).imp
      (fun h => Bool.or_eq_true_iff.mpr ((List.mem_append.mp h).imp (Wd.trees_has a) (Wd.trees_has b)))
      (Wd.trees_has c))
  | .ptr _ a b, X, h => Bool.or_eq_true_iff.mpr
      ((List.mem_append.mp h).imp (Wd.trees_has a) (Wd.trees_has b))

/-- **Every closed row over any word of described steps over a described tree is in the class**,
with no interior pointer or with a pointer to any cut of the word. The word may mix the ε-step and
inscribed steps of all stages, with letters, and with closed rows of all these kinds nested in any
way. Parts and letters may be larger than the base. The
resulting row is again a tree, so it may serve as a base for further rows, and as a position,
coefficient or letter if its rank is an expression value. -/
theorem every_row {B : Tr} (hB : B.desc = some D) (e : Wd) (ho : o ≠ .opn ∨ e.shut = true)
    (h : e.FineW) :
    TreeBase (opRows o B.rows (e.den (slot B.rows))) := by
  have rB := B.reads hB
  obtain ⟨N,okN,le,b,q⟩ := max_exists rB.ok e.trees
  obtain ⟨e',s,k,c,t⟩ := small_top e (fine_small e h b)
  rcases q with rfl|⟨X,mX,w,hw,rfl⟩
  · refine ⟨.row o B s e',by rw [Tr.rows,t.den],?_⟩
    rw [Tr.desc,hB,Option.bind_some,t.key,Option.bind_some,t.inc,Option.bind_some,
      if_neg (fun q => ho.elim (fun h => h q.1) fun h => by
        rw [(t.one h).1] at q; exact Bool.noConfusion q.2)]
    exact fin_some t.small t.sum (ho.imp id fun h => (t.one h).2)
  · refine ⟨.big o B X s e',by rw [Tr.rows,t.den],?_⟩
    have ld : (cmpG D (pureD w) != .gt) = true := by
      have q := cmpG_spec rB.ok okN
      cases e : cmpG D (pureD w) with
      | lt => rfl
      | eq => rfl
      | gt => rw [e] at q; exact absurd (show (pureD w).rank < D.rank from q) (not_lt.mpr le)
    rw [Tr.desc,hB,Option.bind_some,hw,Option.bind_some,t.key,Option.bind_some,t.inc,
      Option.bind_some,if_pos ⟨ho.imp id fun h => ⟨t.shut.trans h,(t.one h).1⟩,by
        rw [t.has]; exact e.trees_has mX,ld⟩]
    exact fin_some t.small t.sum (ho.imp id fun h => (t.one h).2)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

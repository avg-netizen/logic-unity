import TreeFast

/-!
# CROSS-ROOT: the recursive class contains the earlier trees and every mixture of small steps

`Syn.tr`: every described tree of the earlier class has the same rows and description here.
`small_tree`: a closing or smallest interior row over any word of small steps, the ε-step
included, over a described base, is a described tree.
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
  key : s.key = some k
  small : SmallS D k
  inc : e'.inc D k = some c
  sum : SmallT D k c
  low : ∀ k', KGoodS k' → SLt k k' → e'.inc D k' = some []

/-- **Every word of small steps has a sum in its largest step.** -/
theorem small_top : ∀ e : Wd, e.Small D → ∃ e' s k c, Top D e e' s k c
  | .one s, h => by
    obtain ⟨k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.one s,s,k,_,rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_⟩
    · rw [Wd.inc,hk,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,absorbS_low g' g sk l lt]
  | .put s X, h => by
    obtain ⟨w,hw,k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.put s X,s,k,_,rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_⟩
    · rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_low g' g sk l lt]
  | .sm s X n, h => by
    obtain ⟨t,ht,k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.sm s X n,s,k,_,rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_⟩
    · rw [Wd.inc,hk,Option.bind_some,ht,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,ht,Option.bind_some,absorbS_low g' g sk l lt]
  | .cap _ a, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h
    have g := (s.jumps t.key).1
    refine ⟨.cap s a',s,k,cnfMulPow c nOne,by rw [Wd.den,Wd.den,t.den],t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
  | .cat a b, h => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t⟩ := small_top a h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    have g := (s.jumps t.key).1
    have g1 := (s1.jumps t1.key).1
    have den : Wd.den (.cat a' b') = Wd.den (.cat a b) := by rw [Wd.den,Wd.den,t.den,t1.den]
    rcases slt_total g g1 with l|rfl|l
    · refine ⟨.cat a' b',s1,k1,c1,den,t1.key,t1.small,?_,t1.sum,fun k' g' l' => ?_⟩
      · rw [Wd.inc,t.low k1 g1 l,Option.bind_some,t1.inc,Option.map_some,add_nil_left]
      · rw [Wd.inc,t.low k' g' (l.trans l'),Option.bind_some,t1.low k' g' l']; rfl
    · refine ⟨.cat a' b',s,k,cnfAdd c c1,den,t.key,t.small,?_,t.sum.add t1.sum,fun k' g' l' => ?_⟩
      · rw [Wd.inc,t.inc,Option.bind_some,t1.inc]; rfl
      · rw [Wd.inc,t.low k' g' l',Option.bind_some,t1.low k' g' l']; rfl
    · refine ⟨.cat a' b',s,k,c,den,t.key,t.small,?_,t.sum,fun k' g' l' => ?_⟩
      · rw [Wd.inc,t.inc,Option.bind_some,t1.low k g l]; rfl
      · rw [Wd.inc,t.low k' g' l',Option.bind_some,t1.low k' g' (l.trans l')]; rfl

/-- **Every closing or smallest interior row over a word of small steps over a described tree is
in the class**, so it is again a base, a position, a coefficient or a letter for further rows. -/
theorem small_tree {B : Tr} (hB : B.desc = some D) (ho : o ≠ .opn) (e : Wd) (h : e.Small D) :
    TreeBase (opRows o B.rows (e.den (slot B.rows))) := by
  obtain ⟨e',s,k,c,t⟩ := small_top e h
  refine ⟨.row o B s e',by rw [Tr.rows,t.den],?_⟩
  rw [Tr.desc,hB,Option.bind_some,t.key,Option.bind_some,t.inc,Option.bind_some,
    if_neg (fun q => ho q.1)]
  unfold finS
  rw [if_neg t.sum.ne]
  cases k with
  | none =>
    cases o with
    | opn => exact absurd rfl ho
    | cls => rfl
    | inn => rfl
  | some k =>
    have sk : SmallK D k := t.small
    have fin : ∀ f, (fineB k.1 k.2.1 && fineB k.1 k.2.2 && fineSumB k.1 (cnfMulPow c f)) = true :=
      fun f => by rw [sk.finePos,sk.fineCoef,show fineSumB k.1 _ = true from (t.sum.mul f).fine]; rfl
    change (finish o k.1 k.2.1 k.2.2 D c).isSome = true
    rw [finish]
    cases o with
    | opn => exact absurd rfl ho
    | cls => rw [opAmt,Option.bind_some,if_pos (fin _)]; rfl
    | inn => rw [opAmt,Option.bind_some,if_pos (fin _)]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

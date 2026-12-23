import LogicUnity.CrossRepo.RoadCrossRootMixJoint

/-!
# CROSS-ROOT: every closing over small steps has a name

Call a step *small* over a base if its position, its coefficient and the letters written with it
are at most the base, and these are fine at the stage of the step. `small_word`: over a described
base, every word of small steps, in any mixture and with closings nested in any way, has a sum in
its largest step. `small_row`: so a closing or smallest interior row over any such word has a
description, hence a name. No comparison between the steps is assumed.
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
variable {U V : Pat} {D E : Desc} {i n : ℕ} {o : Op} {c d : Cnf} {u v w : Expr}

def LeB (D : Desc) (w : Expr) : Prop := (cmpG (pureD w) D != .gt) = true

def LeadB (D : Desc) : Cnf → Prop
  | (some w,_)::_ => LeB D w
  | _ => True

/-- The parts of a step and of its letters are at most the base, and fine at its stage. -/
structure SmallK (D : Desc) (k : Key) : Prop where
  pos : LeB D k.2.1
  coef : LeB D k.2.2
  finePos : fineB k.1 k.2.1 = true
  fineCoef : fineB k.1 k.2.2 = true

structure SmallC (D : Desc) (k : Key) (c : Cnf) : Prop where
  lead : LeadB D c
  fine : fineSumB k.1 c = true
  ne : c.isEmpty ≠ true

/-- Every step of the word is small. The marks on closings are not used. -/
def MW.Small (D : Desc) : MW → Prop
  | .at i p q e => ∃ k c, atKey i p q = some k ∧ e.inc = some c ∧ SmallK D k ∧ LeadB D c ∧
      fineSumB k.1 c = true
  | .cat a b => a.Small D ∧ b.Small D
  | .cap _ _ _ a => a.Small D

/-! ## Order of steps -/

def KLt (k k' : Key) : Prop := k.1 < k'.1 ∨ (k.1 = k'.1 ∧ k.2.1.val εF < k'.2.1.val εF) ∨
  (k.1 = k'.1 ∧ k.2.1.val εF = k'.2.1.val εF ∧ k.2.2.val εF < k'.2.2.val εF)

theorem KLt.trans {a b c : Key} (h : KLt a b) (k : KLt b c) : KLt a c := by
  rcases h with h|⟨h1,h⟩|⟨h1,h2,h⟩ <;> rcases k with k|⟨k1,k⟩|⟨k1,k2,k⟩
  · exact .inl (h.trans k)
  · exact .inl (h.trans_eq k1)
  · exact .inl (h.trans_eq k1)
  · exact .inl (h1.trans_lt k)
  · exact .inr (.inl ⟨h1.trans k1,h.trans k⟩)
  · exact .inr (.inl ⟨h1.trans k1,h.trans_eq k2⟩)
  · exact .inl (h1.trans_lt k)
  · exact .inr (.inl ⟨h1.trans k1,h2.trans_lt k⟩)
  · exact .inr (.inr ⟨h1.trans k1,h2.trans k2,h.trans k⟩)

theorem klt_total {k k' : Key} (g : KGood k) (g' : KGood k') : KLt k k' ∨ k = k' ∨ KLt k' k := by
  obtain ⟨i,u,v⟩ := k
  obtain ⟨i',u',v'⟩ := k'
  rcases lt_trichotomy i i' with h|rfl|h
  · exact .inl (.inl h)
  · rcases lt_trichotomy (u.val εF) (u'.val εF) with h|h|h
    · exact .inl (.inr (.inl ⟨rfl,h⟩))
    · rcases lt_trichotomy (v.val εF) (v'.val εF) with h'|h'|h'
      · exact .inl (.inr (.inr ⟨rfl,h,h'⟩))
      · refine .inr (.inl ?_)
        rw [show u = u' from expr_unique g.pos g'.pos h,show v = v' from expr_unique g.coef g'.coef h']
      · exact .inr (.inr (.inr (.inr ⟨rfl,h.symm,h'⟩)))
    · exact .inr (.inr (.inr (.inl ⟨rfl,h⟩)))
  · exact .inr (.inr (.inl h))

theorem cmp_lt_of (gu : GoodE u) (gv : GoodE v) (h : u.val εF < v.val εF) : cmpExpr u v = .lt := by
  have s := cmpExpr_spec epsilon_jump gu.wf gv.wf
  cases e : cmpExpr u v with
  | lt => rfl
  | eq => rw [e] at s; exact absurd (s : u.val εF = v.val εF) h.ne
  | gt => rw [e] at s; exact absurd (s : v.val εF < u.val εF) h.not_gt

theorem cmp_eq_of (gu : GoodE u) (gv : GoodE v) (h : u.val εF = v.val εF) : cmpExpr u v = .eq := by
  have s := cmpExpr_spec epsilon_jump gu.wf gv.wf
  cases e : cmpExpr u v with
  | lt => rw [e] at s; exact absurd h (s : u.val εF < v.val εF).ne
  | eq => rfl
  | gt => rw [e] at s; exact absurd h (s : v.val εF < u.val εF).ne'

theorem sameK_refl {k : Key} (g : KGood k) : sameK k k = true := by
  rw [sameK,cmp_eq_of g.pos g.pos rfl,cmp_eq_of g.coef g.coef rfl]
  simp

theorem absorb_same {k : Key} (g : KGood k) : absorb D k k c = some c := by
  rw [absorb,if_pos (sameK_refl g)]

theorem under_of (h : LeB D w) : under D u v w = true := by
  have h : (cmpG (pureD w) D != .gt) = true := h
  rw [under,h]; rfl

/-- A small step adds nothing in every larger step. -/
theorem absorb_low {k k' : Key} (g : KGood k) (g' : KGood k') (s : SmallK D k') (l : LeadB D c)
    (h : KLt k' k) : absorb D k k' c = some [] := by
  have ns : ¬ sameK k k' = true := by
    intro e
    obtain rfl := sameK_eq g g' e
    rcases h with h|⟨_,h⟩|⟨_,_,h⟩ <;> exact lt_irrefl _ h
  have lead : lowLead D k.2.1 k.2.2 c = true := by
    rcases c with _|⟨⟨_|w,e⟩,t⟩
    · rfl
    · rfl
    · exact under_of l
  have lex : (decide (k'.1 < k.1) || (decide (k'.1 = k.1) && (cmpExpr k'.2.1 k.2.1 == .lt ||
      (cmpExpr k'.2.1 k.2.1 == .eq && cmpExpr k'.2.2 k.2.2 == .lt)))) = true := by
    rcases h with h|⟨e,h⟩|⟨e,e',h⟩
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_true e,cmp_lt_of g'.pos g.pos h]; simp
    · rw [decide_eq_true e,cmp_eq_of g'.pos g.pos e',cmp_lt_of g'.coef g.coef h]; simp
  have low : lowOK D k.1 k.2.1 k.2.2 k'.1 k'.2.1 k'.2.2 c = true := by
    rw [lowOK,lex,under_of s.pos,under_of s.coef,lead]; rfl
  rw [absorb,if_neg ns,if_pos low]

/-! ## Sums -/

theorem mem_all_add {k : ℕ} (h : fineSumB k c = true) (h' : fineSumB k d = true) :
    fineSumB k (cnfAdd c d) = true := by
  refine List.all_eq_true.mpr fun x m => ?_
  exact (mem_add m).elim (List.all_eq_true.mp h x) (List.all_eq_true.mp h' x)

theorem SmallC.add {k : Key} (h : SmallC D k c) (h' : SmallC D k d) : SmallC D k (cnfAdd c d) := by
  refine ⟨?_,mem_all_add h.fine h'.fine,?_⟩
  · obtain ⟨l,_,ne⟩ := h
    obtain ⟨l',_,ne'⟩ := h'
    rcases d with _|⟨⟨o,e⟩,t⟩
    · exact absurd rfl ne'
    rcases c with _|⟨⟨o',e'⟩,t'⟩
    · exact l'
    · rw [cnfAdd,cnfAddOnto]
      split
      · exact l'
      · cases o' <;> exact l
  · obtain ⟨_,_,ne'⟩ := h'
    rcases d with _|⟨⟨o,e⟩,t⟩
    · exact absurd rfl ne'
    rcases c with _|⟨⟨o',e'⟩,t'⟩
    · exact ne'
    · rw [cnfAdd,cnfAddOnto]
      split <;> exact Bool.false_ne_true

theorem SmallC.mul {k : Key} (h : SmallC D k c) (f : NONote) : SmallC D k (cnfMulPow c f) := by
  obtain ⟨l,fi,ne⟩ := h
  rcases c with _|⟨⟨o,e⟩,t⟩
  · exact absurd rfl ne
  rw [cnfMulPow]
  split
  · refine ⟨by cases o <;> exact l,?_,Bool.false_ne_true⟩
    have q := (Bool.and_eq_true_iff.mp fi).1
    exact Bool.and_eq_true_iff.mpr ⟨q,rfl⟩
  · exact ⟨l,fi,ne⟩

theorem add_nil_left (c : Cnf) : cnfAdd [] c = c := by
  rcases c with _|⟨⟨o,e⟩,t⟩ <;> rfl

/-! ## Every word of small steps -/

/-- **Every word of small steps has a sum in its largest step**, once closings are marked with
their largest step; the marks do not change the rows. -/
theorem small_word : ∀ e : MW, e.Small D → ∃ (e' : MW) (k : Key) (i : ℕ) (p q : Syn) (c : Cnf),
    e'.den = e.den ∧ atKey i p q = some k ∧ SmallK D k ∧ e'.inc D k = some c ∧ SmallC D k c ∧
      ∀ k', KGood k' → KLt k k' → e'.inc D k' = some []
  | .at i p q e, h => by
    obtain ⟨k,c,hk,hc,sk,lc,fc⟩ := h
    have g := (key_jumps hk).1
    refine ⟨.at i p q e,k,i,p,q,c,rfl,hk,sk,?_,⟨lc,fc,?_⟩,fun k' g' l => ?_⟩
    · rw [MW.inc,hk,Option.bind_some,hc,Option.bind_some,absorb_same g]
    · intro q
      rw [List.isEmpty_iff] at q
      have := (Wrd.spec e hc).2.1
      rw [q] at this
      exact absurd this (lt_irrefl _)
    · rw [MW.inc,hk,Option.bind_some,hc,Option.bind_some,absorb_low g' g sk lc l]
  | .cap _ _ _ a, h => by
    obtain ⟨a',k,i,p,q,c,ed,hk,sk,ic,sc,lo⟩ := small_word a h
    have g := (key_jumps hk).1
    refine ⟨.cap i p q a',k,i,p,q,cnfMulPow c nOne,?_,hk,sk,?_,sc.mul _,fun k' g' l => ?_⟩
    · rw [MW.den,MW.den,ed]
    · rw [MW.inc,hk,Option.bind_some,ic,Option.bind_some,if_neg sc.ne,absorb_same g]
    · rw [MW.inc,hk,Option.bind_some,ic,Option.bind_some,if_neg sc.ne,
        absorb_low g' g sk (sc.mul _).lead l]
  | .cat a b, h => by
    obtain ⟨a',k,i,p,q,c,ed,hk,sk,ic,sc,lo⟩ := small_word a h.1
    obtain ⟨b',k1,i1,p1,q1,c1,ed1,hk1,sk1,ic1,sc1,lo1⟩ := small_word b h.2
    have g := (key_jumps hk).1
    have g1 := (key_jumps hk1).1
    have den : MW.den (.cat a' b') = MW.den (.cat a b) := by rw [MW.den,MW.den,ed,ed1]
    rcases klt_total g g1 with l|rfl|l
    · refine ⟨.cat a' b',k1,i1,p1,q1,c1,den,hk1,sk1,?_,sc1,fun k' g' l' => ?_⟩
      · rw [MW.inc,lo k1 g1 l,Option.bind_some,ic1,Option.map_some,add_nil_left]
      · rw [MW.inc,lo k' g' (l.trans l'),Option.bind_some,lo1 k' g' l']; rfl
    · refine ⟨.cat a' b',k,i,p,q,cnfAdd c c1,den,hk,sk,?_,sc.add sc1,fun k' g' l' => ?_⟩
      · rw [MW.inc,ic,Option.bind_some,ic1]; rfl
      · rw [MW.inc,lo k' g' l',Option.bind_some,lo1 k' g' l']; rfl
    · refine ⟨.cat a' b',k,i,p,q,c,den,hk,sk,?_,sc,fun k' g' l' => ?_⟩
      · rw [MW.inc,ic,Option.bind_some,lo1 k g l]; rfl
      · rw [MW.inc,lo k' g' l',Option.bind_some,lo1 k' g' (l.trans l')]; rfl

/-- **Every closing or smallest interior row over a word of small steps has a description.** -/
theorem small_row {B : Syn} (hB : B.desc = some D) (ho : o ≠ .opn) (e : MW) (h : e.Small D) :
    ∃ s : MRow, s.rows = opRows o B.rows (e.den (slot B.rows)) ∧ s.desc.isSome = true := by
  obtain ⟨e',k,i,p,q,c,ed,hk,sk,ic,sc,_⟩ := small_word e h
  refine ⟨⟨o,B,i,p,q,e'⟩,by rw [MRow.rows,ed],?_⟩
  have fin : ∀ f, (fineB k.1 k.2.1 && fineB k.1 k.2.2 && fineSumB k.1 (cnfMulPow c f)) = true :=
    fun f => by rw [sk.finePos,sk.fineCoef,(sc.mul f).fine]; rfl
  rw [MRow.desc]
  dsimp only
  rw [hB,Option.bind_some,hk,Option.bind_some,ic,Option.bind_some,finM,if_neg (not_or.mpr ⟨ho,sc.ne⟩),
    finish]
  cases o with
  | opn => exact absurd rfl ho
  | cls => rw [opAmt,Option.bind_some,if_pos (fin _)]; rfl
  | inn => rw [opAmt,Option.bind_some,if_pos (fin _)]; rfl

/-- **Named:** such a row is in the class of the clause `mixC`. -/
theorem small_in {B : Syn} (hB : B.desc = some D) (ho : o ≠ .opn) (e : MW) (h : e.Small D) :
    MixIn (stem ++ opRows o B.rows (e.den (slot B.rows))) := by
  obtain ⟨s,r,d⟩ := small_row hB ho e h
  exact ⟨s,by rw [r],d⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

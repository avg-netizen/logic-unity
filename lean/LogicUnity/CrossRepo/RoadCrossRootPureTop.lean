import LogicUnity.CrossRepo.RoadCrossRootPureNorm

/-!
# CROSS-ROOT: plain words with the same amount, without a condition on fineness

`low_top` needs steps that are fine. `low_top` is the same for steps that are only bounded by the base, and
`TopL.agree`: where the given word has an amount, the plain word has the same one, in the same step.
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
variable {D N : Desc} {c d : Cnf} {k k' : SKey} {a a' b b' e e' : Wd} {s : Sp}

/-- `P` holds for every step of the word, the marks on closings included, and `Q` for every letter. -/
def Wd.Over (P : Sp → Prop) (Q : Tr → Prop) : Wd → Prop
  | .one s => P s
  | .put s X => P s ∧ Q X
  | .sm s _ _ => P s
  | .cat a b => a.Over P Q ∧ b.Over P Q
  | .cap s a => P s ∧ a.Over P Q
  | .inn s a => P s ∧ a.Over P Q
  | .ptr s a b => P s ∧ a.Over P Q ∧ b.Over P Q
  | .ovr s a _ _ => P s ∧ a.Over P Q
  | .nst s a b c => P s ∧ a.Over P Q ∧ b.Over P Q ∧ c.Over P Q
  | .hi s w _ => P s ∧ w.Over P Q
  | .mk s w _ _ => P s ∧ w.Over P Q

/-- The position and the coefficient of the step are at most the base. -/
def LowS (D : Desc) : SKey → Prop
  | none => True
  | some k => LeB D k.2.1 ∧ LeB D k.2.2

def LowAt (D : Desc) (s : Sp) (c : Cnf) : Prop := ∃ k, s.key = some k ∧ LowS D k ∧ LeadB D c

/-- `LowAt` for a word that is one step with or without a letter. -/
def lowA (D : Desc) : Wd → Prop
  | .one s => LowAt D s [(none,0)]
  | .put s X => ∃ w, X.desc.bind asExpr = some w ∧ LowAt D s [(some w,0)]
  | .sm s X n => ∃ f, smallG n X = some f ∧ LowAt D s [(none,f)]
  | _ => True

/-- A step bounded by the base adds nothing in every larger step. -/
theorem absorbS_lowL (g : KGoodS k) (g' : KGoodS k') (s : LowS D k') (l : LeadB D c)
    (h : SLt k' k) : absorbS D k k' c = some [] := by
  have lead : ∀ u v, lowLead D u v c = true := fun u v => by
    rcases c with _|⟨⟨_|w,e⟩,t⟩
    · rfl
    · rfl
    · exact under_of l
  cases k with
  | none => cases k' <;> exact absurd h id
  | some k => cases k' with
    | none =>
      change (if lowLead D k.2.1 k.2.2 c = true then some [] else none) = _
      rw [if_pos (lead _ _)]
    | some k' =>
      have h : KLt k' k := h
      have ns : ¬ sameK k k' = true := by
        intro e
        obtain rfl := sameK_eq g g' e
        rcases h with h|⟨_,h⟩|⟨_,_,h⟩ <;> exact lt_irrefl _ h
      have lex : (decide (k'.1 < k.1) || (decide (k'.1 = k.1) && (cmpExpr k'.2.1 k.2.1 == .lt ||
          (cmpExpr k'.2.1 k.2.1 == .eq && cmpExpr k'.2.2 k.2.2 == .lt)))) = true := by
        rcases h with h|⟨e,h⟩|⟨e,e',h⟩
        · rw [decide_eq_true h]; rfl
        · rw [decide_eq_true e,cmp_lt_of g'.pos g.pos h]; simp
        · rw [decide_eq_true e,cmp_eq_of g'.pos g.pos e',cmp_lt_of g'.coef g.coef h]; simp
      have low : lowOK D k.1 k.2.1 k.2.2 k'.1 k'.2.1 k'.2.2 c = true := by
        rw [lowOK,lex,under_of s.1,under_of s.2,lead]; rfl
      change absorb D k k' c = _
      rw [absorb,if_neg ns,if_pos low]

/-- A step whose sum disappears in another step is the smaller one. -/
theorem absorbS_lt (g : KGoodS k) (g' : KGoodS k') (h : absorbS D k k' c = some d) :
    (k' = k ∧ d = c) ∨ (SLt k' k ∧ d = []) := by
  cases k with
  | none => cases k' with
    | none => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
    | some k' => cases h
  | some k => cases k' with
    | none =>
      change (if lowLead D k.2.1 k.2.2 c = true then some [] else none) = some d at h
      split at h
      · exact .inr ⟨trivial,(Option.some.inj h).symm⟩
      · cases h
    | some k' =>
      have g : KGood k := g
      have g' : KGood k' := g'
      have h : absorb D k k' c = some d := h
      unfold absorb at h
      split at h
      next s => exact .inl ⟨by rw [sameK_eq g g' s],(Option.some.inj h).symm⟩
      split at h
      next t =>
        refine .inr ⟨?_,(Option.some.inj h).symm⟩
        obtain ⟨lex,_⟩ := Bool.and_eq_true_iff.mp t
        have ep := epsilon_jump
        rcases Bool.or_eq_true_iff.mp lex with q|q
        · exact .inl (of_decide_eq_true q)
        obtain ⟨a,q⟩ := Bool.and_eq_true_iff.mp q
        rcases Bool.or_eq_true_iff.mp q with q|q
        · exact .inr (.inl ⟨of_decide_eq_true a,cmp_lt_val ep g'.pos.wf g.pos.wf (eq_of_beq q)⟩)
        · obtain ⟨b,q⟩ := Bool.and_eq_true_iff.mp q
          exact .inr (.inr ⟨of_decide_eq_true a,cmp_eq_val ep g'.pos.wf g.pos.wf (eq_of_beq b),
            cmp_lt_val ep g'.coef.wf g.coef.wf (eq_of_beq q)⟩)
      next => cases h

structure LeadT (D : Desc) (c : Cnf) : Prop where
  lead : LeadB D c
  ne : c.isEmpty ≠ true

theorem LeadT.add (h : LeadT D c) (h' : LeadT D d) : LeadT D (cnfAdd c d) :=
  ⟨lead_add h.lead h'.lead,ne_add h'.ne⟩

theorem lead_mul (h : LeadB D c) (f : NONote) : LeadB D (cnfMulPow c f) := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · exact h
  rw [cnfMulPow]
  split
  · cases o <;> exact h
  · exact h

theorem ne_mul (h : c.isEmpty ≠ true) (f : NONote) : (cnfMulPow c f).isEmpty ≠ true := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · exact absurd rfl h
  rw [cnfMulPow]
  split <;> exact Bool.false_ne_true

theorem LeadT.mul (h : LeadT D c) (f : NONote) : LeadT D (cnfMulPow c f) :=
  ⟨lead_mul h.lead f,ne_mul h.ne f⟩

/-- `Top` without fineness; `keep`: no new steps and letters. -/
structure TopL (D : Desc) (e e' : Wd) (s : Sp) (k : SKey) (c : Cnf) : Prop where
  den : e'.den = e.den
  has : ∀ X, e'.has X = e.has X
  key : s.key = some k
  small : LowS D k
  inc : e'.inc D k = some c
  sum : LeadT D c
  low : ∀ k', KGoodS k' → SLt k k' → e'.inc D k' = some []
  shut : e'.shut = e.shut
  one : e.shut = true → e'.fin k = true ∧ opAmt .opn c = some c
  keep : ∀ P Q, e.Over P Q → e'.Over P Q ∧ P s

theorem TopL.cat {a b a' b' : Wd} {s s1 : Sp} {k k1 : SKey} {c c1 : Cnf} (t : TopL D a a' s k c)
    (t1 : TopL D b b' s1 k1 c1) : ∃ s2 k2 c2, TopL D (.cat a b) (.cat a' b') s2 k2 c2 ∧
      ∃ x y, a'.inc D k2 = some x ∧ b'.inc D k2 = some y ∧ cnfAdd x y = c2 := by
  have g := (s.jumps t.key).1
  have g1 := (s1.jumps t1.key).1
  have den : Wd.den (.cat a' b') = Wd.den (.cat a b) := by rw [Wd.den,Wd.den,t.den,t1.den]
  have has : ∀ X, Wd.has X (.cat a' b') = Wd.has X (.cat a b) := fun X => by
    rw [Wd.has,Wd.has,t.has,t1.has]
  rcases slt_total g g1 with l|rfl|l
  · refine ⟨s1,k1,c1,⟨den,has,t1.key,t1.small,?_,t1.sum,fun k' g' l' => ?_,rfl,fun q => (by cases q),
      fun P Q h => ⟨⟨(t.keep P Q h.1).1,(t1.keep P Q h.2).1⟩,(t1.keep P Q h.2).2⟩⟩,
      _,_,t.low k1 g1 l,t1.inc,add_nil_left _⟩
    · rw [Wd.inc,t.low k1 g1 l,Option.bind_some,t1.inc,Option.map_some,add_nil_left]
    · rw [Wd.inc,t.low k' g' (l.trans l'),Option.bind_some,t1.low k' g' l']; rfl
  · refine ⟨s,k,cnfAdd c c1,⟨den,has,t.key,t.small,?_,t.sum.add t1.sum,fun k' g' l' => ?_,rfl,
      fun q => (by cases q),fun P Q h => ⟨⟨(t.keep P Q h.1).1,(t1.keep P Q h.2).1⟩,(t.keep P Q h.1).2⟩⟩,_,_,t.inc,t1.inc,rfl⟩
    · rw [Wd.inc,t.inc,Option.bind_some,t1.inc]; rfl
    · rw [Wd.inc,t.low k' g' l',Option.bind_some,t1.low k' g' l']; rfl
  · refine ⟨s,k,c,⟨den,has,t.key,t.small,?_,t.sum,fun k' g' l' => ?_,rfl,fun q => (by cases q),
      fun P Q h => ⟨⟨(t.keep P Q h.1).1,(t1.keep P Q h.2).1⟩,(t.keep P Q h.1).2⟩⟩,
      _,_,t.inc,t1.low k g l,rfl⟩
    · rw [Wd.inc,t.inc,Option.bind_some,t1.low k g l]; rfl
    · rw [Wd.inc,t.low k' g' l',Option.bind_some,t1.low k' g' (l.trans l')]; rfl

section

theorem TopL.cap (t : TopL D a a' s k c) (s0 : Sp) : TopL D (.cap s0 a) (.cap s a') s k (cnfMulPow c nOne) := by
  have g := (s.jumps t.key).1
  refine ⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,t.sum.mul _,fun k' g' lt => ?_,rfl,
    fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],opAmt_mul nOne_pos c⟩,
    fun P Q h => ⟨(t.keep P Q h.2).symm,(t.keep P Q h.2).2⟩⟩
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
      absorbS_lowL g' g t.small (t.sum.mul _).lead lt]

theorem TopL.inn (t : TopL D a a' s k c) (s0 : Sp) : TopL D (.inn s0 a) (.inn s a') s k (cnfMulPow c omegaNote) := by
  have g := (s.jumps t.key).1
  refine ⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,t.sum.mul _,fun k' g' lt => ?_,rfl,
    fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],opAmt_mul omega_pos_note c⟩,
    fun P Q h => ⟨(t.keep P Q h.2).symm,(t.keep P Q h.2).2⟩⟩
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
      absorbS_lowL g' g t.small (t.sum.mul _).lead lt]

theorem TopL.ovr {X : Pat} {n : ℕ} {f : NONote} (t : TopL D a a' s k c) (s0 : Sp) (hf : smallG n X = some f)
    (f0 : f ≠ 0) : TopL D (.ovr s0 a X n) (.ovr s a' X n) s k (cnfMulPow c f) := by
  have g := (s.jumps t.key).1
  have ne : ¬ (c.isEmpty = true ∨ f = 0) := not_or.mpr ⟨t.sum.ne,f0⟩
  refine ⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,t.sum.mul _,fun k' g' lt => ?_,rfl,
    fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],opAmt_mul (small_pos f0) c⟩,
    fun P Q h => ⟨(t.keep P Q h.2).symm,(t.keep P Q h.2).2⟩⟩
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,hf,Option.bind_some,if_neg ne,absorbS_same g]
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,hf,Option.bind_some,if_neg ne,
      absorbS_lowL g' g t.small (t.sum.mul _).lead lt]

theorem TopL.cut {p : List Dir} {m : ℕ × ℕ} (t : TopL D a a' s k c) (s0 : Sp) (v : ℕ) (hm : a.dS p = some m)
    (hd : a'.dS p = some m) (hp : ∀ j, a'.mkpos p j = a.mkpos p j) :
    TopL D (.mk s0 a p v) (.mk s a' p v) s k (cnfMulPow c (rpN m.1 (m.2+v))) := by
  have g := (s.jumps t.key).1
  have q : ∀ k', Wd.inc (.mk s a' p v) D k' = absorbS D k' k (cnfMulPow c (rpN m.1 (m.2+v))) := fun k' => by
    rw [Wd.inc,hd,Option.bind_some,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne]
  refine ⟨?_,fun X => by simp only [Wd.has]; exact t.has X,t.key,t.small,?_,t.sum.mul _,fun k' g' lt => ?_,rfl,
    fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],opAmt_mul (small_pos (rpN_ne m.1 (m.2+v))) c⟩,
    fun P Q h => ⟨(t.keep P Q h.2).symm,(t.keep P Q h.2).2⟩⟩
  · funext j; rw [Wd.mk_den hd,Wd.mk_den hm,t.den,hp]
  · rw [q,absorbS_same g]
  · rw [q,absorbS_lowL g' g t.small (t.sum.mul _).lead lt]
end

mutual
/-- Every plain word of steps bounded by the base has a sum in its largest step, and stays plain. -/
theorem low_top : ∀ e : Wd, e.San (lowA D) → e.Plain → ∃ e' s k c, TopL D e e' s k c ∧ e'.Plain
  | .one s, h, _ => by
    obtain ⟨k,hk,sk,l⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.one s,s,k,_,⟨rfl,fun _ => rfl,hk,sk,?_,⟨l,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => (by cases q),fun P Q h => ⟨h,h⟩⟩,trivial⟩
    · rw [Wd.inc,hk,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,absorbS_lowL g' g sk l lt]
  | .put s X, h, _ => by
    obtain ⟨w,hw,k,hk,sk,l⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.put s X,s,k,_,⟨rfl,fun _ => rfl,hk,sk,?_,⟨l,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => (by cases q),fun P Q h => ⟨h,h.1⟩⟩,trivial⟩
    · rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_lowL g' g sk l lt]
  | .sm s X n, h, _ => by
    obtain ⟨t,ht,k,hk,sk,l⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.sm s X n,s,k,_,⟨rfl,fun _ => rfl,hk,sk,?_,⟨l,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => (by cases q),fun P Q h => ⟨h,h⟩⟩,trivial⟩
    · rw [Wd.inc,hk,Option.bind_some,ht,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,ht,Option.bind_some,absorbS_lowL g' g sk l lt]
  | .cap s0 a, h, pl => by
    rw [Wd.San] at h
    obtain ⟨a',s,k,c,t,q⟩ := low_top a h pl
    exact ⟨_,_,_,_,t.cap s0,q⟩
  | .inn s0 a, h, pl => by
    rw [Wd.San] at h
    obtain ⟨a',s,k,c,t,q⟩ := low_top a h pl
    exact ⟨_,_,_,_,t.inn s0,q⟩
  | .ovr s0 a X n, h, pl => by
    rw [Wd.San] at h
    obtain ⟨⟨f,hf,f0⟩,h⟩ := h
    obtain ⟨a',s,k,c,t,q⟩ := low_top a h pl
    exact ⟨_,_,_,_,t.ovr s0 hf f0,q⟩
  | .cat a b, h, pl => by
    rw [Wd.San] at h
    obtain ⟨a',s,k,c,t,q⟩ := low_top a h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,q1⟩ := low_top b h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,q,q1⟩
  | .mk s0 w p v, h, pl => by
    rw [Wd.San] at h
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w',s,k,c,t,hd,hp,q⟩ := low_same w p hm h.2 pl
    exact ⟨_,_,_,_,t.cut s0 v hm hd hp,q⟩
  | .ptr _ _ _, _, pl => absurd pl id
  | .nst _ _ _ _, _, pl => absurd pl id
  | .hi _ _ _, _, pl => absurd pl id

theorem low_same : ∀ (e : Wd) (p : List Dir) {t : ℕ × ℕ}, e.dS p = some t → e.San (lowA D) → e.Plain →
    ∃ e' s k c, TopL D e e' s k c ∧ e'.dS p = some t ∧ (∀ j, e'.mkpos p j = e.mkpos p j) ∧ e'.Plain
  | .cat a b, .l::p, t, hm, h, pl => by
    rw [Wd.San] at h
    rw [Wd.dS] at hm
    obtain ⟨a',s,k,c,t,hd,hp,q⟩ := low_same a p hm h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,q1⟩ := low_top b h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dS]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q,q1⟩
  | .cap s0 a, .c::p, u, hm, h, pl => by
    rw [Wd.San] at h
    rcases Wd.dS_cap.mp hm with ⟨hm,z⟩|hm
    · obtain ⟨a',s,k,c,t,hd,hp,q⟩ := low_mark a p true hm h pl
      exact ⟨_,s,k,_,t.cap s0,Wd.dS_cap.mpr (.inl ⟨hd,z⟩),fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q⟩
    · obtain ⟨a',s,k,c,t,hd,hp,q⟩ := low_same a p hm h pl
      exact ⟨_,s,k,_,t.cap s0,Wd.dS_cap.mpr (.inr hd),fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q⟩
  | .mk s0 w p v, [.s], u, hq, h, pl => by
    rw [Wd.San] at h
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w',s,k,c,t,hd,hp,q⟩ := low_same w p hm h.2 pl
    exact ⟨_,s,k,_,t.cut s0 v hm hd hp,by rw [Wd.dS,hd]; rw [Wd.dS,hm] at hq; exact hq,
      fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q⟩
  | .one _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .put _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .inn _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .cat _ _, [], _, h, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cap _ _, [], _, h, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _, h, _, _ => by simp [Wd.dS] at h

theorem low_mark : ∀ (e : Wd) (p : List Dir) (o : Bool) {m : ℕ}, e.dep p o = some m → e.San (lowA D) → e.Plain →
    ∃ e' s k c, TopL D e e' s k c ∧ e'.dep p o = some m ∧ (∀ j, e'.mkpos p j = e.mkpos p j) ∧ e'.Plain
  | .cat a b, [], o, m, hm, h, pl => by
    rw [Wd.San] at h
    obtain ⟨a',s,k,c,t,q⟩ := low_top a h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,q1⟩ := low_top b h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dep] at hm ⊢; exact hm,fun j => by rw [Wd.mkpos,Wd.mkpos,t.den],q,q1⟩
  | .cat a b, .l::p, o, m, hm, h, pl => by
    rw [Wd.San] at h
    rw [Wd.dep] at hm
    obtain ⟨a',s,k,c,t,hd,hp,q⟩ := low_mark a p o hm h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,q1⟩ := low_top b h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dep]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q,q1⟩
  | .cat a b, .r::p, o, m, hm, h, pl => by
    rw [Wd.San] at h
    rw [Wd.dep] at hm
    obtain ⟨a',s,k,c,t,q⟩ := low_top a h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,hd,hp,q1⟩ := low_mark b p false hm h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dep]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp,t.den],q,q1⟩
  | .cap s0 a, .c::p, o, m, hm, h, pl => by
    rw [Wd.San] at h
    rw [Wd.dep] at hm
    obtain ⟨d,hd,e⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨a',s,k,c,t,hd',hp,q⟩ := low_mark a p true hd h pl
    exact ⟨_,s,k,_,t.cap s0,by rw [Wd.dep,hd']; exact congrArg some e,fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q⟩
  | .cat _ _, .c::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .cat _ _, .s::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .cap _ _, [], _, _, h, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .l::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .r::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .s::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .one _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .put _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .sm _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .inn _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .ptr _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .ovr _ _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .nst _ _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .hi _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .mk _ _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

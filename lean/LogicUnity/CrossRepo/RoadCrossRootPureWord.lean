import LogicUnity.CrossRepo.RoadCrossRootPureLow

/-!
# CROSS-ROOT: plain words with the same amount

`amount_plain`: over a base that bounds its parts and letters, a word with an amount has a plain word with the same rows
and the same amount in the same step. `soft_amount`: for words without `nst` and `hi` this holds over every base.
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
variable {D N : Desc} {c d : Cnf} {k k' : SKey} {a a' b b' e e' : Wd} {s : Sp} {L : ℕ → Pat} {j : ℕ} {w : Expr}
variable {A : Wd → Prop} {P : Sp → Prop} {Q : Tr → Prop}

/-! ## What the rewriting keeps -/

theorem hiW_has (X : Pat) (s : Sp) : ∀ (m : ℕ) (w : Wd), (hiW s m w).has X = w.has X
  | 0, w => by cases w <;> simp only [hiW,Wd.has]
  | m+1, w => by
    cases w with
    | cat a b => simp only [hiW,Wd.has,hiW_has X s m b]
    | _ => simp only [hiW,Wd.has]

theorem norm_has (X : Pat) : ∀ e : Wd, e.norm.has X = e.has X
  | .cat a b => by simp only [Wd.norm,Wd.has,norm_has X a,norm_has X b]
  | .cap s a => by simp only [Wd.norm,Wd.has,norm_has X a]
  | .inn s a => by simp only [Wd.norm,Wd.has,norm_has X a]
  | .ptr s a b => by simp only [Wd.norm,Wd.has,norm_has X a,norm_has X b]
  | .ovr s a X n => by simp only [Wd.norm,Wd.has,norm_has _ a]
  | .nst s a b c => by
    simp only [Wd.norm,Wd.has,hiW_has,norm_has X a,norm_has X b,norm_has X c,Bool.or_assoc]
  | .hi s w N => by
    rw [Wd.norm]; split
    · simp only [Wd.has,hiW_has,norm_has X w]
    · simp only [Wd.has,norm_has X w]
  | .mk s w p v => by
    rw [Wd.norm]; split <;> simp only [Wd.has,norm_has X w]
  | .one s => rfl
  | .put s X => rfl
  | .sm s X n => rfl

theorem hiW_over {s : Sp} (hs : P s) : ∀ (m : ℕ) (w : Wd), w.Over P Q → (hiW s m w).Over P Q
  | 0, w, h => by cases w <;> exact ⟨hs,h⟩
  | m+1, w, h => by
    cases w with
    | cat a b => exact ⟨hs,h.1,hiW_over hs m b h.2⟩
    | _ => exact ⟨hs,h⟩

theorem norm_over : ∀ e : Wd, e.Over P Q → e.norm.Over P Q
  | .cat a b, h => by rw [Wd.norm]; exact ⟨norm_over a h.1,norm_over b h.2⟩
  | .cap s a, h => by rw [Wd.norm]; exact ⟨h.1,norm_over a h.2⟩
  | .inn s a, h => by rw [Wd.norm]; exact ⟨h.1,norm_over a h.2⟩
  | .ptr s a b, h => by rw [Wd.norm]; exact ⟨h.1,h.1,norm_over a h.2.1,norm_over b h.2.2⟩
  | .ovr s a X n, h => by rw [Wd.norm]; exact ⟨h.1,norm_over a h.2⟩
  | .nst s a b c, h => by
    rw [Wd.norm]
    exact ⟨h.1,hiW_over h.1 1 _ ⟨norm_over a h.2.1,norm_over b h.2.2.1,norm_over c h.2.2.2⟩⟩
  | .hi s w N, h => by
    rw [Wd.norm]; split
    · exact ⟨h.1,hiW_over h.1 _ _ (norm_over w h.2)⟩
    · exact norm_over w h.2
  | .mk s w p v, h => by
    rw [Wd.norm]; split
    · exact ⟨h.1,norm_over w h.2⟩
    · exact norm_over w h.2
  | .one s, h => h
  | .put s X, h => h
  | .sm s X n, h => h

theorem san_shut (e : Wd) (h : e.San A) : e.norm.shut = e.shut := by
  cases e with
  | hi s w N => rw [Wd.San] at h; rw [Wd.norm,if_pos h.1]; rfl
  | mk s w p v => rw [Wd.San] at h; rw [Wd.norm,if_pos h.1]; rfl
  | _ => rfl

theorem san_fin (k : SKey) : ∀ e : Wd, e.San A → e.norm.fin k = e.fin k
  | .cat a b, h => by rw [Wd.San] at h; rw [Wd.norm,Wd.fin,Wd.fin,san_fin k b h.2]
  | .hi s w N, h => by rw [Wd.San] at h; rw [Wd.norm,if_pos h.1,Wd.fin,Wd.fin]
  | .mk s w p v, h => by rw [Wd.San] at h; rw [Wd.norm,if_pos h.1,Wd.fin,Wd.fin]
  | .cap _ _, _ => by rw [Wd.norm,Wd.fin,Wd.fin]
  | .inn _ _, _ => by rw [Wd.norm,Wd.fin,Wd.fin]
  | .ptr _ _ _, _ => by rw [Wd.norm,Wd.fin,Wd.fin]
  | .ovr _ _ _ _, _ => by rw [Wd.norm,Wd.fin,Wd.fin]
  | .nst _ _ _ _, _ => by rw [Wd.norm,Wd.fin,Wd.fin]
  | .one _, _ => rfl
  | .put _ _, _ => rfl
  | .sm _ _ _, _ => rfl

/-! ## The same amount in the same step -/

/-- A plain word that may replace `e` in the step `k`. -/
structure Swap (D : Desc) (k : SKey) (c : Cnf) (e e' : Wd) : Prop where
  plain : e'.Plain
  den : e'.den = e.den
  has : ∀ X, e'.has X = e.has X
  shut : e'.shut = e.shut
  inc : e'.inc D k = some c
  fin : e.fin k = true → e'.fin k = true
  keep : ∀ P Q, e.Over P Q → e'.Over P Q

theorem TopL.agree {e0 : Wd} {c' : Cnf} (t : TopL D e0 e' s k' c') (de : e'.den = e.den) (ok : D.Ok)
    (at' : AtT D.rank j) (g : KGoodS k) (jl : Jumps L (fnS k)) (u : UpOK D (e.inc D) k c)
    (h : e.inc D k = some c) : e'.inc D k = some c ∧ (c.isEmpty ≠ true → k' = k) := by
  obtain ⟨g',j'⟩ := s.jumps t.key
  rcases slt_total g g' with l|rfl|l
  · have q := Wd.inc_unique ok g' j' at' (u.up k' g' l) t.inc (by rw [de])
    exact absurd (by rw [q]; rfl) t.sum.ne
  · have q := Wd.inc_unique ok g jl at' h t.inc (by rw [de])
    exact ⟨by rw [← q]; exact t.inc,fun _ => rfl⟩
  · have q := Wd.inc_unique ok g jl at' h (t.low k g l) (by rw [de])
    exact ⟨by rw [← q]; exact t.low k g l,fun ne => absurd (by rw [← q]; rfl) ne⟩

theorem abs_fin {k1 : SKey} {c1 : Cnf} (g : KGoodS k) (hk : s.key = some k1) (h : absorbS D k k1 c1 = some c)
    (f : (s.key.map (sameS k)).getD false = true) (ne : c1.isEmpty ≠ true) : c.isEmpty ≠ true := by
  rw [key_fin hk] at f
  obtain rfl := sameS_eq g (s.jumps hk).1 f
  rw [absorbS_same g] at h
  obtain rfl := Option.some.inj h
  exact ne

/-- A closed row marked with the step `k` has an amount there that is not zero. -/
theorem shut_ne (g : KGoodS k) (sh : e.shut = true) (h : e.inc D k = some c) (f : e.fin k = true) :
    c.isEmpty ≠ true := by
  cases e with
  | one s => cases sh
  | put s X => cases sh
  | sm s X n => cases sh
  | cat a b => cases sh
  | cap s a =>
    rw [Wd.inc] at h; rw [Wd.fin] at f
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => exact abs_fin g hk h f (ne_mul ne _)
  | inn s a =>
    rw [Wd.inc] at h; rw [Wd.fin] at f
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => exact abs_fin g hk h f (ne_mul ne _)
  | ptr s a b =>
    rw [Wd.inc] at h; rw [Wd.fin] at f
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => exact abs_fin g hk h f (ne_mul ne _)
  | ovr s a X n =>
    rw [Wd.inc] at h; rw [Wd.fin] at f
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => exact abs_fin g hk h f (ne_mul (not_or.mp ne).1 _)
  | nst s a b d =>
    rw [Wd.inc] at h; rw [Wd.fin] at f
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => exact abs_fin g hk h f (ne_mul ne _)
  | hi s w N =>
    rw [Wd.inc] at h; rw [Wd.fin] at f
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => exact abs_fin g hk h f (ne_mul (not_or.mp ne).1 _)
  | mk s w p v =>
    rw [Wd.inc] at h; rw [Wd.fin] at f
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k1,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => exact abs_fin g hk h f (ne_mul ne _)

/-- One piece of a word. The last step may change unless the piece is closed. -/
theorem amount_piece (ok : D.Ok) (at' : AtT D.rank j) (g : KGoodS k) (jl : Jumps L (fnS k)) (e : Wd)
    (sm : e.San (lowA D)) (h : e.inc D k = some c) : ∃ e' : Wd, e'.Plain ∧ e'.den = e.den ∧ (∀ X, e'.has X = e.has X) ∧
      e'.shut = e.shut ∧ e'.inc D k = some c ∧ (e.shut = true → e.fin k = true → e'.fin k = true) ∧
        ∀ P Q, e.Over P Q → e'.Over P Q := by
  have n := san_ok e sm
  obtain ⟨e',s,k',c',t,pl⟩ := low_top e.norm n.fine (norm_plain e)
  have de : e'.den = e.den := t.den.trans (funext n.den)
  obtain ⟨i,q⟩ := t.agree de ok at' g jl (inc_up e g h sm) h
  refine ⟨e',pl,de,fun X => (t.has X).trans (norm_has X e),t.shut.trans (san_shut e sm),i,fun sh f => ?_,
    fun P Q h => (t.keep P Q (norm_over e h)).1⟩
  obtain rfl := q (shut_ne g sh h f)
  exact (t.one ((san_shut e sm).trans sh)).1

/-- **The same rows, the same amount, no `ptr`, `nst`, `hi`**, over a base that bounds the parts and letters. -/
theorem amount_plain (ok : D.Ok) (at' : AtT D.rank j) (g : KGoodS k) (jl : Jumps L (fnS k)) : ∀ (e : Wd) {c : Cnf},
    e.San (lowA D) → e.inc D k = some c → ∃ e', Swap D k c e e' := by
  have closed : ∀ (e : Wd) {c : Cnf}, e.shut = true → e.San (lowA D) → e.inc D k = some c → ∃ e', Swap D k c e e' :=
    fun e c sh sm h => by
      obtain ⟨e',a1,a2,a3,a4,a5,a6,a7⟩ := amount_piece ok at' g jl e sm h
      exact ⟨e',a1,a2,a3,a4,a5,a6 sh,a7⟩
  intro e
  induction e using Wd.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True) with
  | leaf => trivial
  | src => trivial
  | stub => trivial
  | row => trivial
  | big => trivial
  | eps => trivial
  | ins => trivial
  | one s => exact fun _ h => ⟨.one s,trivial,rfl,fun _ => rfl,rfl,h,id,fun _ _ => id⟩
  | put s X => exact fun _ h => ⟨.put s X,trivial,rfl,fun _ => rfl,rfl,h,id,fun _ _ => id⟩
  | sm s X n => exact fun _ h => ⟨.sm s X n,trivial,rfl,fun _ => rfl,rfl,h,id,fun _ _ => id⟩
  | cat a b _ ih =>
    intro c sm h
    rw [Wd.San] at sm
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a',a1,a2,a3,a4,a5,a6,a7⟩ := amount_piece ok at' g jl a sm.1 hx
    obtain ⟨b',t⟩ := ih sm.2 hy
    exact ⟨.cat a' b',⟨a1,t.plain⟩,by rw [Wd.den,Wd.den,a2,t.den],fun X => by rw [Wd.has,Wd.has,a3,t.has],rfl,
      by rw [Wd.inc,a5,Option.bind_some,t.inc]; rfl,fun f => by rw [Wd.fin] at f ⊢; exact t.fin f,
      fun P Q h => ⟨a7 P Q h.1,t.keep P Q h.2⟩⟩
  | cap s a => exact fun sm h => closed _ rfl sm h
  | inn s a => exact fun sm h => closed _ rfl sm h
  | ptr s a b => exact fun sm h => closed _ rfl sm h
  | ovr s a X n => exact fun sm h => closed _ rfl sm h
  | nst s a b d => exact fun sm h => closed _ rfl sm h
  | hi s w N => exact fun sm h => closed _ rfl sm h
  | mk s w p v => exact fun sm h => closed _ rfl sm h

/-! ## Words without `nst` and `hi` -/

/-- Neither `nst` nor `hi`; `ptr` is allowed. -/
def Wd.Soft : Wd → Prop
  | .cat a b => a.Soft ∧ b.Soft
  | .cap _ a => a.Soft
  | .inn _ a => a.Soft
  | .ptr _ a b => a.Soft ∧ b.Soft
  | .ovr _ a _ _ => a.Soft
  | .mk _ w _ _ => w.Soft
  | .nst _ _ _ _ => False
  | .hi _ _ _ => False
  | _ => True

/-- A closing and a row to its cut multiply by `ω^ω`. -/
theorem mul_ptr (c : Cnf) : cnfMulPow (cnfMulPow c nOne) (rpN 0 0) = cnfMulPow c omegaNote := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · rfl
  have p : (0:NONote) < rpN 0 0 := small_pos (rpN_ne 0 0)
  rw [cnfMulPow,if_pos nOne_pos,cnfMulPow,if_pos p,cnfMulPow,if_pos omega_pos_note]
  have q : e + nOne + rpN 0 0 = e + omegaNote := note_inj (by
    rw [NONote.repr_add,NONote.repr_add,NONote.repr_add,rpN_repr,omegaNote_repr,nOne_repr,add_assoc]
    simp [twr])
  rw [q]

/-- **`ptr` is not needed, with the same amount over every base.** -/
theorem soft_amount (D : Desc) : ∀ (e : Wd) {k : SKey} {c : Cnf}, e.Soft → e.San A → e.inc D k = some c →
    e.norm.inc D k = some c
  | .one _, _, _, _, _, h => h
  | .put _ _, _, _, _, _, h => h
  | .sm _ _ _, _, _, _, _, h => h
  | .cat a b, k, c, q, sm, h => by
    rw [Wd.San] at sm
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.norm,Wd.inc,soft_amount D a q.1 sm.1 hx,Option.bind_some,soft_amount D b q.2 sm.2 hy]; rfl
  | .cap s a, k, c, q, sm, h => by
    rw [Wd.San] at sm
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.norm,Wd.inc,hk,Option.bind_some,soft_amount D a q sm hx]; exact h
  | .inn s a, k, c, q, sm, h => by
    rw [Wd.San] at sm
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.norm,Wd.inc,hk,Option.bind_some,soft_amount D a q sm hx]; exact h
  | .ovr s a X n, k, c, q, sm, h => by
    rw [Wd.San] at sm
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.norm,Wd.inc,hk,Option.bind_some,soft_amount D a q sm.2 hx]; exact h
  | .ptr s a b, k, c, q, sm, h => by
    rw [Wd.San] at sm
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have i : (Wd.cap s (.cat a.norm b.norm)).inc D k' = some (cnfMulPow (cnfAdd x y) nOne) := by
      rw [Wd.inc,hk,Option.bind_some,Wd.inc,soft_amount D a q.1 sm.1 hx,Option.bind_some,
        soft_amount D b q.2 sm.2 hy,Option.map_some,Option.bind_some,if_neg ne,absorbS_same (s.jumps hk).1]
    have dd : (Wd.cap s (.cat a.norm b.norm)).dS [.c] = some (0,0) := by simp [Wd.dS,Wd.dep]
    rw [Wd.norm,Wd.inc,dd,Option.bind_some,hk,Option.bind_some,i,Option.bind_some,if_neg (ne_mul ne _),mul_ptr]
    exact h
  | .mk s w p v, k, c, q, sm, h => by
    have n := san_ok w (by rw [Wd.San] at sm; exact sm.2)
    rw [Wd.San] at sm
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.norm,if_pos sm.1,Wd.inc,(n.dS p m hm).1,Option.bind_some,hk,Option.bind_some,
      soft_amount D w q sm.2 hx]; exact h
  | .nst _ _ _ _, _, _, q, _, _ => absurd q id
  | .hi _ _ _, _, _, q, _, _ => absurd q id

/-- The conditions on the shape come with the amount. -/
theorem inc_san_all : ∀ (e : Wd) {k : SKey} {c : Cnf}, e.inc D k = some c → e.San fun _ => True
  | .one _, _, _, _ => trivial
  | .put _ _, _, _, _ => trivial
  | .sm _ _ _, _, _, _ => trivial
  | .cat x y, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨inc_san_all x hx,inc_san_all y hy⟩
  | .cap s a, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact inc_san_all a hc
  | .inn s a, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact inc_san_all a hc
  | .ptr s x y, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨inc_san_all x hx,inc_san_all y hy⟩
  | .ovr s a X n, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => rw [Wd.San]; exact ⟨⟨f,hf,(not_or.mp ne).2⟩,inc_san_all a hc⟩
  | .nst s x y z, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hz,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨⟨inc_san_all x hx,inc_san_all y hy⟩,inc_san_all z hz⟩
  | .hi s w n, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne => rw [Wd.San]; exact ⟨not_not.mp (not_or.mp ne).2,inc_san_all w hc⟩
  | .mk s w p v, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.San]; exact ⟨by rw [hm]; rfl,inc_san_all w hc⟩

theorem soft_swap {e : Wd} (q : e.Soft) (h : e.inc D k = some c) : Swap D k c e e.norm := by
  have sm := inc_san_all e h
  exact ⟨norm_plain e,funext (san_ok e sm).den,fun X => norm_has X e,san_shut e sm,soft_amount D e q sm h,
    fun f => (san_fin k e sm).trans f,fun P Q o => norm_over e o⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

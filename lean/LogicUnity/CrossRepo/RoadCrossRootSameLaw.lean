import LogicUnity.CrossRepo.RoadCrossRootRepLaw

/-!
# CROSS-ROOT: words and rows between the rows to one cut

After a marked word comes a list of posts: a word, or a row to the cut or to an enclosing start. Then more
rows to the cut. `Moves.same`: with `h` the action of everything before those last rows, they add
`ω^...^ω^m` closings of `h`, where `m` counts all rows to the cut, also the earlier ones.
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
variable {k j N : ℕ} {rs : List ℕ} {f g u : O → O} {x y z e : O} {I : ℕ → List Itm}

abbrev Post := ℕ ⊕ Mw

def poP : List Post → Pc → Pc
  | [], V => V
  | .inl t::l, V => poP l (rowP t V)
  | .inr c::l, V => poP l (cmp V (wordP c.1.1))
noncomputable def poF (k : ℕ) : List Post → Sem (k+1) → Sem (k+1)
  | [], F => F
  | .inl t::l, F => poF k l (rt k t F)
  | .inr c::l, F => poF k l (fun x => upw k c.1.2 (F x))
def poR (st : List ℕ) : List Post → ℕ → Pat
  | [], _ => []
  | .inl t::l, p => nodeRow (st.getD t 0) p :: poR st l (p+1)
  | .inr c::l, p => c.1.1 p ++ poR st l (p+(c.1.1 p).length)

theorem Mv.posts : ∀ {l : List Post} {V : Pc} {F : Sem (k+1)}, (∀ t, .inl t ∈ l → t ≤ k) → Mv k V F →
    Mv k (poP l V) (poF k l F)
  | [], _, _, _, h => h
  | .inl t::l, _, _, q, h => Mv.posts (l:=l) (fun s m => q s (List.mem_cons_of_mem _ m))
      (Mv.rowTo (q t List.mem_cons_self) h)
  | .inr c::l, _, _, q, h => Mv.posts (l:=l) (fun s m => q s (List.mem_cons_of_mem _ m))
      (h.comp (Mv.word c.2 k))

theorem poP_rows : ∀ (l : List Post) (V : Pc) (rs : List ℕ) (i : ℕ), poP l V rs i =
    V rs i ++ poR (i::rs) l (i+(V rs i).length)
  | [], V, rs, i => by rw [poP,poR,List.append_nil]
  | .inl t::l, V, rs, i => by
    rw [poP,poP_rows l,poR,rowP,List.length_append,List.append_assoc,← Nat.add_assoc]; rfl
  | .inr c::l, V, rs, i => by
    rw [poP,poP_rows l,poR,cmp,wordP,List.length_append,List.append_assoc,← Nat.add_assoc]

/-! ## Every part stays below the whole action -/

/-- First: the action goes up, and keeps what is above `c`. Second: it goes above `c`. -/
def SD (c : O → O) : (j : ℕ) → Sem (j+1) → Prop × Prop
  | 0, F => (Nice F,∀ r, c r ≤ F r)
  | j+1, F => (∀ T, (SD c j T).1 → (SD c j (F T)).1 ∧ ((SD c j T).2 → (SD c j (F T)).2),
      ∀ T, (SD c j T).1 → (SD c j (F T)).2)

/-- An operation that keeps both. -/
def Keep (c : O → O) (j : ℕ) (A : Sem (j+1) → Sem (j+1)) : Prop :=
  ∀ F, (SD c j F).1 → (SD c j (A F)).1 ∧ ((SD c j F).2 → (SD c j (A F)).2)

section
variable {c : O → O}

theorem Keep.up {A : (k : ℕ) → Sem (k+1) → Sem (k+1)} {B : Sem (j+1) → Sem (j+1)} (h : Keep c j B)
    (e : ∀ F T, A (j+1) F T = B (F T)) : Keep c (j+1) (A (j+1)) := fun F q =>
  ⟨fun T t => by
      rw [e]; obtain ⟨a,b⟩ := q T t; obtain ⟨a',b'⟩ := h _ a; exact ⟨a',fun s => b' (b s)⟩,
    fun d T t => by rw [e]; exact (h _ (q T t).1).2 (d T t)⟩

theorem keep_word (ng : Nice g) : ∀ j, Keep c j (fun F => (fun x => upw j g (F x) : Sem (j+1)))
  | 0 => fun F q => ⟨q.comp ng,fun d r => (d r).trans (ng.le _)⟩
  | j+1 => Keep.up (A:=fun j F => (fun x => upw j g (F x) : Sem (j+1))) (keep_word ng j) fun _ _ => rfl

theorem SD.sup : ∀ {j : ℕ} {F : ℕ → Sem (j+1)}, (∀ n, (SD c j (F n)).1) →
    (SD c j (supS F)).1 ∧ ((∀ n, (SD c j (F n)).2) → (SD c j (supS F)).2)
  | 0, F, h => ⟨⟨fun _ _ l => Ordinal.iSup_le fun n => ((h n).mono l).trans
        (Ordinal.le_iSup (fun n => (F n _ : O)) n),fun r => ((h 0).le r).trans
          (Ordinal.le_iSup (fun n => (F n r : O)) 0)⟩,
      fun d r => (d 0 r).trans (Ordinal.le_iSup (fun n => (F n r : O)) 0)⟩
  | j+1, F, h => ⟨fun T t => ⟨(SD.sup (F:=fun n => F n T) fun n => (h n T t).1).1,
        fun d => (SD.sup (F:=fun n => F n T) fun n => (h n T t).1).2 fun n => (h n T t).2 d⟩,
      fun d T t => (SD.sup (F:=fun n => F n T) fun n => (h n T t).1).2 fun n => d n T t⟩

theorem keep_lim : ∀ j, Keep c j limS
  | 0 => fun F q => ⟨Nice.lim q,fun d r => (d r).trans (Nice.lim_ge q r)⟩
  | j+1 => fun F q => by
    have it : ∀ T, (SD c j T).1 → ∀ n : ℕ, (SD c j (F^[n] T)).1 ∧ ((SD c j T).2 → (SD c j (F^[n] T)).2) :=
      fun T t n => by
        induction n with
        | zero => exact ⟨t,fun d => d⟩
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨(q _ ih.1).1,fun d => (q _ ih.1).2 (ih.2 d)⟩
    refine ⟨fun T t => ⟨(SD.sup (F:=fun n => F^[2^(n+1)] T) fun n => (it T t _).1).1,fun d =>
      (SD.sup (F:=fun n => F^[2^(n+1)] T) fun n => (it T t _).1).2 fun n => (it T t _).2 d⟩,
      fun d T t => (SD.sup (F:=fun n => F^[2^(n+1)] T) fun n => (it T t _).1).2 fun n => ?_⟩
    obtain ⟨s,hs,_⟩ := pick n
    rw [hs,Function.iterate_succ_apply']
    exact d _ (it T t _).1

theorem keep_row : ∀ (t j : ℕ), Keep c j (rt j t)
  | 0, j => by
    have e : rt j 0 = limS := by funext F; cases j <;> rfl
    rw [e]; exact keep_lim j
  | t+1, 0 => fun _ q => ⟨q,fun d => d⟩
  | t+1, j+1 => Keep.up (A:=fun j => if j = 0 then id else match j with
      | 0 => id
      | j+1 => rt (j+1) (t+1)) (keep_row t j) fun _ _ => rfl

theorem keep_items (j : ℕ) : ∀ l : List Itm, Keep c j (tmF j l)
  | [] => fun _ q => ⟨q,fun d => d⟩
  | none::l => fun F q => by
    obtain ⟨a,b⟩ := keep_lim (c:=c) j F q
    obtain ⟨a',b'⟩ := keep_items j l _ a
    exact ⟨a',fun d => b' (b d)⟩
  | some w::l => fun F q => by
    obtain ⟨a,b⟩ := keep_word (c:=c) w.nice j F q
    obtain ⟨a',b'⟩ := keep_items j l _ a
    exact ⟨a',fun d => b' (b d)⟩

theorem keep_zq (I : ℕ → List Itm) : ∀ j, Keep c j (zq I j)
  | 0 => fun _ q => ⟨q,fun d => d⟩
  | j+1 => fun F q => ⟨fun T t => by
        obtain ⟨a,b⟩ := q T t
        obtain ⟨a1,b1⟩ := keep_items j (I j) _ a
        obtain ⟨a2,b2⟩ := keep_zq I j _ a1
        exact ⟨a2,fun d => b2 (b1 (b d))⟩,
      fun d T t => by
        obtain ⟨a1,b1⟩ := keep_items j (I j) _ (q T t).1
        exact (keep_zq I j _ a1).2 (b1 (d T t))⟩

theorem keep_posts (j : ℕ) : ∀ l : List Post, Keep c j (poF j l)
  | [] => fun _ q => ⟨q,fun d => d⟩
  | .inl t::l => fun F q => by
    obtain ⟨a,b⟩ := keep_row (c:=c) t j F q
    obtain ⟨a',b'⟩ := keep_posts j l _ a
    exact ⟨a',fun d => b' (b d)⟩
  | .inr w::l => fun F q => by
    obtain ⟨a,b⟩ := keep_word (c:=c) w.nice j F q
    obtain ⟨a',b'⟩ := keep_posts j l _ a
    exact ⟨a',fun d => b' (b d)⟩

/-- A word after anything is above that word. -/
theorem above_word (nc : Nice c) : ∀ {j : ℕ} {F : Sem (j+1)}, (SD c j F).1 →
    (SD c j (fun x => upw j c (F x) : Sem (j+1))).2
  | 0, F, q => fun r => nc.mono (q.le r)
  | j+1, F, q => fun T t => above_word nc (q T t).1

theorem sd_upw (ng : Nice g) : ∀ j, (SD c j (upw j g)).1
  | 0 => ng
  | j+1 => fun T t => keep_word ng j T t

theorem above_upw (nc : Nice c) : ∀ j, (SD c j (upw j c)).2
  | 0 => fun _ => le_rfl
  | j+1 => fun _ t => above_word nc t

theorem above_items (w : Mw) (j : ℕ) : ∀ {l : List Itm} {F : Sem (j+1)}, some w ∈ l → (SD w.1.2 j F).1 →
    (SD w.1.2 j (tmF j l F)).2
  | none::l, F, m, q => above_items w j (l:=l) ((List.mem_cons.mp m).resolve_left fun h => by cases h)
      (keep_lim j F q).1
  | some v::l, F, m, q => by
    rcases List.mem_cons.mp m with h|m
    · obtain rfl := Option.some.inj h
      exact (keep_items j l _ (keep_word w.nice j F q).1).2 (above_word w.nice q)
    · exact above_items w j (l:=l) m (keep_word v.nice j F q).1

theorem above_zq (w : Mw) : ∀ {j i : ℕ} {F : Sem (j+1)}, i < j → some w ∈ I i → (SD w.1.2 j F).1 →
    (SD w.1.2 j (zq I j F)).2
  | j+1, i, F, l, m, q => fun T t => by
    have a := (keep_items j (I j) _ (q T t).1).1
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · exact above_zq w l m a
    · exact (keep_zq I _ _ a).2 (above_items w _ m (q T t).1)

theorem above_posts (w : Mw) (j : ℕ) : ∀ {l : List Post} {F : Sem (j+1)}, .inr w ∈ l → (SD w.1.2 j F).1 →
    (SD w.1.2 j (poF j l F)).2
  | .inl t::l, F, m, q => above_posts w j (l:=l) ((List.mem_cons.mp m).resolve_left fun h => by cases h)
      (keep_row t j F q).1
  | .inr v::l, F, m, q => by
    rcases List.mem_cons.mp m with h|m
    · obtain rfl := Sum.inr.inj h
      exact (keep_posts j l _ (keep_word w.nice j F q).1).2 (above_word w.nice q)
    · exact above_posts w j (l:=l) m (keep_word v.nice j F q).1

theorem dn_above {a : ℕ → O → O} (na : ∀ j, Nice (a j)) : ∀ {k : ℕ} {F : Sem (k+1)}, (SD c k F).1 →
    Nice (dnF a k F) ∧ ((SD c k F).2 → ∀ r, c r ≤ dnF a k F r) ∧ ∀ i, i < k → a i = c → ∀ r, c r ≤ dnF a k F r
  | 0, _, q => ⟨q,fun d => d,fun _ l => absurd l (Nat.not_lt_zero _)⟩
  | k+1, F, q => by
    have s := sd_upw (c:=c) (na k) k
    obtain ⟨p,p',p''⟩ := dn_above na (q _ s).1
    refine ⟨p,fun d => p' (d _ s),fun i l e => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · exact p'' i l e
    · refine p' ((q _ s).2 ?_)
      rw [e]
      exact above_upw (e ▸ na i) i
end

/-! ## Values -/

section
variable (h : O → O) (a : ℕ → O → O)
/-- Adds `y` to everything that already completes the word. -/
def RQ : (j : ℕ) → Sem (j+2) → O → Prop
  | 0, F, y => ∀ (u : O → O) (e : O), (∀ r, powF h e r ≤ u r) → ∀ r, powF h (e+y) r ≤ F u r
  | j+1, F, y => (∀ (T : Sem (j+2)) (x : O), 0 < x → RL h a j T x → RL h a j (F T) (x*(ω:O)^y)) ∧
      ∀ T : Sem (j+2), RW h a j T → ∃ y', y ≤ 1+y' ∧ RL h a j (F T) ((ω:O)^y')
end

section
variable {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)

theorem RP.toQ : ∀ {j : ℕ} {F : Sem (j+2)}, RP h a j F → RQ h a j F 1
  | 0, _, q => q
  | j+1, _, q => ⟨fun T x hx hT => by rw [opow_one]; exact q.1 T x hx hT,
      fun T hT => ⟨0,by rw [add_zero],by rw [opow_zero]; exact q.2 T hT⟩⟩

theorem RQ.word (ng : ∀ r, r ≤ g r) : ∀ {j : ℕ} {F : Sem (j+2)} {y : O}, RQ h a j F y →
    RQ h a j (fun T => upw j g ∘ F T : Sem (j+2)) y
  | 0, _, _, q => fun u e hu r => (q u e hu r).trans (ng _)
  | j+1, _, _, q => ⟨fun T x hx hT => RL.word ng (q.1 T x hx hT),fun T hT => by
      obtain ⟨y',l,p⟩ := q.2 T hT; exact ⟨y',l,RL.word ng p⟩⟩

include m i
theorem RQ.rowTo : ∀ {t j : ℕ} {F : Sem (j+2)} {y : O}, t ≤ j → RQ h a j F y →
    RQ h a j (rt (j+1) (t+1) F) y
  | 0, 0, _, _, _, q => fun u e hu r => (powF_le m i le_self_add r).trans (lowN_clo m i (q u e hu) r)
  | t+1, 0, _, _, l, _ => absurd l (by omega)
  | t, j+1, _, _, l, q => ⟨fun T x hx hT => (q.1 T x hx hT).rowTo m i l (pow_pos hx),fun T hT => by
      obtain ⟨y',l',p⟩ := q.2 T hT; exact ⟨y',l',p.rowTo m i l (opow_pos _ omega0_pos)⟩⟩

theorem RQ.star : ∀ {j : ℕ} {F : Sem (j+2)} {y : O}, RQ h a j F y → RQ h a j (limS F) (y*ω)
  | 0, F, y, q => fun u e hu r => by
    have it : ∀ (n : ℕ) r, powF h (e+y*(n:O)) r ≤ (F^[n] u : O → O) r := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero,mul_zero,add_zero]; exact hu
      | succ n ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,← add_assoc]; exact q _ _ ih
    rw [← sup_steps,powF_sup m i]
    exact Ordinal.iSup_le fun n => (it _ r).trans
      (Ordinal.le_iSup (fun n : ℕ => ((F^[2^(n+1)] u : O → O) r : O)) n)
  | j+1, F, y, q => by
    have it : ∀ (T : Sem (j+2)) (x : O), 0 < x → RL h a j T x → ∀ n : ℕ,
        RL h a j (F^[n] T) (x*(ω:O)^(y*(n:O))) := fun T x hx hT n => by
      induction n with
      | zero => rw [Nat.cast_zero,mul_zero,opow_zero,mul_one]; exact hT
      | succ n ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,opow_add,← mul_assoc]
        exact q.1 _ _ (pow_pos hx) ih
    refine ⟨fun T x hx hT => ?_,fun T hT => ⟨y*ω,le_add_self,?_⟩⟩
    · rw [← sup_mul,sup_pow x hx]
      exact RL.sup m i (F:=fun n => F^[2^(n+1)] T) fun n => it T x hx hT _
    · obtain ⟨y',_,p⟩ := q.2 T hT
      refine RL.mono m i (opow_le_opow_right omega0_pos (sup_tail y)) ?_
      have e := sup_pow 1 zero_lt_one fun n : ℕ => y*((2^(n+1)-1 : ℕ) : O)
      simp only [one_mul] at e
      rw [e]
      refine RL.sup m i (F:=fun n => F^[2^(n+1)] T) fun n => ?_
      have s := it _ _ (opow_pos y' omega0_pos) p (2^(n+1)-1)
      rw [← Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel Nat.one_le_two_pow] at s
      exact s.mono m i (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.mpr (opow_pos y' omega0_pos)))

omit m i in
theorem sup_tail2 (y : O) : y*ω ≤ ⨆ n : ℕ, y*((2^(n+1)-2 : ℕ) : O) := by
  rw [← sup_mul]
  refine Ordinal.iSup_le fun n => le_trans ?_
    (Ordinal.le_iSup (fun n : ℕ => y*((2^(n+1)-2 : ℕ) : O)) (n+1))
  refine mul_le_mul_right (Nat.cast_le.mpr ?_) y
  have := pow_succ 2 (n+1)
  have := pow_succ 2 n
  have := Nat.one_le_two_pow (n:=n)
  omega

/-- The next row to the cut, after a pass that completes the word. -/
theorem RQ.close : ∀ {j : ℕ} {F : Sem (j+2)} {y : O}, RW h a j F → RQ h a j F y →
    RL h a j (limS F) (y*ω)
  | 0, F, y, w, q => by
    have s := q.star m i
    refine ⟨s,fun r => ?_⟩
    have it : ∀ (n : ℕ) r, powF h (y*(n:O)) r ≤ (F^[n+1] (a 0) : O → O) r := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero,mul_zero]; exact w.2
      | succ n ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one]; exact q _ _ ih
    refine (powF_le m i (sup_tail y) r).trans ?_
    rw [powF_sup m i]
    refine Ordinal.iSup_le fun n => ?_
    refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => ((F^[2^(n+1)] (a 0) : O → O) r : O)) n)
    have p := it (2^(n+1)-1) r
    rwa [Nat.sub_add_cancel Nat.one_le_two_pow] at p
  | j+1, F, y, w, q => by
    refine ⟨(q.star m i).1,?_⟩
    obtain ⟨y',_,p⟩ := q.2 _ w.2.2
    have it : ∀ n : ℕ, RL h a j (F^[n] (F (F (upw (j+1) (a (j+1)))))) ((ω:O)^y'*(ω:O)^(y*(n:O))) := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero,mul_zero,opow_zero,mul_one]; exact p
      | succ n ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,opow_add,← mul_assoc]
        exact q.1 _ _ (pow_pos (opow_pos _ omega0_pos)) ih
    refine ⟨y*ω,le_add_self,RL.mono m i (opow_le_opow_right omega0_pos (sup_tail2 y)) ?_⟩
    have e := sup_pow 1 zero_lt_one fun n : ℕ => y*((2^(n+1)-2 : ℕ) : O)
    simp only [one_mul] at e
    rw [e]
    refine RL.sup m i (F:=fun n => F^[2^(n+1)] (upw (j+1) (a (j+1)))) fun n => ?_
    obtain ⟨t,ht,_⟩ := pick n
    have s := it t
    rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply] at s
    rw [ht,Nat.add_sub_cancel]
    exact s.mono m i (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.mpr (opow_pos y' omega0_pos)))

theorem RW.rowTo : ∀ {t j : ℕ} {F : Sem (j+2)}, t ≤ j+1 → RW h a j F → RW h a j (rt (j+1) t F)
  | 0, _, _, _, q => q.star m i
  | 1, 0, _, _, q => ⟨fun u e hu r => (powF_le m i le_self_add r).trans (lowN_clo m i (q.1 u e hu) r),
      fun r => (powF_le m i le_self_add r).trans (lowN_clo m i q.2 r)⟩
  | t+2, 0, _, l, _ => absurd l (by omega)
  | t+1, j+1, _, l, q => ⟨fun T z hz hT => (q.1 T z hz hT).rowTo m i (Nat.le_of_succ_le_succ l) hz,
      fun T hT => RW.rowTo (Nat.le_of_succ_le_succ l) (q.2.1 T hT),
      RW.rowTo (Nat.le_of_succ_le_succ l) q.2.2⟩

theorem PW.rowTo : ∀ {t j : ℕ} {F : Sem (j+2)}, t ≤ j+1 → PW h a j F → PW h a j (rt (j+1) t F)
  | 0, _, _, _, q => q.star m i
  | 1, 0, _, _, q => fun u e hu r => (powF_le m i le_self_add r).trans (lowN_clo m i (q u e hu) r)
  | t+2, 0, _, l, _ => absurd l (by omega)
  | t+1, j+1, _, l, q => ⟨fun T z hz hT => (q.1 T z hz hT).rowTo m i (Nat.le_of_succ_le_succ l) hz,
      fun T hT => RW.rowTo m i (Nat.le_of_succ_le_succ l) (q.2.1 T hT),
      fun T hT => PW.rowTo (Nat.le_of_succ_le_succ l) (q.2.2 T hT)⟩

theorem PW.posts : ∀ {l : List Post} {j : ℕ} {F : Sem (j+2)}, (∀ t, .inl t ∈ l → t ≤ j+1) → PW h a j F →
    PW h a j (poF (j+1) l F)
  | [], _, _, _, q => q
  | .inl t::l, _, _, b, q => PW.posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n))
      (q.rowTo m i (b t List.mem_cons_self))
  | .inr c::l, _, _, b, q => PW.posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n)) (q.word c.2.le)

/-- The earlier rows to the cut. -/
def zp : List Post → ℕ
  | [] => 0
  | .inl 0::l => zp l+1
  | _::l => zp l

theorem RQ.posts : ∀ {l : List Post} {j n : ℕ} {F : Sem (j+2)}, (∀ t, .inl t ∈ l → t ≤ j+1) →
    RQ h a j F ((ω:O)^((n:ℕ):O)) → RQ h a j (poF (j+1) l F) ((ω:O)^((n+zp l : ℕ):O))
  | [], _, _, _, _, q => q
  | .inl 0::l, j, n, F, b, q => by
    have p := RQ.posts (l:=l) (n:=n+1) (F:=limS F) (fun s n => b s (List.mem_cons_of_mem _ n)) (by
      rw [Nat.cast_succ,opow_add,opow_one]; exact q.star m i)
    rw [zp,show n+(zp l+1) = n+1+zp l by omega]
    exact p
  | .inl (t+1)::l, j, n, F, b, q => RQ.posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n))
      (q.rowTo m i (Nat.le_of_succ_le_succ (b _ List.mem_cons_self)))
  | .inr c::l, j, n, F, b, q => RQ.posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n)) (q.word c.2.le)

omit m i in
theorem nat_up (n c : ℕ) : (ω:O)^((n:ℕ):O)*((c+1 : ℕ):O)+1 ≤ (ω:O)^((n:ℕ):O)*((c+1+1 : ℕ):O) := by
  rw [Nat.cast_succ (c+1),mul_add_one]
  exact (add_le_add_iff_left _).mpr (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos))

theorem RU.posts : ∀ {l : List Post} {j n c : ℕ} {F : Sem (j+2)}, (∀ t, .inl t ∈ l → t ≤ j+1) →
    (∀ w : Mw, .inr w ∈ l → ∀ r, w.1.2 r ≤ h r) → RU h j F ((ω:O)^((n:ℕ):O)*((c+1 : ℕ):O)) →
    ∃ c' : ℕ, RU h j (poF (j+1) l F) ((ω:O)^((n+zp l : ℕ):O)*((c'+1 : ℕ):O))
  | [], _, _, c, _, _, _, q => ⟨c,q⟩
  | .inl 0::l, j, n, c, F, b, d, q => by
    have s := q.star m i
    rw [mul_assoc,natCast_mul_omega0 (Nat.succ_pos c)] at s
    rw [zp,show n+(zp l+1) = n+1+zp l by omega]
    exact RU.posts (l:=l) (n:=n+1) (c:=0) (F:=limS F) (fun s n => b s (List.mem_cons_of_mem _ n))
      (fun s n => d s (List.mem_cons_of_mem _ n)) (by
        rw [Nat.cast_succ,opow_add,opow_one,Nat.zero_add,Nat.cast_one,mul_one]; exact s)
  | .inl (t+1)::l, j, n, c, F, b, d, q => RU.posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n))
      (fun s n => d s (List.mem_cons_of_mem _ n)) ((q.rowTo m i (Nat.le_of_succ_le_succ
        (b _ List.mem_cons_self)) (Order.one_le_iff_pos.mpr (mul_pos (opow_pos _ omega0_pos)
          (by exact_mod_cast Nat.succ_pos c)))).mono m i (nat_up n c))
  | .inr w::l, j, n, c, F, b, d, q => RU.posts (l:=l) (fun s n => b s (List.mem_cons_of_mem _ n))
      (fun s n => d s (List.mem_cons_of_mem _ n))
      ((q.word m i w.2.mono (d w List.mem_cons_self)).mono m i (nat_up n c))
end

/-- **The value**: `v+1` rows to the cut after any posts. -/
theorem same_value {a : ℕ → O → O} (na : ∀ j, Nice (a j)) (g : Mw) (N : ℕ) (cl : ∀ t, t ≤ N → none ∈ I t)
    (l : List Post) (lt : ∀ t, .inl t ∈ l → t ≤ N+1) (v : ℕ) :
    let F := poF (N+1) l (zq I (N+1) (upw (N+1) g.1.2))
    let h := dnF a (N+1) F
    dnF a (N+1) (seqF (N+1) (0::List.replicate v 0) F) = powF h (rpN N (zp l+v)).repr ∧
      (∀ r, g.1.2 r ≤ h r) ∧ (∀ i, i < N+1 → ∀ r, a i r ≤ h r) ∧
      (∀ i, i < N+1 → ∀ c : Mw, some c ∈ I i → ∀ r, c.1.2 r ≤ h r) ∧
      ∀ c : Mw, .inr c ∈ l → ∀ r, c.1.2 r ≤ h r := by
  intro F h
  have s0 : ∀ c, (SD c (N+1) (zq I (N+1) (upw (N+1) g.1.2))).1 := fun c =>
    (keep_zq I _ _ (sd_upw g.nice _)).1
  have sF : ∀ c, (SD c (N+1) F).1 := fun c => (keep_posts _ l _ (s0 c)).1
  have gh : ∀ r, g.1.2 r ≤ h r := (dn_above na (sF g.1.2)).2.1
    ((keep_posts _ l _ (s0 _)).2 ((keep_zq I _ _ (sd_upw g.nice _)).2 (above_upw g.nice _)))
  have ah : ∀ i, i < N+1 → ∀ r, a i r ≤ h r := fun i q => (dn_above na (sF (a i))).2.2 i q rfl
  have ih : ∀ i, i < N+1 → ∀ c : Mw, some c ∈ I i → ∀ r, c.1.2 r ≤ h r := fun i q c e =>
    (dn_above na (sF c.1.2)).2.1 ((keep_posts _ l _ (s0 _)).2 (above_zq c q e (sd_upw g.nice _)))
  have ph : ∀ c : Mw, .inr c ∈ l → ∀ r, c.1.2 r ≤ h r := fun c e =>
    (dn_above na (sF c.1.2)).2.1 (above_posts c _ e (s0 _))
  refine ⟨?_,gh,ah,ih,ph⟩
  have nh := (dn_above na (sF id)).1
  have m : Monotone h := nh.mono
  have i : ∀ r, r ≤ h r := nh.le
  have w : RW h a N F := RW.of (fun j => (na j).le) (PW.posts m i lt (PW.zq m i I (PW.alone g.2.le)))
    fun _ => le_rfl
  have q := RQ.posts (a:=a) m i (l:=l) (n:=0) lt (F:=zq I (N+1) (upw (N+1) g.1.2)) (by
    rw [Nat.cast_zero,opow_zero]; exact (RP.start m i I g.2.le cl).toQ)
  have p := RQ.close m i w q
  have rl : ∀ t ∈ List.replicate v 0, t ≤ N+1 := fun t e => by
    rw [List.eq_of_mem_replicate e]; exact Nat.zero_le _
  have low := seq_low m i (List.replicate v 0) (n:=0+zp l+1) (a:=a) rl (F:=limS F) (by
    rw [Nat.cast_succ (0+zp l),opow_add,opow_one]; exact p)
  have up0 := RU.few m i I (fun t e => ih t (Nat.lt_succ_of_le e)) (RU.alone m i g.2.mono gh (j:=N))
  obtain ⟨c1,up1⟩ := RU.posts m i (l:=l) (n:=0) (c:=cq I (N+1)) lt ph (by
    rw [Nat.cast_zero,opow_zero,one_mul,Nat.add_comm,Nat.cast_add,Nat.cast_one]; exact up0)
  have last : (0::List.replicate v 0).getLastD 1 = 0 := by
    rw [← List.replicate_succ,List.getLastD_eq_getLast?,List.getLast?_replicate]; simp
  have rl' : ∀ t ∈ 0::List.replicate v 0, t ≤ N+1 := fun t e =>
    (List.mem_cons.mp e).elim (fun e => e ▸ Nat.zero_le _) (rl t)
  obtain ⟨c',e,upp⟩ := seq_upp m i (0::List.replicate v 0) rl' up1
  obtain rfl := e last
  have z1 : zeros (List.replicate v 0) = v := by rw [zeros,List.count_replicate_self]
  rw [Nat.zero_add,Nat.zero_add,Nat.cast_one,mul_one,show zp l+zeros (0::List.replicate v 0) = zp l+v+1 by
    rw [zeros,List.count_cons_self,← zeros,z1]; omega] at upp
  rw [z1,show 0+zp l+1+v = zp l+v+1 by omega] at low
  have big : ω ≤ (ω:O)^((zp l+v+1 : ℕ):O) := by
    have p := opow_le_opow_right omega0_pos (show (1:O) ≤ ((zp l+v+1 : ℕ):O) by
      exact_mod_cast Nat.le_add_left 1 _)
    rwa [opow_one] at p
  rw [rpN_repr]
  funext r
  exact le_antisymm (dn_upp' m i (fun j => (na j).mono) (fun j l => ah j (Nat.lt_succ_of_le l)) upp r)
    (dn_low m i big low r)

/-- **Rows to one cut with words and other rows between.** -/
theorem Moves.same (n : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < n+1 → none ∈ (L i).2) (l : List Post)
    (lt : ∀ t, .inl t ∈ l → t ≤ n+1) (v : ℕ) {S : ℕ → Pat}
    (hS : ∀ j, S j = fr (n+1) L b.1.1 j ++ poR (opens n L j) l (j+(fr (n+1) L b.1.1 j).length)) :
    ∃ h : O → O, Moves S h ∧
      Moves (fun j => S j ++ rowsTo (ct (n+1) L j) (j+(S j).length) (v+1)) (powF h (rpN n (zp l+v)).repr) ∧
      ∀ c, (InL (n+1) L b c ∨ .inr c ∈ l) → ∀ r, c.1.2 r ≤ h r := by
  have na : ∀ i, Nice (L i).1.1.2 := fun i => (L i).1.nice
  have mw : ∀ i, Moves (L i).1.1.1 (L i).1.1.2 := fun i => (L i).1.2
  have B := Mv.posts lt (Mv.outer (fun i => (L i).2) (Mv.word b.2 (n+1)))
  obtain ⟨val,q1,s1,t1,u1⟩ := same_value (I:=fun i => (L i).2) na b n
    (fun t q => cl t (Nat.lt_succ_of_le q)) l lt v
  have rl' : ∀ t ∈ 0::List.replicate v 0, t ≤ n+1 := fun t e => by
    rw [← List.replicate_succ] at e; rw [List.eq_of_mem_replicate e]; exact Nat.zero_le _
  have e : ∀ j, S j = wdsS (fun i => (L i).1.1.1) n j ++ poP l
      (addQ (fun i => (L i).2) (n+1) (wordP b.1.1)) (flA (fun i => (L i).1.1.1) n j).reverse
        (ct (n+1) L j) := fun j => by
    have e : fr (n+1) L b.1.1 j = wdsS (fun i => (L i).1.1.1) n j ++
        addQ (fun i => (L i).2) (n+1) (wordP b.1.1) (flA (fun i => (L i).1.1.1) n j).reverse
          (ct (n+1) L j) := fr_flat b.1.1 n L j
    rw [hS,poP_rows,e,opens,List.append_assoc,List.length_append]
    congr 3
    rw [ct_st,stA]; omega
  refine ⟨dnF (fun i => (L i).1.1.2) (n+1)
    (poF (n+1) l (zq (fun i => (L i).2) (n+1) (upw (n+1) b.1.2))),?_,?_,?_⟩
  · refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) (dnP_mv mw B)
    rw [dnP_flat,← ct_st,e]
  · have p := dnP_mv mw (Mv.seq rl' B)
    rw [val] at p
    refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) p
    rw [dnP_flat,seqP_rows,← ct_st,← List.replicate_succ,rowsTo_tr,← List.append_assoc,← e]
    congr 2
    rw [e,List.length_append,ct_st,stA]; omega
  · rintro c ((rfl|⟨i,q,rfl|e⟩)|e) r
    · exact q1 r
    · exact s1 i q r
    · exact t1 i q c e r
    · exact u1 c e r

theorem poR_append (st : List ℕ) : ∀ (l l' : List Post) (p : ℕ),
    poR st (l ++ l') p = poR st l p ++ poR st l' (p+(poR st l p).length)
  | [], _, _ => rfl
  | .inl t::l, l', p => by
    rw [List.cons_append,poR,poR_append st l,poR,List.length_cons,List.cons_append,
      show p+((poR st l (p+1)).length+1) = p+1+(poR st l (p+1)).length by omega]
  | .inr c::l, l', p => by
    rw [List.cons_append,poR,poR_append st l,poR,List.length_append,List.append_assoc,Nat.add_assoc]

theorem poR_rows (a : ℕ) (st : List ℕ) : ∀ (n p : ℕ), poR (a::st) (List.replicate n (.inl 0)) p = rowsTo a p n
  | 0, _ => rfl
  | n+1, p => by rw [List.replicate_succ,poR,poR_rows a st n,rowsTo]; rfl

theorem zp_append : ∀ l l' : List Post, zp (l ++ l') = zp l+zp l'
  | [], l' => by rw [List.nil_append,zp,Nat.zero_add]
  | .inl 0::l, l' => by rw [List.cons_append,zp,zp,zp_append l]; omega
  | .inl (t+1)::l, l' => by rw [List.cons_append,zp,zp,zp_append l] <;> simp
  | .inr c::l, l' => by rw [List.cons_append,zp,zp,zp_append l] <;> simp

theorem zp_rows : ∀ n : ℕ, zp (List.replicate n (.inl 0)) = n
  | 0 => rfl
  | n+1 => by rw [List.replicate_succ,zp,zp_rows n]

/-- The outermost start is the last of the open starts. -/
theorem opens_last (n : ℕ) (L : ℕ → Lvl) (j : ℕ) : (opens n L j).getD (n+1) 0 = j := by
  have h : ∀ (n : ℕ) (w : ℕ → ℕ → Pat), (flA w n j).reverse.getD n 0 = j := fun n w => by
    cases n with
    | zero => rfl
    | succ n =>
      rw [flA,List.reverse_cons,List.getD_append_right _ _ _ _ (by rw [List.length_reverse,flA_length]),
        List.length_reverse,flA_length,Nat.sub_self]; rfl
  rw [opens,List.getD_cons_succ]
  exact h n _
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

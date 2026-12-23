import LogicUnity.CrossRepo.RoadCrossRootBasesPlay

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
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open CNam

variable {u v w a b c p q : CNam} {i j k m n l : ℕ} {s t : Multiset CNam} {P Q : Pat} {us : List CNam}

/-! ## Plays on names -/

/-- **A play on names.** One counter; a limit `u` becomes `u[k]` and the counter stays, `u+1` becomes `u` and the counter grows by 1. It ends when all names are 0. -/
inductive PlayN : Multiset CNam → ℕ → ℕ → Prop
  | done {s : Multiset CNam} (k : ℕ) : (∀ u ∈ s, u = 0) → PlayN s k k
  | lim {u : CNam} {s : Multiset CNam} {k n : ℕ} : u.kindC = .limit → PlayN (fs u k ::ₘ s) k n → PlayN (u ::ₘ s) k n
  | succ {u : CNam} {s : Multiset CNam} {k n : ℕ} : PlayN (u ::ₘ s) (k+1) n → PlayN ((u+1) ::ₘ s) k n

theorem coe_mid (l : List CNam) (u : CNam) (l' : List CNam) : ((l++u::l' : List CNam) : Multiset CNam) = u ::ₘ ((l++l' : List CNam) : Multiset CNam) := by
  rw [Multiset.cons_coe]; exact Multiset.coe_eq_coe.mpr List.perm_middle

/-- **The plays on tapes of the chain cones are the plays on the names of their ranks.** -/
theorem play_iff {l : List Pat} (h : List.Forall₂ Cn l us) : PlayT 0 0 l k n ↔ PlayN (us : Multiset CNam) k n := by
  constructor
  · intro p
    induction p generalizing us with
    | @done l k z =>
      refine .done k fun u m => ?_
      obtain ⟨vs,vs',rfl⟩ := List.append_of_mem (Multiset.mem_coe.mp m)
      obtain ⟨x,P,y,rfl,-,hP,-⟩ := forall_mid' h
      exact cn_zero hP (z P (by simp))
    | @step l P l' k n c p ih =>
      obtain ⟨vs,u,vs',rfl,x,y,z⟩ := forall_mid h
      obtain ⟨v,cv,g⟩ := cn_step y c k
      have := ih (forall_put x cv z)
      rw [coe_mid] at this ⊢
      rcases g with ⟨e,f,-⟩|⟨e,f,-⟩|⟨ku,e,f,-⟩
      · rwa [f,e] at this
      · rw [f] at this; rw [e]; exact .succ this
      · rw [f,e] at this; exact .lim ku this
  · intro p
    have rk : ∀ {l : List Pat} {us}, List.Forall₂ Cn l us → ∀ P ∈ l, Ranked P := by
      intro l us h P m
      obtain ⟨x,y,rfl⟩ := List.append_of_mem m
      obtain ⟨-,u,-,-,-,c,-⟩ := forall_mid h
      exact ⟨_,c.2⟩
    obtain ⟨acc,-⟩ := list_all l (rk h)
    induction acc generalizing us k n with
    | intro l _ ih =>
      by_cases H : ∃ P ∈ l, Raw.case P = .M ∨ Raw.case P = .del
      · obtain ⟨P,m,c'⟩ := H
        have c : Raw.case P ≠ .zero := by rcases c' with e|e <;> rw [e] <;> decide
        obtain ⟨x,y,rfl⟩ := List.append_of_mem m
        obtain ⟨vs,u,vs',rfl,hx,hP,hy⟩ := forall_mid h
        obtain ⟨v,cv,g⟩ := cn_step hP c k
        rcases g with ⟨e,f,-⟩|⟨-,-,e⟩|⟨-,-,-,e⟩
        · refine .step x y c (ih _ (.mk x y (rstep_call ⟨_,hP.2⟩ c k)) (forall_put hx cv hy) ?_)
          rw [f,e]; exact p
        · rw [e] at c'; rcases c' with e|e <;> cases e
        · rw [e] at c'; rcases c' with e|e <;> cases e
      push Not at H
      have pick : ∀ {u : CNam} {s : Multiset CNam}, (us : Multiset CNam) = u ::ₘ s → u ≠ 0 → ∃ x P y vs vs', l = x++P::y ∧ us = vs++u::vs' ∧ s = ((vs++vs' : List CNam) : Multiset CNam) ∧
          List.Forall₂ Cn x vs ∧ Cn P u ∧ List.Forall₂ Cn y vs' ∧ Raw.case P ≠ .zero := by
        intro u s e u0
        have m : u ∈ us := Multiset.mem_coe.mp (e ▸ Multiset.mem_cons_self u s)
        obtain ⟨vs,vs',rfl⟩ := List.append_of_mem m
        obtain ⟨x,P,y,rfl,hx,hP,hy⟩ := forall_mid' h
        rw [coe_mid] at e
        exact ⟨x,P,y,vs,vs',rfl,rfl,((Multiset.cons_inj_right u).mp e).symm,hx,hP,hy,fun c => u0 (cn_zero hP c)⟩
      generalize hs : (us : Multiset CNam) = s at p
      cases p with
      | done k z =>
        refine .done k fun P m => ?_
        by_contra c
        obtain ⟨x,y,rfl⟩ := List.append_of_mem m
        obtain ⟨vs,u,vs',rfl,hx,hP,hy⟩ := forall_mid h
        have u0 : u = 0 := z u (by rw [← hs]; simp)
        obtain ⟨v,-,g⟩ := cn_step hP c k
        rcases g with ⟨-,-,e⟩|⟨e,-⟩|⟨e,-⟩
        · rcases e with e|e
          exacts [(H P m).1 e,(H P m).2 e]
        · rw [u0] at e; exact succ_ne v e.symm
        · exact (limit_iff.mp e).1 u0
      | @lim u s _ _ ku p =>
        obtain ⟨x,P,y,vs,vs',rfl,rfl,rfl,hx,hP,hy,c⟩ := pick hs (limit_iff.mp ku).1
        obtain ⟨v,cv,g⟩ := cn_step hP c k
        rcases g with ⟨-,-,e⟩|⟨e,-⟩|⟨-,e,f,-⟩
        · rcases e with e|e
          exacts [absurd e (H P (by simp)).1,absurd e (H P (by simp)).2]
        · rw [e,kind_add_one] at ku; cases ku
        · refine .step x y c (ih _ (.mk x y (rstep_call ⟨_,hP.2⟩ c k)) (forall_put hx cv hy) ?_)
          rw [coe_mid,f,e]; exact p
      | @succ u s _ _ p =>
        obtain ⟨x,P,y,vs,vs',rfl,rfl,rfl,hx,hP,hy,c⟩ := pick hs (succ_ne u)
        obtain ⟨v,cv,g⟩ := cn_step hP c k
        rcases g with ⟨-,-,e⟩|⟨e,f,-⟩|⟨e,-⟩
        · rcases e with e|e
          exacts [absurd e (H P (by simp)).1,absurd e (H P (by simp)).2]
        · refine .step x y c (ih _ (.mk x y (rstep_call ⟨_,hP.2⟩ c k)) (forall_put hx cv hy) ?_)
          have : v = u := by have := congrArg (fun a => fs a 0) e; simpa only [fs_succ] using this.symm
          rw [coe_mid,f,this]; exact p
        · rw [kind_add_one] at e; cases e

theorem cn_tapes : ∀ us : List CNam, List.Forall₂ Cn (us.map tapeC) us
  | [] => .nil
  | u::us => .cons ⟨tapeC_cone u,tapeC_rank u⟩ (cn_tapes us)
theorem playN_ex (s : Multiset CNam) (k : ℕ) : ∃ n, PlayN s k n := by
  induction s using Quotient.inductionOn with
  | h us => exact ⟨_,(play_iff (cn_tapes us)).mp (play_max (cn_tapes us) k)⟩

/-- **The least final counter** over all plays. -/
noncomputable def leastC (s : Multiset CNam) (k : ℕ) : ℕ := sInf {n | PlayN s k n}
theorem leastC_play (s : Multiset CNam) (k : ℕ) : PlayN s k (leastC s k) := Nat.sInf_mem (playN_ex s k)
theorem leastC_le (h : PlayN s k n) : leastC s k ≤ n := Nat.sInf_le h
theorem leastC_eq (h : PlayN s k n) (g : ∀ m, PlayN s k m → n ≤ m) : leastC s k = n := le_antisymm (leastC_le h) (g _ (leastC_play s k))
/-- On tapes: `leastC` is the least final counter over all strategies. -/
theorem play_least {l : List Pat} (h : List.Forall₂ Cn l us) (k : ℕ) : IsLeast {n | PlayT 0 0 l k n} (leastC us k) :=
  ⟨(play_iff h).mpr (leastC_play _ _),fun _ p => leastC_le ((play_iff h).mp p)⟩

/-! ## Comparison of plays -/

theorem down_tail (d : Down k u w) (ne : w ≠ u) : Down k (fs u k) w := by
  rcases d.cases_head with rfl|⟨c,⟨_,rfl⟩,d⟩
  exacts [absurd rfl ne,d]
theorem step_le (l : i ≤ k) : Down k (fs u k) (fs u i) := by
  by_cases z : u = 0
  · rw [z,fs_zero,fs_zero]; exact .refl
  have d := step_up z l
  exact down_tail d (fs_lt z i).ne

/-- **Smaller names and a smaller counter end earlier.** If every name of `t` is passed by the descent with index `k` from the name of `s` that stands for it, and `j ≤ k`,
then for every play from `s` and `k` there is a play from `t` and `j` that ends earlier, by at least `k-j`. -/
theorem play_sim (p : PlayN s k n) : ∀ {t j}, Multiset.Rel (Down k) s t → j ≤ k → ∃ m, PlayN t j m ∧ m+(k-j) ≤ n := by
  induction p with
  | @done s k z =>
    intro t j r l
    refine ⟨j,.done j fun v m => ?_,by omega⟩
    obtain ⟨u,mu,d⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr r) m
    have := Down.le d
    rw [z u mu] at this; exact le_antisymm this (zero_le' _)
  | @lim u s k n ku p ih =>
    intro t j r l
    obtain ⟨v,t,d,r',rfl⟩ := Multiset.rel_cons_left.mp r
    by_cases e : v = u
    · obtain ⟨m,q,h⟩ := ih (.cons (step_le l) r') l
      rw [e]; exact ⟨m,.lim ku q,h⟩
    · exact ih (.cons (down_tail d e) r') l
  | @succ u s k n p ih =>
    intro t j r l
    obtain ⟨v,t,d,r',rfl⟩ := Multiset.rel_cons_left.mp r
    have up : Multiset.Rel (Down (k+1)) s t := r'.mono fun a _ b _ h => Down.mono (Nat.le_succ k) h
    by_cases e : v = u+1
    · obtain ⟨m,q,h⟩ := ih (.cons .refl up) (Nat.succ_le_succ l)
      rw [e]; exact ⟨m,.succ q,by omega⟩
    · have := down_tail d e
      rw [fs_succ] at this
      obtain ⟨m,q,h⟩ := ih (.cons (this.mono (Nat.le_succ k)) up) (l.trans (Nat.le_succ k))
      exact ⟨m,q,by omega⟩

theorem least_mono (r : Multiset.Rel (Down k) s t) (l : j ≤ k) : leastC t j+(k-j) ≤ leastC s k := by
  obtain ⟨m,q,h⟩ := play_sim (leastC_play s k) r l
  have := leastC_le q; omega
theorem rel_refl (s : Multiset CNam) : Multiset.Rel (Down k) s s := Multiset.rel_refl_of_refl_on fun _ _ => .refl

/-- **A limit step is always as good as any other.** -/
theorem least_lim (h : u.kindC = .limit) (s : Multiset CNam) (k : ℕ) : leastC (u ::ₘ s) k = leastC (fs u k ::ₘ s) k := by
  refine le_antisymm (leastC_le (.lim h (leastC_play _ _))) ?_
  have := least_mono (s:=u ::ₘ s) (t:=fs u k ::ₘ s) (k:=k) (.cons (step_up (limit_iff.mp h).1 le_rfl) (rel_refl s)) le_rfl
  omega

/-- **A finite rank can wait to the end**: it adds its number of steps. -/
theorem least_fin (i : ℕ) (s : Multiset CNam) (k : ℕ) : leastC (i • 1 ::ₘ s) k = leastC s k+i := by
  have up : ∀ i, PlayN (i • 1 ::ₘ s) k (leastC s k+i) := by
    intro i
    have key : ∀ {s k n}, PlayN s k n → PlayN (i • (1:CNam) ::ₘ s) k (n+i) := by
      intro s k n p
      induction p with
      | @done s k z =>
        induction i generalizing k with
        | zero => exact .done k fun u m => by rcases Multiset.mem_cons.mp m with e|m; exacts [e.trans (zero_nsmul _),z u m]
        | succ i ih => rw [succ_nsmul]; refine .succ ?_; have := ih (k+1); rwa [Nat.add_right_comm] at this
      | lim h _ ih => rw [Multiset.cons_swap] at ih ⊢; exact .lim h ih
      | succ _ ih => rw [Multiset.cons_swap] at ih ⊢; exact .succ ih
    exact key (leastC_play s k)
  refine leastC_eq (up i) fun n p => ?_
  suffices ∀ {S k n}, PlayN S k n → ∀ i s, S = i • (1:CNam) ::ₘ s → leastC s k+i ≤ n from this p i s rfl
  intro S k n p
  induction p with
  | @done S k z =>
    rintro i s rfl
    have i0 : i = 0 := by
      have := z _ (Multiset.mem_cons_self _ _)
      rw [ord_iff,ord_nsmul,ord_one,one_mul,ord_zero] at this
      exact_mod_cast this
    have := leastC_le (.done (s:=s) k fun u m => z u (Multiset.mem_cons_of_mem m))
    omega
  | @lim u S k n h p ih =>
    intro i s e
    rcases Multiset.cons_eq_cons.mp e with ⟨rfl,-⟩|⟨-,r,rfl,rfl⟩
    · exfalso
      cases i with
      | zero => rw [zero_nsmul] at h; exact (limit_iff.mp h).1 rfl
      | succ i => rw [succ_nsmul,kind_add_one] at h; cases h
    · have := ih i _ (Multiset.cons_swap _ _ _)
      rw [least_lim h]; exact this
  | @succ u S k n p ih =>
    intro i s e
    rcases Multiset.cons_eq_cons.mp e with ⟨e',rfl⟩|⟨-,r,rfl,rfl⟩
    · cases i with
      | zero => rw [zero_nsmul] at e'; exact absurd e' (succ_ne u)
      | succ i =>
        rw [succ_nsmul] at e'
        have e : u = i • 1 := by have := congrArg (fun a => fs a 0) e'; simpa only [fs_succ] using this
        have a := ih i S (by rw [e])
        have b := least_mono (rel_refl (k:=k+1) S) (Nat.le_succ k)
        omega
    · have := ih i _ (Multiset.cons_swap _ _ _)
      have h := leastC_le (.succ (leastC_play (u ::ₘ r) (k+1)))
      omega

/-- `w` is finite, or `b` plus at least `m`. -/
def Tail (b : CNam) (m : ℕ) (w : CNam) : Prop := (∃ i : ℕ, w = i • 1) ∨ ∃ i : ℕ, m ≤ i ∧ w = b+i • 1

/-- **Ties, the shortest tail first.** All names are finite or `b+i` with the same limit `b`; `m` is the least such `i`. Then it is best to take away these `m` first. -/
theorem least_tie (hb : b.kindC = .limit) (h : ∀ w ∈ s, Tail b m w) (k : ℕ) : leastC ((b+m • 1) ::ₘ s) k = leastC (b ::ₘ s) (k+m) := by
  have up : ∀ (m : ℕ) (s : Multiset CNam) k n, PlayN (b ::ₘ s) (k+m) n → PlayN ((b+m • 1) ::ₘ s) k n := by
    intro m s
    induction m with
    | zero => intro k n p; rwa [zero_nsmul,add_zero]
    | succ m ih => intro k n p; rw [succ_nsmul,← add_assoc]; exact .succ (ih _ _ (by rwa [Nat.add_right_comm,Nat.add_assoc]))
  refine le_antisymm (leastC_le (up m s k _ (leastC_play _ _))) ?_
  suffices ∀ {S k n}, PlayN S k n → ∀ m s, S = (b+m • 1) ::ₘ s → (∀ w ∈ s, Tail b m w) → leastC (b ::ₘ s) (k+m) ≤ n from this (leastC_play _ _) m s rfl h
  have b0 := (limit_iff.mp hb).1
  have back : ∀ {u v : CNam}, u+1 = v+1 → u = v := fun e => by have := congrArg (fun a => fs a 0) e; simpa only [fs_succ] using this
  intro S k n p
  induction p with
  | @done S k z =>
    rintro m s rfl -
    have := z _ (Multiset.mem_cons_self _ _)
    exact absurd (le_antisymm (this ▸ le_add_right' b _) (zero_le' _)) b0
  | @lim u S k n h p ih =>
    intro m s e H
    cases m with
    | zero => rw [zero_nsmul,add_zero] at e; rw [Nat.add_zero,← e]; exact leastC_le (.lim h p)
    | succ m =>
      exfalso
      rcases Multiset.cons_eq_cons.mp e with ⟨rfl,-⟩|⟨-,r,rfl,rfl⟩
      · rw [succ_nsmul,← add_assoc,kind_add_one] at h; cases h
      · rcases H u (Multiset.mem_cons_self _ _) with ⟨i,rfl⟩|⟨i,g,rfl⟩
        · cases i with
          | zero => rw [zero_nsmul] at h; exact (limit_iff.mp h).1 rfl
          | succ i => rw [succ_nsmul,kind_add_one] at h; cases h
        · obtain ⟨i,rfl⟩ : ∃ i', i = i'+1 := ⟨i-1,by omega⟩
          rw [succ_nsmul,← add_assoc,kind_add_one] at h; cases h
  | @succ u S k n p ih =>
    intro m s e H
    cases m with
    | zero => rw [zero_nsmul,add_zero] at e; rw [Nat.add_zero,← e]; exact leastC_le (.succ p)
    | succ m =>
      rcases Multiset.cons_eq_cons.mp e with ⟨e',rfl⟩|⟨-,r,rfl,rfl⟩
      · rw [succ_nsmul,← add_assoc] at e'
        have := ih m S (by rw [back e']) fun w i => by
          rcases H w i with h|⟨i,g,h⟩
          exacts [.inl h,.inr ⟨i,by omega,h⟩]
        rwa [Nat.add_right_comm,Nat.add_assoc] at this
      · have rest : ∀ w ∈ r, Tail b (m+1) w := fun w i => H w (Multiset.mem_cons_of_mem i)
        have go : (Tail b (m+1) u) → leastC (b ::ₘ (u+1) ::ₘ r) (k+(m+1)) ≤ n := fun g => by
          have a := ih (m+1) (u ::ₘ r) (Multiset.cons_swap _ _ _) fun w i => by
            rcases Multiset.mem_cons.mp i with rfl|i
            exacts [g,rest w i]
          have c := leastC_play (u ::ₘ b ::ₘ r) (k+(m+1)+1)
          have d := leastC_le (.succ c)
          rw [Multiset.cons_swap,Multiset.cons_swap u b,show k+(m+1)+1 = k+1+(m+1) by omega] at d
          exact d.trans a
        rcases H (u+1) (Multiset.mem_cons_self _ _) with ⟨i,g⟩|⟨i,l,g⟩
        · cases i with
          | zero => rw [zero_nsmul] at g; exact absurd g (succ_ne u)
          | succ i => rw [succ_nsmul] at g; exact go (.inl ⟨i,back g⟩)
        · obtain ⟨i,rfl⟩ : ∃ i', i = i'+1 := ⟨i-1,by omega⟩
          rw [succ_nsmul,← add_assoc] at g
          have g := back g
          by_cases e : m+1 ≤ i
          · exact go (.inr ⟨i,e,g⟩)
          · obtain rfl : i = m := by omega
            have := ih i ((b+(i+1) • 1) ::ₘ r) (by rw [g]) fun w j => by
              rcases Multiset.mem_cons.mp j with rfl|j
              · exact .inr ⟨i+1,by omega,rfl⟩
              · rcases rest w j with h|⟨j,g,h⟩
                exacts [.inl h,.inr ⟨j,by omega,h⟩]
            rw [g,add_assoc,← succ_nsmul]
            rwa [Nat.add_right_comm,Nat.add_assoc] at this

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

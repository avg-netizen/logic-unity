import LogicUnity.CrossRepo.RoadCrossRootBasesPlay

/-!
# The least final counter of finitely many tapes

One counter, raised by rule 3 only; tapes of the chain cones. `PlayN` are the plays on the names of the ranks (`play_iff`), `leastC` the least final counter over all strategies (`play_least`).
* **`play_sim`**: smaller names (in the sense of the descent) and a smaller counter end earlier.
* **`least_lim`**: a limit step is always as good as any other. **`least_fin`**: finite ranks can wait to the end. **`least_tie`**: with the same limit part, the shortest tail comes first.
* **`least_total`**, **`least_copies`**, `least_upper`, `least_rows`: bounds. **`least_omega`**: the value for ranks `ω + m`.
* **`greedy_least`**: on names: some play that always moves a name whose last part is greatest attains the least final counter (on tapes: `greedy_tapes` in `WqoPlay`); `greedy_ties`: not every one.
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
def TailAt (b : CNam) (m : ℕ) (w : CNam) : Prop := (∃ i : ℕ, w = i • 1) ∨ ∃ i : ℕ, m ≤ i ∧ w = b+i • 1

/-- **Ties, the shortest tail first.** All names are finite or `b+i` with the same limit `b`; `m` is the least such `i`. Then it is best to take away these `m` first. -/
theorem least_tie (hb : b.kindC = .limit) (h : ∀ w ∈ s, TailAt b m w) (k : ℕ) : leastC ((b+m • 1) ::ₘ s) k = leastC (b ::ₘ s) (k+m) := by
  have up : ∀ (m : ℕ) (s : Multiset CNam) k n, PlayN (b ::ₘ s) (k+m) n → PlayN ((b+m • 1) ::ₘ s) k n := by
    intro m s
    induction m with
    | zero => intro k n p; rwa [zero_nsmul,add_zero]
    | succ m ih => intro k n p; rw [succ_nsmul,← add_assoc]; exact .succ (ih _ _ (by rwa [Nat.add_right_comm,Nat.add_assoc]))
  refine le_antisymm (leastC_le (up m s k _ (leastC_play _ _))) ?_
  suffices ∀ {S k n}, PlayN S k n → ∀ m s, S = (b+m • 1) ::ₘ s → (∀ w ∈ s, TailAt b m w) → leastC (b ::ₘ s) (k+m) ≤ n from this (leastC_play _ _) m s rfl h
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
      · have rest : ∀ w ∈ r, TailAt b (m+1) w := fun w i => H w (Multiset.mem_cons_of_mem i)
        have go : (TailAt b (m+1) u) → leastC (b ::ₘ (u+1) ::ₘ r) (k+(m+1)) ≤ n := fun g => by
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


/-! ## Bounds for the least final counter -/

/-- **From below, all tapes count**: the run of each tape alone takes `H_u(k) - k` counts of rule 3, and these add up. -/
theorem play_sum (p : PlayN s k n) : k+(s.map fun u => hardy u k-k).sum ≤ n := by
  induction p with
  | @done s k z =>
    have : (s.map fun u => hardy u k-k) = s.map fun _ => 0 := Multiset.map_congr rfl fun u m => by rw [z u m,hardy_zero]; omega
    rw [this]; simp
  | @lim u s k n h p ih => rw [Multiset.map_cons,Multiset.sum_cons] at ih ⊢; rwa [hardy_limit h]
  | @succ u s k n p ih =>
    rw [Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    rw [hardy_succ]
    have : (s.map fun u => hardy u k-k).sum ≤ (s.map fun u => hardy u (k+1)-(k+1)).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun w _ => ?_
      have : hardy w k < hardy w (k+1) := hardy_strict w (Nat.lt_succ_self k)
      omega
    have := le_hardy u (k+1)
    omega
theorem least_total (s : Multiset CNam) (k : ℕ) : k+(s.map fun u => hardy u k-k).sum ≤ leastC s k := play_sum (leastC_play s k)
theorem least_one (u : CNam) (k : ℕ) : leastC {u} k = hardy u k := by
  have p : PlayN {u} k (hardy u k) := by
    have := (play_iff (cn_tapes [u])).mp (play_max (cn_tapes [u]) k)
    rwa [show nsumL [u] = u from nsum_zero u] at this
  refine leastC_eq p fun n q => ?_
  have := play_sum q
  have := le_hardy u k
  simp only [Multiset.map_singleton,Multiset.sum_singleton] at *
  omega

theorem hardy_add_nat (u : CNam) (i k : ℕ) : hardy (u+i • 1) k = hardy u (k+i) := by
  induction i generalizing k with
  | zero => rw [zero_nsmul,add_zero]; rfl
  | succ i ih => rw [succ_nsmul,← add_assoc,hardy_succ,ih]; congr 1; omega
theorem least_strip (u : CNam) (i : ℕ) (s : Multiset CNam) (k : ℕ) : leastC ((u+i • 1) ::ₘ s) k ≤ leastC (u ::ₘ s) (k+i) := by
  induction i generalizing k with
  | zero => rw [zero_nsmul,add_zero]; rfl
  | succ i ih =>
    rw [succ_nsmul,← add_assoc]
    refine (leastC_le (.succ (leastC_play _ _))).trans ((ih (k+1)).trans ?_)
    rw [Nat.add_right_comm,Nat.add_assoc]
theorem indec_limit (h : Indec p) (ne : p ≠ 1) : p.kindC = .limit := by
  cases c : p.kindC with
  | zero => exact absurd (zero_iff.mp c) h.1
  | limit => rfl
  | succ =>
    obtain ⟨w,rfl⟩ := succ_iff.mp c
    have e := parts_length.mpr h
    rw [parts_succ,List.length_append,List.length_singleton] at e
    have : w = 0 := parts_inj.mp (by rw [parts_zero]; exact List.length_eq_zero_iff.mp (by omega))
    rw [this,zero_add] at ne; exact absurd rfl ne

/-- Limit steps with the counter `k`. -/
def LimS (k : ℕ) : CNam → CNam → Prop := Relation.ReflTransGen fun u v => u.kindC = .limit ∧ v = fs u k
theorem least_lims (h : LimS k u v) (s : Multiset CNam) : leastC (u ::ₘ s) k = leastC (v ::ₘ s) k := by
  induction h with
  | refl => rfl
  | tail _ h ih => obtain ⟨g,rfl⟩ := h; rw [ih,least_lim g]
theorem least_lims_rep (h : LimS k u v) : ∀ m (s : Multiset CNam), leastC (Multiset.replicate m u+s) k = leastC (Multiset.replicate m v+s) k
  | 0,s => by simp
  | m+1,s => by
    rw [Multiset.replicate_succ,Multiset.replicate_succ,Multiset.cons_add,Multiset.cons_add,least_lims h,← Multiset.add_cons,← Multiset.add_cons,least_lims_rep h m]

/-- **Below every limit `a` the descent comes to `c + 2^(k+1)` with `c` zero or a limit**, by limit steps only, with the same `c` for a second index `j ≥ k`. -/
theorem limit_tail (h : a.kindC = .limit) (l : k ≤ j) : ∃ c, (c = 0 ∨ c.kindC = .limit) ∧ c < a ∧ LimS k a (c+2^(k+1) • 1) ∧ Down j a (c+2^(j+1) • 1) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨u,p,hp,cp,gu,ea,pa,fa⟩ := last_part h
    have a0 := (limit_iff.mp h).1
    by_cases w : p = (1:CNam).mulW
    · have st : ∀ n, Down n a (u+2^(n+1) • 1) := fun n => by have := step_up a0 (le_refl n); rwa [fa,w,fs_omega] at this
      refine ⟨u,?_,by rw [ea]; nth_rw 1 [← add_zero u]; exact add_lt_iff.mpr hp.pos,.single ⟨h,by rw [fa,w,fs_omega]⟩,st j⟩
      cases c : u.kindC with
      | zero => exact .inl (zero_iff.mp c)
      | limit => exact .inr rfl
      | succ =>
        obtain ⟨v,rfl⟩ := succ_iff.mp c
        have := gu 1 (by rw [parts_succ]; simp)
        rw [w] at this; exact absurd indec_one.lt_mulW (not_lt.mpr this)
    · have lim : (fs p k).kindC = .limit := by
        by_cases q : ∃ q, Indec q ∧ p = q.mulW
        · obtain ⟨q,hq,rfl⟩ := q
          have : 2^(k+1) = (2^(k+1)-1)+1 := (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm
          rw [fs_mulW_indec hq,this,succ_nsmul,kind_add _ hq.1]
          exact indec_limit hq fun e => w (by rw [e])
        · push Not at q
          refine indec_limit (fs_indec hp cp q k) fun e => ?_
          have := fs_low cp k
          rw [e,rowsC_one] at this
          have : 2 ≤ 2^(k+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=k); omega
          omega
      have lt := fs_lt a0 k
      obtain ⟨c,c1,c2,d,e⟩ := ih (fs a k) lt (by rw [fa,kind_add _ (limit_iff.mp lim).1]; exact lim)
      exact ⟨c,c1,c2.trans lt,.head ⟨h,rfl⟩ d,(step_up a0 l).trans e⟩

/-- **Many tapes of one rank cost little.** `m ≤ 2^l` tapes whose rank `a` is a limit: the least final counter is at most `H_a(k+l) - l`. -/
theorem least_copies (h : a = 0 ∨ a.kindC = .limit) (hm : m ≤ 2^l) (k : ℕ) : leastC (Multiset.replicate m a) k+l ≤ hardy a (k+l) := by
  induction a using WellFoundedLT.induction generalizing k with
  | ind a ih =>
    rcases h with rfl|h
    · have := leastC_le (.done (s:=Multiset.replicate m (0:CNam)) k fun u i => Multiset.eq_of_mem_replicate i)
      rw [hardy_zero]; omega
    obtain ⟨c,c1,c2,d,e⟩ := limit_tail h (Nat.le_add_right k l)
    have s1 := least_lims_rep d m 0
    have s2 : ∀ m (s : Multiset CNam) k, leastC (Multiset.replicate m (c+2^(k+1) • 1)+s) k ≤ leastC (Multiset.replicate m c+s) (k+m*2^(k+1)) := by
      intro m s k
      generalize 2^(k+1) = N
      induction m generalizing s k with
      | zero => simp
      | succ m ih' =>
        rw [Multiset.replicate_succ,Multiset.replicate_succ,Multiset.cons_add,Multiset.cons_add]
        refine (least_strip c N _ k).trans ?_
        rw [← Multiset.add_cons,← Multiset.add_cons]
        refine (ih' _ _).trans (le_of_eq ?_)
        congr 1; rw [Nat.succ_mul]; omega
    have s2 := s2 m 0 k
    rw [add_zero,add_zero] at s1 s2
    have s3 := ih c c2 c1 (k+m*2^(k+1))
    have s4 := hardy_down e
    rw [hardy_add_nat] at s4
    have s5 : hardy c (k+m*2^(k+1)+l) ≤ hardy c (k+l+2^(k+l+1)) := (hardy_strict c).monotone (by
      have : m*2^(k+1) ≤ 2^l*2^(k+1) := Nat.mul_le_mul_right _ hm
      rw [← pow_add,show l+(k+1) = k+l+1 by omega] at this
      omega)
    omega

/-- **An upper bound for any list**: at most `2^l` tapes, all passed by the descent with index `k` from one limit `a`. -/
theorem least_upper (h : a.kindC = .limit) (hs : s.card ≤ 2^l) (d : ∀ u ∈ s, Down k a u) : leastC s k+l ≤ hardy a (k+l) := by
  have := least_mono (Multiset.rel_replicate_left.mpr ⟨rfl,d⟩ : Multiset.Rel (Down k) (Multiset.replicate s.card a) s) le_rfl
  have := least_copies (.inr h) hs k
  omega
/-- In particular if the ranks are at most `a` and have at most `2^(k+1)+2` rows. -/
theorem least_rows (h : a.kindC = .limit) (hs : s.card ≤ 2^l) (d : ∀ u ∈ s, u ≤ a ∧ rowsC u ≤ 2^(k+1)+2) : leastC s k+l ≤ hardy a (k+l) :=
  least_upper h hs fun u m => down_norm (d u m).1 (d u m).2

/-! ## The value for ranks below `ω·2` -/

/-- The value: each limit comes after the tails up to it. -/
def tailsV : List ℕ → ℕ → ℕ
  | [],k => k
  | m::ms,k => tailsV ms (k+m)+2^(k+m+1)

/-- **Ranks `ω + m`, in increasing order of `m`**: the least final counter is `k + Σ m_i + Σ 2^(k+m_1+…+m_i+1)`. -/
theorem least_omega : ∀ (ms : List ℕ), ms.Pairwise (· ≤ ·) → ∀ k, leastC ((ms.map fun m => (1:CNam).mulW+m • 1 : List CNam) : Multiset CNam) k = tailsV ms k
  | [],_,k => by
    refine leastC_eq (.done k fun u m => by simp at m) fun n p => ?_
    have := play_sum p
    exact (Nat.le_add_right _ _).trans this
  | m::ms,h,k => by
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    have lw : (1:CNam).mulW.kindC = .limit := kind_mulW indec_one.1
    rw [List.map_cons,← Multiset.cons_coe,least_tie lw,least_lim lw,fs_omega,least_fin,least_omega ms h2,tailsV]
    intro w i
    obtain ⟨j,g,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp i)
    exact .inr ⟨j,h1 j g,rfl⟩
/-- `m` tapes of rank `ω`. -/
theorem least_omegas (m k : ℕ) : leastC (Multiset.replicate m (1:CNam).mulW) k = k+m*2^(k+1) := by
  have h := least_omega (List.replicate m 0) (List.pairwise_replicate.mpr (.inr le_rfl)) k
  rw [List.map_replicate,zero_nsmul,add_zero,Multiset.coe_replicate] at h
  rw [h]; clear h
  induction m with
  | zero => simp [tailsV]
  | succ m ih => rw [List.replicate_succ,tailsV,Nat.add_zero,ih,Nat.succ_mul]; omega
/-- Two tapes. -/
theorem least_two (h : m ≤ n) (k : ℕ) : leastC {(1:CNam).mulW+m • 1,(1:CNam).mulW+n • 1} k = k+m+n+2^(k+m+1)+2^(k+m+n+1) := by
  have := least_omega [m,n] (by simpa using h) k
  simp only [tailsV] at this
  rw [show ({(1:CNam).mulW+m • 1,(1:CNam).mulW+n • 1} : Multiset CNam) = (([m,n].map fun m => (1:CNam).mulW+m • 1 : List CNam) : Multiset CNam) from rfl,this]; omega

/-! ## Moving a tape whose last part is greatest -/

/-- The last part, 0 for 0. -/
def finalPart (u : CNam) : CNam := u.parts.getLast?.getD 0
theorem finalPart_zero : finalPart 0 = 0 := by rw [finalPart,parts_zero]; rfl
theorem finalPart_succ (u : CNam) : finalPart (u+1) = 1 := by rw [finalPart,parts_succ,List.getLast?_append]; rfl
theorem finalPart_limit (h : u.kindC = .limit) : 1 < finalPart u := by
  obtain ⟨v,p,hp,cp,-,-,pa,-⟩ := last_part h
  rw [finalPart,pa,List.getLast?_append]
  have := (limit_iff.mp cp).2 0 hp.pos
  rwa [zero_add] at this

/-- **A play that always moves a tape whose last part is greatest.** -/
inductive PlayG : Multiset CNam → ℕ → ℕ → Prop
  | done {s : Multiset CNam} (k : ℕ) : (∀ u ∈ s, u = 0) → PlayG s k k
  | lim {u : CNam} {s : Multiset CNam} {k n : ℕ} : u.kindC = .limit → (∀ w ∈ s, finalPart w ≤ finalPart u) → PlayG (fs u k ::ₘ s) k n → PlayG (u ::ₘ s) k n
  | succ {u : CNam} {s : Multiset CNam} {k n : ℕ} : (∀ w ∈ s, finalPart w ≤ finalPart (u+1)) → PlayG (u ::ₘ s) (k+1) n → PlayG ((u+1) ::ₘ s) k n
theorem PlayG.play (p : PlayG s k n) : PlayN s k n := by
  induction p with
  | done k z => exact .done k z
  | lim h _ _ ih => exact .lim h ih
  | succ _ _ ih => exact .succ ih

/-- **Some play of this kind is a shortest one.** -/
theorem greedy_least (s : Multiset CNam) (k : ℕ) : PlayG s k (leastC s k) := by
  obtain ⟨acc,-⟩ := (isRk_acc ((· < ·) : CNam → CNam → Prop)).cut.rank s fun u _ => wellFounded_lt.apply u
  induction acc generalizing k with
  | intro s _ ih =>
    have small : ∀ w : CNam, w.kindC ≠ .limit → finalPart w ≤ 1 := by
      intro w h
      cases c : w.kindC with
      | limit => exact absurd c h
      | zero => rw [zero_iff.mp c,finalPart_zero]; exact zero_le' _
      | succ => obtain ⟨v,rfl⟩ := succ_iff.mp c; exact (finalPart_succ v).le
    have cut : ∀ {u v : CNam} {t : Multiset CNam}, v < u → CutR (· < ·) (v ::ₘ t) (u ::ₘ t) := fun {u v t} l => by
      have := CutR.mk (r:=((· < ·) : CNam → CNam → Prop)) (p:=u) {v} t fun q m => by rw [Multiset.mem_singleton.mp m]; exact l
      rwa [Multiset.singleton_add] at this
    by_cases L : ∃ u ∈ s, u.kindC = .limit
    · obtain ⟨u0,m0,h0⟩ := L
      obtain ⟨u,mu,best⟩ := s.toFinset.exists_max_image finalPart ⟨u0,Multiset.mem_toFinset.mpr m0⟩
      have hu : u.kindC = .limit := by
        by_contra c
        exact absurd ((finalPart_limit h0).trans_le (best u0 (Multiset.mem_toFinset.mpr m0))) (not_lt.mpr (small u c))
      obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp mu)
      rw [least_lim hu]
      exact .lim hu (fun w m => best w (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem m))) (ih _ (cut (fs_lt (limit_iff.mp hu).1 k)) k)
    push Not at L
    have p := leastC_play s k
    generalize hn : leastC s k = n at p
    cases p with
    | done k z => exact .done k z
    | lim h _ => exact absurd h (L _ (Multiset.mem_cons_self _ _))
    | @succ u t _ _ p =>
      have e : leastC (u ::ₘ t) (k+1) = n := le_antisymm (leastC_le p) (hn ▸ leastC_le (.succ (leastC_play _ _)))
      rw [← e]
      exact .succ (fun w m => by rw [finalPart_succ]; exact small w (L w (Multiset.mem_cons_of_mem m))) (ih _ (cut (lt_succ.mpr le_rfl)) (k+1))

theorem greedy_fin (i : ℕ) (h : ∀ u ∈ s, u = 0) (k : ℕ) : PlayG (i • 1 ::ₘ s) k (k+i) := by
  induction i generalizing k with
  | zero => exact .done k fun u m => by rcases Multiset.mem_cons.mp m with e|m; exacts [e.trans (zero_nsmul _),h u m]
  | succ i ih =>
    rw [succ_nsmul]
    refine .succ (fun w m => by rw [h w m,finalPart_zero]; exact zero_le' _) ?_
    have := ih (k+1); rwa [show k+1+i = k+(i+1) by omega] at this

/-- **Not every play of this kind is shortest**: ranks `ω+1` and 1 from `k = 0`. At the start both last parts are 1. Moving `ω+1` first ends at 6, the least value; moving the other tape first ends at 10. -/
theorem greedy_ties : leastC {(1:CNam).mulW+1,1} 0 = 6 ∧ PlayG {(1:CNam).mulW+1,1} 0 6 ∧ PlayG {(1:CNam).mulW+1,1} 0 10 := by
  have v : leastC {(1:CNam).mulW+1,1} 0 = 6 := by
    have := least_fin 1 {(1:CNam).mulW+1} 0
    rw [one_nsmul,least_one,hardy_succ,hardy_omega] at this
    rw [show ({(1:CNam).mulW+1,1} : Multiset CNam) = 1 ::ₘ {(1:CNam).mulW+1} from Multiset.pair_comm _ _,this]; norm_num
  refine ⟨v,by have := greedy_least {(1:CNam).mulW+1,1} 0; rwa [v] at this,?_⟩
  have lw : (1:CNam).mulW.kindC = .limit := kind_mulW indec_one.1
  have z : ∀ w ∈ ({0} : Multiset CNam), w = 0 := fun w m => Multiset.mem_singleton.mp m
  have a : PlayG ((1:CNam).mulW ::ₘ {0}) 2 10 := by
    refine .lim lw (fun w m => by rw [z w m,finalPart_zero]; exact zero_le' _) ?_
    rw [fs_omega]; exact greedy_fin 8 z 2
  have b : PlayG (((1:CNam).mulW+1) ::ₘ {0}) 1 10 := .succ (fun w m => by rw [z w m,finalPart_zero]; exact zero_le' _) a
  rw [show ({(1:CNam).mulW+1,1} : Multiset CNam) = 1 ::ₘ {(1:CNam).mulW+1} from Multiset.pair_comm _ _]
  have c := PlayG.succ (u:=0) (s:={(1:CNam).mulW+1}) (k:=0) (n:=10) (fun w m => by rw [Multiset.mem_singleton.mp m,finalPart_succ,finalPart_succ])
    (by rw [show (0 ::ₘ {(1:CNam).mulW+1} : Multiset CNam) = ((1:CNam).mulW+1) ::ₘ {0} from Multiset.pair_comm _ _]; exact b)
  rwa [zero_add] at c
/-- The same two orders on tapes. -/
theorem ties_tapes : (BothEnd (duo 0 0 leftS 0 9 (tapW1,stem,0)) ∧ (duo 0 0 leftS 0 9 (tapW1,stem,0)).2.2 = 6) ∧
    BothEnd (duo 0 0 (fun i _ => i != 0) 0 14 (tapW1,stem,0)) ∧ (duo 0 0 (fun i _ => i != 0) 0 14 (tapW1,stem,0)).2.2 = 10 := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

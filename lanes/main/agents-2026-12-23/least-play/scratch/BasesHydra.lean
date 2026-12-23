import LogicUnity.CrossRepo.RoadCrossRootBasesLeast

/-!
# Multisets with one counter, `k+1` copies at the counter `k`

* **`hyd`**: the final counter for one name if the copies are finished one after the other. **`hyd_between`**: `F_u(n) ≤ hyd u n < F_u(n+1)` for every name `u`, `F` the fast-growing function.
* **`hydra_greatest`**, `hydra_list`: for finite ranks this is the greatest final counter over all strategies. `hydN_bounds`: beside `F_i` and `H_(ω^i)`. `hydN_one`, `hydN_two`: closed forms.
* On tapes: `hydT_play`, **`hydT_greatest`**.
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

variable {u v w a b p : CNam} {i j k m n : ℕ} {s t : Multiset CNam} {P Q : Pat}

/-! ## Copies counted by the counter -/

/-- **One counter, and `k+1` copies.** A name 0 is taken away; `u+1` is replaced by `k+1` copies of `u`; both raise the counter by 1. A limit `u` becomes `u[k]`, one copy, and the counter stays. -/
inductive PlayH : Multiset CNam → ℕ → ℕ → Prop
  | done (k : ℕ) : PlayH 0 k k
  | zero {s : Multiset CNam} {k n : ℕ} : PlayH s (k+1) n → PlayH (0 ::ₘ s) k n
  | succ {u : CNam} {s : Multiset CNam} {k n : ℕ} : PlayH (Multiset.replicate (k+1) u+s) (k+1) n → PlayH ((u+1) ::ₘ s) k n
  | lim {u : CNam} {s : Multiset CNam} {k n : ℕ} : u.kindC = .limit → PlayH (fs u k ::ₘ s) k n → PlayH (u ::ₘ s) k n

/-- The final counter for one name, if the copies are finished one after the other. -/
def hyd (u : CNam) (n : ℕ) : ℕ :=
  if h : u = 0 then n+1 else if u.kindC = .limit then hyd (fs u n) n else (fun m => hyd (fs u n) m)^[n+1] (n+1)
termination_by u
decreasing_by all_goals exact fs_lt h n
theorem hyd_zero (n : ℕ) : hyd 0 n = n+1 := by rw [hyd,dif_pos rfl]
theorem hyd_succ (u : CNam) (n : ℕ) : hyd (u+1) n = (hyd u)^[n+1] (n+1) := by
  rw [hyd,dif_neg (succ_ne u),if_neg (by rw [kind_add_one]; decide)]; simp only [fs_succ]
theorem hyd_limit (h : u.kindC = .limit) (n : ℕ) : hyd u n = hyd (fs u n) n := by rw [hyd,dif_neg (limit_iff.mp h).1,if_pos h]

theorem iter_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (mg : Monotone g) : ∀ (k : ℕ) {a b : ℕ}, a ≤ b → f^[k] a ≤ g^[k] b
  | 0,_,_,l => l
  | k+1,_,_,l => by rw [iterate_succ_apply,iterate_succ_apply]; exact iter_le h mg k ((h _).trans (mg l))

/-- **Between two values of the fast-growing function**: `F_u(n) ≤ hyd u n < F_u(n+1)`, for every name `u` and every `n`. -/
theorem hyd_between (u : CNam) (n : ℕ) : fast u n ≤ hyd u n ∧ hyd u n < fast u (n+1) := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases c : u.kindC with
    | zero => rw [zero_iff.mp c,fast_zero,fast_zero,hyd_zero]; omega
    | limit =>
      have z := (limit_iff.mp c).1
      rw [hyd_limit c,fast_limit c,fast_limit c]
      obtain ⟨a,b⟩ := ih _ (fs_lt z n) n
      have d : Down (n+1) (fs u (n+1)) (fs u n) := by
        have := step_up z (Nat.le_succ n)
        rcases this.cases_head with e|⟨c,⟨_,rfl⟩,d⟩
        exacts [absurd e.symm (fs_lt z n).ne,d]
      exact ⟨a,b.trans_le (fast_down d)⟩
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      have ih := ih w (lt_succ.mpr le_rfl)
      rw [hyd_succ,fast_succ,fast_succ]
      have shift : ∀ k a, (hyd w)^[k] a+1 ≤ (fast w)^[k] (a+1) := by
        intro k
        induction k with
        | zero => intro a; exact le_rfl
        | succ k jh =>
          intro a
          rw [iterate_succ_apply,iterate_succ_apply]
          exact (jh _).trans (((fast_strict w).monotone.iterate k) (ih a).2)
      constructor
      · have : Monotone (hyd w) → (fast w)^[n+1] n ≤ (hyd w)^[n+1] (n+1) := fun m => iter_le (fun n => (ih n).1) m _ (Nat.le_succ n)
        refine this (strictMono_nat_of_lt_succ fun n => ?_).monotone
        exact (ih n).2.trans_le (ih (n+1)).1
      · have := shift (n+1) (n+1)
        refine (Nat.lt_of_succ_le this).trans_le ?_
        rw [iterate_succ_apply (fast w) (n+1)]
        exact ((fast_strict w).monotone.iterate (n+1)) (lt_fast w (n+1))

theorem hyd_strict (u : CNam) : StrictMono (hyd u) := strictMono_nat_of_lt_succ fun n => (hyd_between u n).2.trans_le (hyd_between u (n+1)).1
theorem lt_hyd (u : CNam) (n : ℕ) : n < hyd u n := (lt_fast u n).trans_le (hyd_between u n).1

theorem PlayH.comp (p : PlayH s k m) (q : PlayH t m n) : PlayH (s+t) k n := by
  induction p with
  | done k => rwa [zero_add]
  | zero _ ih => rw [Multiset.cons_add]; exact .zero (ih q)
  | succ _ ih => rw [Multiset.cons_add]; have := ih q; rw [add_assoc] at this; exact .succ this
  | lim h _ ih => rw [Multiset.cons_add]; have := ih q; rw [Multiset.cons_add] at this; exact .lim h this
theorem PlayH.rep (h : ∀ k, PlayH {u} k (hyd u k)) : ∀ m k, PlayH (Multiset.replicate m u) k ((hyd u)^[m] k)
  | 0,k => .done k
  | m+1,k => by rw [Multiset.replicate_succ,← Multiset.singleton_add,iterate_succ_apply]; exact (h k).comp (PlayH.rep h m _)
/-- **This value is the end of a play.** -/
theorem hyd_play (u : CNam) (k : ℕ) : PlayH {u} k (hyd u k) := by
  induction u using WellFoundedLT.induction generalizing k with
  | ind u ih =>
    cases c : u.kindC with
    | zero => rw [zero_iff.mp c,hyd_zero]; exact .zero (.done _)
    | limit => rw [hyd_limit c]; exact .lim c (ih _ (fs_lt (limit_iff.mp c).1 k) k)
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rw [hyd_succ]
      refine .succ ?_
      rw [add_zero]; exact PlayH.rep (ih w (lt_succ.mpr le_rfl)) _ _

/-! ## Finite ranks -/

/-- The recursion for finite ranks, on numbers. -/
def hydN : ℕ → ℕ → ℕ
  | 0,n => n+1
  | i+1,n => (hydN i)^[n+1] (n+1)
theorem hyd_nat : ∀ i, hyd (i • 1) = hydN i
  | 0 => funext fun n => by rw [zero_nsmul,hyd_zero]; rfl
  | i+1 => funext fun n => by rw [succ_nsmul,hyd_succ,hyd_nat i]; rfl
theorem hydN_strict (i : ℕ) : StrictMono (hydN i) := hyd_nat i ▸ hyd_strict _
theorem lt_hydN (i n : ℕ) : n < hydN i n := hyd_nat i ▸ lt_hyd _ n
theorem hydN_step (i n : ℕ) : hydN i n ≤ hydN (i+1) n := by
  have := iter_ge (lt_hydN i) n (hydN i (n+1))
  have := hydN_strict i (Nat.lt_succ_self n)
  rw [hydN,iterate_succ_apply]
  simp only [Nat.succ_eq_add_one] at *
  omega
theorem hydN_mono (h : i ≤ j) (n : ℕ) : hydN i n ≤ hydN j n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hydN_step _ n)

/-- **`hyd` at the finite rank `i` is at most the Hardy function at `ω^i`.** -/
theorem hydN_le_hardy : ∀ i n, hydN i n ≤ hardy (powW i) n
  | 0,n => by rw [powW,hardy_one]; rfl
  | i+1,n => by
    have h1 := hydN_le_hardy i
    have m1 := (hardy_strict (powW i)).monotone
    have g : ∀ n, n < hardy (powW i) n := fun n => (lt_hydN i n).trans_le (h1 n)
    rw [hardy_powW,hPow,← hardy_powW,hydN]
    have two : n+2 ≤ 2^(n+1) := by have : n+1 < 2^(n+1) := Nat.lt_two_pow_self; omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le two
    rw [hr,Nat.add_comm (n+2) r,Function.iterate_add_apply (hardy (powW i)) r (n+2) n]
    refine (iter_le h1 m1 (n+1) (Nat.succ_le_of_lt (g n))).trans ?_
    rw [← iterate_succ_apply]
    have := iter_ge g r ((hardy (powW i))^[n+2] n)
    exact (Nat.le_add_right _ _).trans this

/-- **All together for a finite rank**: `F_i(n) ≤ hydN i n < F_i(n+1)`, and `hydN i n ≤ H_(ω^i)(n)`. -/
theorem hydN_bounds (i n : ℕ) : fast (i • 1) n ≤ hydN i n ∧ hydN i n < fast (i • 1) (n+1) ∧ hydN i n ≤ hardy (powW i) n := by
  rw [← hyd_nat]; exact ⟨(hyd_between _ n).1,(hyd_between _ n).2,by rw [hyd_nat]; exact hydN_le_hardy i n⟩
/-- Ranks 1 and 2 in closed form. -/
theorem hydN_one (n : ℕ) : hydN 1 n = 2*n+2 := by
  have : ∀ k n, (hydN 0)^[k] n = n+k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro n; rw [iterate_succ_apply,ih,hydN]; omega
  rw [hydN,this]; omega
theorem hydN_two (n : ℕ) : hydN 2 n+2 = (n+3)*2^(n+1) := by
  have : ∀ k n, (hydN 1)^[k] n+2 = (n+2)*2^k := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [iterate_succ_apply,ih,hydN_one,pow_succ]; ring
  rw [hydN,this]

theorem sorted_split {l : List ℕ} (h : l.Pairwise (· ≤ ·)) (m : j ∈ l) : ∃ A B, l = A++j::B ∧ ∀ x ∈ A, x < j := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    by_cases e : j = x
    · exact ⟨[],l,by rw [e]; rfl,fun x m => by cases m⟩
    · have mj := (List.mem_cons.mp m).resolve_left e
      obtain ⟨A,B,rfl,g⟩ := ih h2 mj
      exact ⟨x::A,B,rfl,fun y i => by
        rcases List.mem_cons.mp i with rfl|i
        exacts [lt_of_le_of_ne (h1 j mj) (Ne.symm e),g y i]⟩

theorem fold_mono : ∀ (l : List ℕ) {a b : ℕ}, a ≤ b → l.foldl (fun k i => hydN i k) a ≤ l.foldl (fun k i => hydN i k) b
  | [],_,_,h => h
  | i::l,_,_,h => fold_mono l ((hydN_strict i).monotone h)
theorem fold_grow : ∀ (l : List ℕ) (a : ℕ), a+l.length ≤ l.foldl (fun k i => hydN i k) a
  | [],_ => le_rfl
  | i::l,a => by have := fold_grow l (hydN i a); have := lt_hydN i a; rw [List.foldl_cons,List.length_cons]; omega
theorem fold_le : ∀ (l : List ℕ) (a : ℕ), (∀ x ∈ l, x ≤ i) → l.foldl (fun k i => hydN i k) a ≤ (hydN i)^[l.length] a
  | [],_,_ => le_rfl
  | j::l,a,h => by
    rw [List.foldl_cons,List.length_cons,iterate_succ_apply]
    exact (fold_mono l (hydN_mono (h j List.mem_cons_self) a)).trans (fold_le l _ fun x m => h x (List.mem_cons_of_mem _ m))
theorem fold_rep (i : ℕ) : ∀ m a, (List.replicate m i).foldl (fun k i => hydN i k) a = (hydN i)^[m] a
  | 0,_ => rfl
  | m+1,a => by rw [List.replicate_succ,List.foldl_cons,fold_rep i m,iterate_succ_apply]

theorem nsmul_one_inj {i j : ℕ} (h : i • (1:CNam) = j • 1) : i = j := by
  rw [ord_iff,ord_nsmul,ord_nsmul,ord_one,one_mul,one_mul] at h; exact_mod_cast h
theorem coe_put (f : ℕ → CNam) (A B : List ℕ) (j : ℕ) : (((A++j::B).map f : List CNam) : Multiset CNam) = f j ::ₘ (((A++B).map f : List CNam) : Multiset CNam) := by
  rw [List.map_append,List.map_cons,List.map_append]; exact coe_mid _ _ _

/-- **Finite ranks, every strategy**: no play ends later than the one that finishes a tape of least rank first. `l` lists the ranks in increasing order. -/
theorem hydra_le (p : PlayH s k n) : ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → s = ((l.map fun i => i • (1:CNam) : List CNam) : Multiset CNam) →
    n ≤ l.foldl (fun k i => hydN i k) k := by
  induction p with
  | done k => intro l _ _; exact (Nat.le_add_right _ _).trans (fold_grow l k)
  | @zero s k n p ih =>
    intro l h e
    obtain ⟨j,m,z⟩ : ∃ j ∈ l, j • (1:CNam) = 0 := by
      have : (0:CNam) ∈ ((l.map fun i => i • (1:CNam) : List CNam) : Multiset CNam) := e ▸ Multiset.mem_cons_self _ _
      simpa using this
    obtain rfl : j = 0 := nsmul_one_inj (z.trans (zero_nsmul _).symm)
    obtain ⟨A,B,rfl,g⟩ := sorted_split h m
    have : A = [] := List.eq_nil_iff_forall_not_mem.mpr fun x m => absurd (g x m) (Nat.not_lt_zero _)
    subst this
    rw [coe_put,z] at e
    have := ih (List.pairwise_cons.mp h).2 ((Multiset.cons_inj_right _).mp e)
    exact this
  | @lim u s k n h p ih =>
    intro l _ e
    exfalso
    have : u ∈ ((l.map fun i => i • (1:CNam) : List CNam) : Multiset CNam) := e ▸ Multiset.mem_cons_self _ _
    obtain ⟨j,-,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp this)
    cases j with
    | zero => simp only [zero_nsmul] at h; exact (limit_iff.mp h).1 rfl
    | succ j => simp only [succ_nsmul,kind_add_one] at h; cases h
  | @succ u s k n p ih =>
    intro l h e
    have : u+1 ∈ ((l.map fun i => i • (1:CNam) : List CNam) : Multiset CNam) := e ▸ Multiset.mem_cons_self _ _
    obtain ⟨j,m,z⟩ := List.mem_map.mp (Multiset.mem_coe.mp this)
    obtain ⟨j,rfl⟩ : ∃ j', j = j'+1 := by
      cases j with
      | zero => simp only [zero_nsmul] at z; exact absurd z.symm (succ_ne u)
      | succ j => exact ⟨j,rfl⟩
    have zu : u = j • 1 := by
      simp only [succ_nsmul] at z
      have := congrArg (fun a => fs a 0) z; simpa only [fs_succ] using this.symm
    obtain ⟨A,B,rfl,g⟩ := sorted_split h m
    rw [coe_put,z] at e
    have e := (Multiset.cons_inj_right _).mp e
    obtain ⟨pA,pB,pAB⟩ := List.pairwise_append.mp h
    obtain ⟨hB,pB⟩ := List.pairwise_cons.mp pB
    have srt : (A++(List.replicate (k+1) j++B)).Pairwise (· ≤ ·) := by
      refine List.pairwise_append.mpr ⟨pA,List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),pB,fun x m y i => ?_⟩,fun x m y i => ?_⟩
      · rw [List.eq_of_mem_replicate m]; have := hB y i; omega
      · have := g x m
        rcases List.mem_append.mp i with i|i
        · rw [List.eq_of_mem_replicate i]; omega
        · have := hB y i; omega
    have := ih srt (by
      rw [e,zu,← Multiset.coe_replicate,Multiset.coe_add]
      refine Multiset.coe_eq_coe.mpr ?_
      rw [List.map_append,List.map_append,List.map_append,List.map_replicate]
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _)
    refine this.trans ?_
    rw [List.foldl_append,List.foldl_append,List.foldl_append,List.foldl_cons,fold_rep]
    refine fold_mono B ?_
    have a := fold_le (i:=j) A (k+1) fun x m => by have := g x m; omega
    have b := fold_grow A k
    generalize List.foldl (fun k i => hydN i k) k A = K at *
    rw [hydN]
    refine (((hydN_strict j).monotone.iterate (k+1)) a).trans ?_
    rw [← Function.iterate_add_apply]
    obtain ⟨r,hr⟩ : ∃ r, K+1 = r+(k+1+A.length) := ⟨K-k-A.length,by omega⟩
    rw [hr,Function.iterate_add_apply (hydN j) r (k+1+A.length)]
    refine le_trans ?_ ((Nat.le_add_right _ r).trans (iter_ge (lt_hydN j) r _))
    exact ((hydN_strict j).monotone.iterate _) (by omega)

theorem fold_play : ∀ (l : List ℕ) (k : ℕ), PlayH ((l.map fun i => i • (1:CNam) : List CNam) : Multiset CNam) k (l.foldl (fun k i => hydN i k) k)
  | [],k => .done k
  | i::l,k => by
    have h := hyd_play (i • 1) k
    rw [hyd_nat] at h
    exact h.comp (fold_play l _)
/-- **Finitely many finite ranks, in increasing order: the greatest final counter over all strategies.** -/
theorem hydra_list {l : List ℕ} (h : l.Pairwise (· ≤ ·)) (k : ℕ) :
    IsGreatest {n | PlayH ((l.map fun i => i • (1:CNam) : List CNam) : Multiset CNam) k n} (l.foldl (fun k i => hydN i k) k) :=
  ⟨fold_play l k,fun _ p => hydra_le p h rfl⟩
/-- **One tape of finite rank `i`: the greatest final counter over all strategies is `hydN i k`.** -/
theorem hydra_greatest (i k : ℕ) : IsGreatest {n | PlayH {i • 1} k n} (hydN i k) :=
  ⟨by have := hyd_play (i • 1) k; rwa [hyd_nat] at this,fun _ p => hydra_le p (l:=[i]) (List.pairwise_singleton _ _) rfl⟩

/-! ## On tapes -/

/-- The same on tapes: a tape at rule 1 is taken away; rule 3 puts back `k+1` copies; rules 2, 5 and 4 one tape, and the counter stays. -/
inductive HydT : Multiset Pat → ℕ → ℕ → Prop
  | done (k : ℕ) : HydT 0 k k
  | zero {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P = .zero → HydT s (k+1) n → HydT (P ::ₘ s) k n
  | succ {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P = .successor → HydT (Multiset.replicate (k+1) (rstep 0 0 (P,k)).1+s) (k+1) n → HydT (P ::ₘ s) k n
  | other {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P ≠ .zero → Raw.case P ≠ .successor → HydT ((rstep 0 0 (P,k)).1 ::ₘ s) k n → HydT (P ::ₘ s) k n

theorem rel_copies {α β : Type} {r : α → β → Prop} {a : α} {b : β} (h : r a b) : ∀ m, Multiset.Rel r (Multiset.replicate m a) (Multiset.replicate m b)
  | 0 => .zero
  | m+1 => by rw [Multiset.replicate_succ,Multiset.replicate_succ]; exact .cons h (rel_copies h m)
theorem HydT.names {s : Multiset Pat} (p : HydT s k n) : ∀ {t}, Multiset.Rel Cn s t → PlayH t k n := by
  induction p with
  | done k => intro t r; rw [Multiset.rel_zero_left.mp r]; exact .done k
  | zero c _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    rw [cn_zero h c]; exact .zero (ih r')
  | @succ P s k n c _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    obtain ⟨v,cv,g⟩ := cn_step h (by rw [c]; decide) k
    rcases g with ⟨-,-,e⟩|⟨e,-⟩|⟨-,-,-,e⟩
    · rw [c] at e; rcases e with e|e <;> cases e
    · rw [e]
      have rr : Multiset.Rel Cn (Multiset.replicate (k+1) (rstep 0 0 (P,k)).1) (Multiset.replicate (k+1) v) := rel_copies cv _
      exact .succ (ih (rr.add r'))
    · rw [c] at e; cases e
  | @other P s k n c d _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    obtain ⟨v,cv,g⟩ := cn_step h c k
    have := ih (.cons cv r')
    rcases g with ⟨e,-⟩|⟨-,-,e⟩|⟨ku,e,-⟩
    · rwa [e] at this
    · exact absurd e d
    · rw [e] at this; exact .lim ku this
theorem HydT.comp {s t : Multiset Pat} (p : HydT s k m) (q : HydT t m n) : HydT (s+t) k n := by
  induction p with
  | done k => rwa [zero_add]
  | zero c _ ih => rw [Multiset.cons_add]; exact .zero c (ih q)
  | succ c _ ih => rw [Multiset.cons_add]; have := ih q; rw [add_assoc] at this; exact .succ c this
  | other c d _ ih => rw [Multiset.cons_add]; have := ih q; rw [Multiset.cons_add] at this; exact .other c d this
/-- **A tape of a chain cone with rank `u`: some play ends at `hyd u k`.** -/
theorem hydT_play (h : Cn P u) (k : ℕ) : HydT {P} k (hyd u k) := by
  have acc := raw_calls_accessible h.2
  induction acc generalizing u k with
  | intro P _ ih =>
    by_cases c : Raw.case P = .zero
    · rw [cn_zero h c,hyd_zero]; exact .zero c (.done _)
    obtain ⟨v,cv,g⟩ := cn_step h c k
    have ih := fun k' => ih _ (rstep_call (t:=0) (d:=0) ⟨_,h.2⟩ c k) cv k'
    rcases g with ⟨e,-,f⟩|⟨e,-,f⟩|⟨ku,e,-,f⟩
    · refine .other c (by rcases f with f|f <;> rw [f] <;> decide) ?_
      rw [← e]; exact ih k
    · refine .succ f ?_
      rw [add_zero,e,hyd_succ]
      have : ∀ m j, HydT (Multiset.replicate m (rstep 0 0 (P,k)).1) j ((hyd v)^[m] j) := by
        intro m
        induction m with
        | zero => exact fun j => .done j
        | succ m jh => intro j; rw [Multiset.replicate_succ,← Multiset.singleton_add,iterate_succ_apply]; exact (ih j).comp (jh _)
      exact this _ _
    · refine .other c (by rw [f]; decide) ?_
      rw [hyd_limit ku,← e]; exact ih k
/-- **A tape of finite rank `i`: the greatest final counter is `hydN i k`.** -/
theorem hydT_greatest (h : Cn P (i • 1)) (k : ℕ) : IsGreatest {n | HydT {P} k n} (hydN i k) :=
  ⟨by have := hydT_play h k; rwa [hyd_nat] at this,fun _ p => (hydra_greatest i k).2 (p.names (.cons h .zero))⟩
/-- Numbers: `hydN` at the ranks 1, 2, 3 for `k = 0` and at rank 2 for `k = 1`; `H` at `ω` and `ω²` for `k = 0`. -/
theorem hyd_ex : (hydN 1 0,hydN 2 0,hydN 3 0,hydN 2 1) = (2,4,14,14) ∧ (hPow 1 0,hPow 2 0) = (2,10) := by decide

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

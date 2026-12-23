import LogicUnity.CrossRepo.RoadCrossRootBasesHydra

/-!
# Runs with `k+1` copies: the greatest final counter for every name

* Convention A (`PlayH`): a successor puts back `k+1` copies and raises the counter, a limit one tape and the counter stays. Convention B (`PlayA`): every name except 0 puts back `k+1` copies of `u[k]` and raises the counter.
* **`copy_list`**, **`all_list`**: for finitely many names, any, the greatest final counter over all strategies is the one of finishing the smallest name first: `chainV hyd l k` and `chainV hydA l k` for the increasing list `l`.
* **`copy_greatest`**, **`all_greatest`**: for one name `u` it is `hyd u k` and `hydA u k`. **`copy_fast`**, **`all_fast`**: both lie between `F_u(k)` and `F_u(k+1)`.
* `GoodV`: what is used of these functions. `rows`: the final counter of a name bounds its number of rows, so after a smaller name is finished the counter is large enough for the next one.
* `down_gap`: `u[n]+1` lies on the way down from `u[n+1]`.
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

variable {u v w x y a b p : CNam} {i j k m n : ℕ} {s t : Multiset CNam} {P Q : Pat} {f : CNam → ℕ → ℕ}

/-! ## The successor of a term lies on the way down from the next term -/

theorem down_gap_aux (u : CNam) (n : ℕ) : ∀ y, fs u n < y → y < u → Down (n+1) y (fs u n+1) := by
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro lo hi
    cases c : y.kindC with
    | zero => rw [zero_iff.mp c] at lo; exact absurd lo (not_lt.mpr (zero_le' _))
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rcases (lt_succ.mp lo).eq_or_lt with e|l
      · rw [e]; exact .refl
      · have a : w < w+1 := lt_succ.mpr le_rfl
        exact .head ⟨succ_ne w,(fs_succ w _).symm⟩ (ih w a l (a.trans hi))
    | limit =>
      have z := (limit_iff.mp c).1
      have l : fs u n < fs y (n+1) := (bachmann lo hi n).trans_lt (fs_strict c (Nat.lt_succ_self n))
      exact .head ⟨z,rfl⟩ (ih _ (fs_lt z _) l ((fs_lt z _).trans hi))
/-- **`u[n]+1` lies on the way down from `u[n+1]`** with the index `n+1`, for every limit `u`. -/
theorem down_gap (h : u.kindC = .limit) (n : ℕ) : Down (n+1) (fs u (n+1)) (fs u n+1) :=
  down_gap_aux u n _ (fs_strict h (Nat.lt_succ_self n)) (fs_lt (limit_iff.mp h).1 _)
/-- A way down that does not end at once goes through the first term. -/
theorem down_inner (d : Down k u v) (h : v < u) : Down k (fs u k) v := by
  rcases d.cases_head with e|⟨c,⟨_,rfl⟩,d⟩
  exacts [absurd e.symm h.ne,d]

/-! ## Values for one name, and their lists -/

/-- What is used of the final counters `f u k` for one name `u`: growth, order along the way down, and at least the number of rows. -/
structure GoodV (f : CNam → ℕ → ℕ) : Prop where
  strict : ∀ u, StrictMono (f u)
  grow : ∀ u n, n < f u n
  down : ∀ {u v n}, Down n u v → f v n ≤ f u n
  rows : ∀ u n, rowsC u ≤ 2^(f u n+1)+1

/-- The names of a list one after the other. -/
def chainV (f : CNam → ℕ → ℕ) (l : List CNam) (k : ℕ) : ℕ := l.foldl (fun k u => f u k) k
theorem chainV_cons (u : CNam) (l : List CNam) (k : ℕ) : chainV f (u::l) k = chainV f l (f u k) := rfl
theorem chainV_append (l l' : List CNam) (k : ℕ) : chainV f (l++l') k = chainV f l' (chainV f l k) := List.foldl_append
theorem chainV_rep (u : CNam) : ∀ m k, chainV f (List.replicate m u) k = (f u)^[m] k
  | 0,_ => rfl
  | m+1,k => by rw [List.replicate_succ,chainV_cons,chainV_rep u m,iterate_succ_apply]

namespace GoodV
variable (g : GoodV f)
include g

theorem mono : ∀ (l : List CNam) {a b : ℕ}, a ≤ b → chainV f l a ≤ chainV f l b
  | [],_,_,h => h
  | u::l,_,_,h => mono l ((g.strict u).monotone h)
theorem len : ∀ (l : List CNam) (a : ℕ), a+l.length ≤ chainV f l a
  | [],_ => le_rfl
  | u::l,a => by have := len l (f u a); have := g.grow u a; rw [chainV_cons,List.length_cons]; omega
theorem rowsL : ∀ (l : List CNam) (a : ℕ), ∀ t ∈ l, rowsC t ≤ 2^(chainV f l a+1)+1
  | u::l,a,t,m => by
    rcases List.mem_cons.mp m with rfl|m
    · refine (g.rows t a).trans (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right ?_ 1)) 1)
      exact (Nat.le_add_right _ _).trans (len g l _)
    · exact rowsL l _ t m
/-- Names below `w` that are reached from the counter on: together at most as many times `w`. -/
theorem swallow : ∀ (l : List CNam) {a b : ℕ}, a ≤ b → (∀ t ∈ l, Down b w t) → chainV f l a ≤ (f w)^[l.length] b
  | [],_,_,h,_ => h
  | u::l,a,b,h,d => by
    rw [chainV_cons,List.length_cons,iterate_succ_apply]
    exact swallow l (((g.strict u).monotone h).trans (g.down (d u List.mem_cons_self))) fun t m => (d t (List.mem_cons_of_mem _ m)).mono (g.grow w b).le
/-- **Every name replaced by the next one of an increasing list.** -/
theorem shift : ∀ (l : List CNam) (x : CNam) {a b : ℕ}, (x::l).Pairwise (· ≤ ·) → (∀ t ∈ x::l, t ≤ v) → rowsC x ≤ 2^(b+1)+1 → a ≤ b →
    chainV f (x::l) a ≤ chainV f (l++[v]) b
  | [],x,a,b,_,h,r,ab => ((g.strict x).monotone ab).trans (g.down (down_norm (h x List.mem_cons_self) (r.trans (Nat.le_succ _))))
  | t::l,x,a,b,srt,h,r,ab => by
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp srt
    rw [chainV_cons,List.cons_append,chainV_cons]
    exact shift l t h2 (fun y m => h y (List.mem_cons_of_mem _ m)) (g.rows t b)
      (((g.strict x).monotone ab).trans (g.down (down_norm (h1 t List.mem_cons_self) (r.trans (Nat.le_succ _)))))
/-- **One copy of `v[k]` instead of `v` in an increasing list**: the names between go before `v`, and nothing is gained. -/
theorem lim_step (z : v ≠ 0) (l : List CNam) (srt : l.Pairwise (· ≤ ·)) (lo : ∀ t ∈ l, fs v k < t) (hi : ∀ t ∈ l, t < v) (h : k ≤ j) :
    chainV f (fs v k::l) j ≤ f v (chainV f l j) := by
  cases l with
  | nil => exact g.down (step_up z h)
  | cons t l =>
    have : chainV f (t::l) (f (fs v k) j) ≤ chainV f (l++[v]) (f t j) :=
      shift g (v:=v) l t srt (fun y m => (hi y m).le) (g.rows t j) (g.down (down_fs (lo t List.mem_cons_self).le (hi t List.mem_cons_self) j))
    rw [chainV_cons]
    refine this.trans (le_of_eq ?_)
    rw [chainV_append]; rfl
/-- **`k+1` copies of `w'` at the counter `k+1`**, together with the names of `l`, against `K+1` times `w` at the counter `K+1`, where `K` is the counter after `l`. -/
theorem copy_step (l l' : List CNam) (len' : l'.length = l.length+(k+1)) (hw : ∀ t ∈ l', Down (chainV f l k+1) w t) :
    chainV f l' (k+1) ≤ (f w)^[chainV f l k+1] (chainV f l k+1) := by
  have a := len g l k
  refine (swallow g l' (b:=chainV f l k+1) (by omega) hw).trans ?_
  obtain ⟨r,hr⟩ : ∃ r, chainV f l k+1 = r+l'.length := ⟨chainV f l k-k-l.length,by omega⟩
  have : ∀ c, (f w)^[l'.length] c ≤ (f w)^[r+l'.length] c := fun c => by
    rw [Function.iterate_add_apply]; exact (Nat.le_add_right _ r).trans (iter_ge (g.grow w) r _)
  exact (this _).trans (by rw [← hr])
end GoodV

/-! ## Increasing lists -/

theorem sorted_mem {l : List CNam} (h : l.Pairwise (· ≤ ·)) (m : v ∈ l) : ∃ A B, l = A++v::B ∧ ∀ x ∈ A, x < v := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    by_cases e : v = x
    · exact ⟨[],l,by rw [e]; rfl,fun x m => by cases m⟩
    · have mj := (List.mem_cons.mp m).resolve_left e
      obtain ⟨A,B,rfl,g⟩ := ih h2 mj
      exact ⟨x::A,B,rfl,fun y i => by
        rcases List.mem_cons.mp i with rfl|i
        exacts [lt_of_le_of_ne (h1 v mj) (Ne.symm e),g y i]⟩
theorem sorted_cut (x : CNam) : ∀ {l : List CNam}, l.Pairwise (· ≤ ·) → ∃ A B, l = A++B ∧ (∀ y ∈ A, y ≤ x) ∧ ∀ y ∈ B, x < y
  | [],_ => ⟨[],[],rfl,by simp,by simp⟩
  | t::l,h => by
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    by_cases q : t ≤ x
    · obtain ⟨A,B,rfl,ga,gb⟩ := sorted_cut x h2
      exact ⟨t::A,B,rfl,fun y m => by rcases List.mem_cons.mp m with rfl|m; exacts [q,ga y m],gb⟩
    · refine ⟨[],t::l,rfl,by simp,fun y m => ?_⟩
      have q := not_le.mp q
      rcases List.mem_cons.mp m with rfl|m; exacts [q,q.trans_le (h1 y m)]
/-- Copies of `x` at their place in an increasing list. -/
theorem sorted_put {A B : List CNam} (h : (A++B).Pairwise (· ≤ ·)) (ga : ∀ y ∈ A, y ≤ x) (gb : ∀ y ∈ B, x ≤ y) (m : ℕ) :
    (A++(List.replicate m x++B)).Pairwise (· ≤ ·) ∧ ((A++(List.replicate m x++B) : List CNam) : Multiset CNam) = Multiset.replicate m x+((A++B : List CNam) : Multiset CNam) := by
  obtain ⟨hA,hB,hAB⟩ := List.pairwise_append.mp h
  refine ⟨List.pairwise_append.mpr ⟨hA,List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),hB,fun a m b i => ?_⟩,fun a m b i => ?_⟩,?_⟩
  · rw [List.eq_of_mem_replicate m]; exact gb b i
  · rcases List.mem_append.mp i with i|i
    · rw [List.eq_of_mem_replicate i]; exact ga a m
    · exact hAB a m b i
  · rw [← Multiset.coe_replicate,Multiset.coe_add]
    refine Multiset.coe_eq_coe.mpr ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
/-- The increasing list of a multiset. -/
noncomputable def incr (s : Multiset CNam) : List CNam := s.sort (· ≤ ·)
theorem incr_sorted (s : Multiset CNam) : (incr s).Pairwise (· ≤ ·) := Multiset.pairwise_sort s _
theorem incr_coe (s : Multiset CNam) : ((incr s : List CNam) : Multiset CNam) = s := Multiset.sort_eq s _

/-! ## Convention A: rule 4 puts back one tape, the counter stays -/

theorem hardy_le_hyd (u : CNam) (n : ℕ) : hardy u n ≤ hyd u n := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases c : u.kindC with
    | zero => rw [zero_iff.mp c,hardy_zero,hyd_zero]; omega
    | limit => rw [hardy_limit c,hyd_limit c]; exact ih _ (fs_lt (limit_iff.mp c).1 n) n
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rw [hardy_succ,hyd_succ,iterate_succ_apply]
      exact (ih w (lt_succ.mpr le_rfl) _).trans ((Nat.le_add_right _ n).trans (iter_ge (lt_hyd w) n _))
theorem rows_pow {r n : ℕ} (h : r ≤ n+2) : r ≤ 2^(n+1)+1 := by have : n+1 < 2^(n+1) := Nat.lt_two_pow_self; omega
theorem down_ind (h : ∀ u, u ≠ 0 → f (fs u n) n ≤ f u n) (d : Down n u v) : f v n ≤ f u n := by
  induction d with
  | refl => exact le_rfl
  | tail _ q ih => obtain ⟨z,rfl⟩ := q; exact (h _ z).trans ih
theorem good_hyd : GoodV hyd where
  strict := hyd_strict
  grow := lt_hyd
  down := down_ind fun u z => by
    cases c : u.kindC with
    | zero => exact absurd (zero_iff.mp c) z
    | limit => exact (hyd_limit c _).ge
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rw [fs_succ,hyd_succ,iterate_succ_apply]
      exact ((hyd_strict w).monotone (Nat.le_succ _)).trans ((Nat.le_add_right _ _).trans (iter_ge (lt_hyd w) _ _))
  rows u n := rows_pow (by have := rows_hardy u n; have := hardy_le_hyd u n; omega)

/-- **Every strategy, every name.** Finitely many names, listed in increasing order, `k+1` copies at rule 3: no play ends later than the one that finishes the smallest name first. -/
theorem copy_le (p : PlayH s k n) : ∀ {l : List CNam}, l.Pairwise (· ≤ ·) → s = (l : Multiset CNam) → n ≤ chainV hyd l k := by
  have g := good_hyd
  induction p with
  | done k => intro l _ _; exact (Nat.le_add_right _ _).trans (g.len l k)
  | @zero s k n p ih =>
    intro l h e
    obtain ⟨A,B,rfl,q⟩ := sorted_mem h (Multiset.mem_coe.mp (e ▸ Multiset.mem_cons_self _ _))
    have : A = [] := List.eq_nil_iff_forall_not_mem.mpr fun x m => absurd (q x m) (not_lt.mpr (zero_le' _))
    subst this
    rw [coe_mid] at e
    have := ih (List.pairwise_cons.mp h).2 ((Multiset.cons_inj_right _).mp e)
    rw [List.nil_append,chainV_cons,hyd_zero]; exact this
  | @succ u s k n p ih =>
    intro l h e
    obtain ⟨A,B,rfl,q⟩ := sorted_mem h (Multiset.mem_coe.mp (e ▸ Multiset.mem_cons_self _ _))
    rw [coe_mid] at e
    have e := (Multiset.cons_inj_right _).mp e
    obtain ⟨hA,hB,hAB⟩ := List.pairwise_append.mp h
    obtain ⟨hB,hB'⟩ := List.pairwise_cons.mp hB
    have uu : u < u+1 := lt_succ.mpr le_rfl
    obtain ⟨srt,ce⟩ := sorted_put (x:=u) (List.pairwise_append.mpr ⟨hA,hB',fun a m b i => (q a m).le.trans (hB b i)⟩) (fun y m => lt_succ.mp (q y m)) (fun y m => uu.le.trans (hB y m)) (k+1)
    refine (ih srt (by rw [ce,e])).trans ?_
    rw [← List.append_assoc,chainV_append,chainV_append A ((u+1)::B),chainV_cons,hyd_succ]
    refine g.mono B (g.copy_step A _ (by rw [List.length_append,List.length_replicate]) fun t m => ?_)
    rcases List.mem_append.mp m with m|m
    · refine (down_norm (lt_succ.mp (q t m)) ((g.rowsL A k t m).trans (Nat.le_succ _))).mono (Nat.le_succ _)
    · rw [List.eq_of_mem_replicate m]; exact .refl
  | @lim u s k n c p ih =>
    intro l h e
    have z := (limit_iff.mp c).1
    obtain ⟨A,B,rfl,q⟩ := sorted_mem h (Multiset.mem_coe.mp (e ▸ Multiset.mem_cons_self _ _))
    rw [coe_mid] at e
    have e := (Multiset.cons_inj_right _).mp e
    obtain ⟨hA,hB,hAB⟩ := List.pairwise_append.mp h
    obtain ⟨hB,hB'⟩ := List.pairwise_cons.mp hB
    obtain ⟨A1,A2,rfl,q1,q2⟩ := sorted_cut (fs u k) hA
    have lu := fs_lt z k
    have hh : (A1++(A2++B)).Pairwise (· ≤ ·) := by
      rw [← List.append_assoc]; exact List.pairwise_append.mpr ⟨hA,hB',fun a m b i => (q a m).le.trans (hB b i)⟩
    obtain ⟨srt,ce⟩ := sorted_put (x:=fs u k) hh q1 (fun y m => by
      rcases List.mem_append.mp m with m|m
      exacts [(q2 y m).le,lu.le.trans (hB y m)]) 1
    refine (ih srt (by rw [ce,e,List.append_assoc]; rfl)).trans ?_
    rw [chainV_append,chainV_append (A1++A2),chainV_append A1,chainV_cons]
    have : List.replicate 1 (fs u k)++(A2++B) = (fs u k::A2)++B := rfl
    rw [this,chainV_append]
    exact g.mono B (g.lim_step z A2 (List.pairwise_append.mp hA).2.1 q2 (fun t m => q t (List.mem_append_right _ m)) ((Nat.le_add_right _ _).trans (g.len A1 k)))

theorem run_play : ∀ (l : List CNam) (k : ℕ), PlayH (l : Multiset CNam) k (chainV hyd l k)
  | [],k => .done k
  | u::l,k => (hyd_play u k).comp (run_play l _)
/-- **Finitely many names in increasing order: the greatest final counter over all strategies.** -/
theorem copy_list {l : List CNam} (h : l.Pairwise (· ≤ ·)) (k : ℕ) : IsGreatest {n | PlayH (l : Multiset CNam) k n} (chainV hyd l k) :=
  ⟨run_play l k,fun _ p => copy_le p h rfl⟩
/-- The same for a multiset. -/
theorem copy_multiset (s : Multiset CNam) (k : ℕ) : IsGreatest {n | PlayH s k n} (chainV hyd (incr s) k) := by
  have := copy_list (incr_sorted s) k; rwa [incr_coe] at this
/-- **One name `u`, any**: the greatest final counter over all strategies is `hyd u k`. -/
theorem copy_greatest (u : CNam) (k : ℕ) : IsGreatest {n | PlayH {u} k n} (hyd u k) := copy_list (l:=[u]) (List.pairwise_singleton _ _) k
/-- **The index is moved by less than 1**: every play from `u` at `k` ends below `F_u(k+1)`, and one ends at `F_u(k)` or later. -/
theorem copy_fast (u : CNam) (k : ℕ) : (∀ n, PlayH {u} k n → n < fast u (k+1)) ∧ ∃ n, PlayH {u} k n ∧ fast u k ≤ n :=
  ⟨fun _ p => ((copy_greatest u k).2 p).trans_lt (hyd_between u k).2,_,hyd_play u k,(hyd_between u k).1⟩

/-! ## Convention B: rule 4 also puts back `k+1` copies and raises the counter -/

/-- **`k+1` copies at every call.** A name 0 is taken away; every other name `u` is replaced by `k+1` copies of `u[k]`; both raise the counter by 1. -/
inductive PlayA : Multiset CNam → ℕ → ℕ → Prop
  | done (k : ℕ) : PlayA 0 k k
  | zero {s : Multiset CNam} {k n : ℕ} : PlayA s (k+1) n → PlayA (0 ::ₘ s) k n
  | call {u : CNam} {s : Multiset CNam} {k n : ℕ} : u ≠ 0 → PlayA (Multiset.replicate (k+1) (fs u k)+s) (k+1) n → PlayA (u ::ₘ s) k n
/-- The final counter for one name, if the copies are finished one after the other. -/
def hydA (u : CNam) (n : ℕ) : ℕ := if h : u = 0 then n+1 else (fun m => hydA (fs u n) m)^[n+1] (n+1)
termination_by u
decreasing_by exact fs_lt h n
theorem hydA_zero (n : ℕ) : hydA 0 n = n+1 := by rw [hydA,dif_pos rfl]
theorem hydA_call (h : u ≠ 0) (n : ℕ) : hydA u n = (hydA (fs u n))^[n+1] (n+1) := by rw [hydA,dif_neg h]
theorem hydA_succ (u : CNam) (n : ℕ) : hydA (u+1) n = (hydA u)^[n+1] (n+1) := by rw [hydA_call (succ_ne u),fs_succ]
/-- From bounds at `w` to bounds for `n+1` copies. -/
theorem copies_between (h : ∀ n, fast w n ≤ hydA w n ∧ hydA w n < fast w (n+1)) (n : ℕ) :
    fast (w+1) n ≤ (hydA w)^[n+1] (n+1) ∧ (hydA w)^[n+1] (n+1) < fast (w+1) (n+1) := by
  rw [fast_succ,fast_succ]
  have shift : ∀ k a, (hydA w)^[k] a+1 ≤ (fast w)^[k] (a+1) := by
    intro k
    induction k with
    | zero => intro a; exact le_rfl
    | succ k jh =>
      intro a
      rw [iterate_succ_apply,iterate_succ_apply]
      exact (jh _).trans (((fast_strict w).monotone.iterate k) (h a).2)
  constructor
  · have : Monotone (hydA w) → (fast w)^[n+1] n ≤ (hydA w)^[n+1] (n+1) := fun m => iter_le (fun n => (h n).1) m _ (Nat.le_succ n)
    exact this (strictMono_nat_of_lt_succ fun n => (h n).2.trans_le (h (n+1)).1).monotone
  · refine (Nat.lt_of_succ_le (shift (n+1) (n+1))).trans_le ?_
    rw [iterate_succ_apply (fast w) (n+1)]
    exact ((fast_strict w).monotone.iterate (n+1)) (lt_fast w (n+1))
/-- **The same bounds under convention B**: `F_u(n) ≤ hydA u n < F_u(n+1)` for every name. -/
theorem hydA_between (u : CNam) (n : ℕ) : fast u n ≤ hydA u n ∧ hydA u n < fast u (n+1) := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases c : u.kindC with
    | zero => rw [zero_iff.mp c,fast_zero,fast_zero,hydA_zero]; omega
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [hydA_succ]; exact copies_between (ih w (lt_succ.mpr le_rfl)) n
    | limit =>
      have z := (limit_iff.mp c).1
      obtain ⟨a,b⟩ := copies_between (ih _ (fs_lt z n)) n
      rw [hydA_call z,fast_limit c,fast_limit c]
      exact ⟨(fast_down (.head ⟨succ_ne _,(fs_succ _ _).symm⟩ .refl)).trans a,b.trans_le (fast_down (down_gap c n))⟩
/-- **What the copies at a limit give**: for a limit `u` the value lies between two values of `F` at `u[n]+1`. -/
theorem hydA_limit (h : u.kindC = .limit) (n : ℕ) : hydA u n = hydA (fs u n+1) n ∧ fast (fs u n+1) n ≤ hydA u n ∧ hydA u n < fast (fs u n+1) (n+1) := by
  have e : hydA u n = hydA (fs u n+1) n := by rw [hydA_succ,hydA_call (limit_iff.mp h).1]
  exact ⟨e,e ▸ hydA_between _ n⟩
theorem hydA_strict (u : CNam) : StrictMono (hydA u) := strictMono_nat_of_lt_succ fun n => (hydA_between u n).2.trans_le (hydA_between u (n+1)).1
theorem lt_hydA (u : CNam) (n : ℕ) : n < hydA u n := (lt_fast u n).trans_le (hydA_between u n).1
/-- Convention A is at most convention B. -/
theorem hyd_le_hydA (u : CNam) (n : ℕ) : hyd u n ≤ hydA u n := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases c : u.kindC with
    | zero => rw [zero_iff.mp c,hydA_zero,hyd_zero]
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [hydA_succ,hyd_succ]; exact iter_le (ih w (lt_succ.mpr le_rfl)) (hydA_strict w).monotone _ le_rfl
    | limit =>
      have z := (limit_iff.mp c).1
      rw [hyd_limit c,hydA_call z,iterate_succ_apply]
      exact ((ih _ (fs_lt z n) n).trans ((hydA_strict _).monotone (Nat.le_succ n))).trans ((Nat.le_add_right _ _).trans (iter_ge (lt_hydA _) n _))
theorem good_hydA : GoodV hydA where
  strict := hydA_strict
  grow := lt_hydA
  down := down_ind fun u z => by
    rw [hydA_call z,iterate_succ_apply]
    exact ((hydA_strict _).monotone (Nat.le_succ _)).trans ((Nat.le_add_right _ _).trans (iter_ge (lt_hydA _) _ _))
  rows u n := rows_pow (by have := rows_hardy u n; have := hardy_le_hyd u n; have := hyd_le_hydA u n; omega)

/-- **Every strategy, every name, convention B**: again no play ends later than the one that finishes the smallest name first. -/
theorem all_le (p : PlayA s k n) : ∀ {l : List CNam}, l.Pairwise (· ≤ ·) → s = (l : Multiset CNam) → n ≤ chainV hydA l k := by
  have g := good_hydA
  induction p with
  | done k => intro l _ _; exact (Nat.le_add_right _ _).trans (g.len l k)
  | @zero s k n p ih =>
    intro l h e
    obtain ⟨A,B,rfl,q⟩ := sorted_mem h (Multiset.mem_coe.mp (e ▸ Multiset.mem_cons_self _ _))
    have : A = [] := List.eq_nil_iff_forall_not_mem.mpr fun x m => absurd (q x m) (not_lt.mpr (zero_le' _))
    subst this
    rw [coe_mid] at e
    have := ih (List.pairwise_cons.mp h).2 ((Multiset.cons_inj_right _).mp e)
    rw [List.nil_append,chainV_cons,hydA_zero]; exact this
  | @call u s k n z p ih =>
    intro l h e
    obtain ⟨A,B,rfl,q⟩ := sorted_mem h (Multiset.mem_coe.mp (e ▸ Multiset.mem_cons_self _ _))
    rw [coe_mid] at e
    have e := (Multiset.cons_inj_right _).mp e
    obtain ⟨hA,hB,hAB⟩ := List.pairwise_append.mp h
    obtain ⟨hB,hB'⟩ := List.pairwise_cons.mp hB
    obtain ⟨A1,A2,rfl,q1,q2⟩ := sorted_cut (fs u k) hA
    have lu := fs_lt z k
    have hh : (A1++(A2++B)).Pairwise (· ≤ ·) := by
      rw [← List.append_assoc]; exact List.pairwise_append.mpr ⟨hA,hB',fun a m b i => (q a m).le.trans (hB b i)⟩
    obtain ⟨srt,ce⟩ := sorted_put (x:=fs u k) hh q1 (fun y m => by
      rcases List.mem_append.mp m with m|m
      exacts [(q2 y m).le,lu.le.trans (hB y m)]) (k+1)
    refine (ih srt (by rw [ce,e,List.append_assoc])).trans ?_
    rw [show A1++(List.replicate (k+1) (fs u k)++(A2++B)) = (A1++(List.replicate (k+1) (fs u k)++A2))++B by simp only [List.append_assoc],
      chainV_append,chainV_append (A1++A2),chainV_cons,hydA_call z]
    have kK := (Nat.le_add_right _ _).trans (g.len (A1++A2) k)
    have old : ∀ t ∈ A1++A2, Down (chainV hydA (A1++A2) k+1) (fs u (chainV hydA (A1++A2) k)) t := fun t m =>
      (down_inner (down_norm (q t m).le ((g.rowsL _ k t m).trans (Nat.le_succ _))) (q t m)).mono (Nat.le_succ _)
    refine g.mono B (g.copy_step (A1++A2) _ (by simp only [List.length_append,List.length_replicate]; omega) fun t m => ?_)
    rcases List.mem_append.mp m with m|m
    · exact old t (List.mem_append_left _ m)
    rcases List.mem_append.mp m with m|m
    · rw [List.eq_of_mem_replicate m]; exact (down_inner (step_up z kK) lu).mono (Nat.le_succ _)
    · exact old t (List.mem_append_right _ m)

theorem PlayA.comp (p : PlayA s k m) (q : PlayA t m n) : PlayA (s+t) k n := by
  induction p with
  | done k => rwa [zero_add]
  | zero _ ih => rw [Multiset.cons_add]; exact .zero (ih q)
  | call z _ ih => rw [Multiset.cons_add]; have := ih q; rw [add_assoc] at this; exact .call z this
theorem PlayA.rep (h : ∀ k, PlayA {u} k (hydA u k)) : ∀ m k, PlayA (Multiset.replicate m u) k ((hydA u)^[m] k)
  | 0,k => .done k
  | m+1,k => by rw [Multiset.replicate_succ,← Multiset.singleton_add,iterate_succ_apply]; exact (h k).comp (PlayA.rep h m _)
theorem hydA_play (u : CNam) (k : ℕ) : PlayA {u} k (hydA u k) := by
  induction u using WellFoundedLT.induction generalizing k with
  | ind u ih =>
    by_cases z : u = 0
    · rw [z,hydA_zero]; exact .zero (.done _)
    · rw [hydA_call z]
      refine .call z ?_
      rw [add_zero]; exact PlayA.rep (ih _ (fs_lt z k)) _ _
theorem all_play : ∀ (l : List CNam) (k : ℕ), PlayA (l : Multiset CNam) k (chainV hydA l k)
  | [],k => .done k
  | u::l,k => (hydA_play u k).comp (all_play l _)
/-- **Convention B, finitely many names in increasing order: the greatest final counter over all strategies.** -/
theorem all_list {l : List CNam} (h : l.Pairwise (· ≤ ·)) (k : ℕ) : IsGreatest {n | PlayA (l : Multiset CNam) k n} (chainV hydA l k) :=
  ⟨all_play l k,fun _ p => all_le p h rfl⟩
theorem all_greatest (u : CNam) (k : ℕ) : IsGreatest {n | PlayA {u} k n} (hydA u k) := all_list (l:=[u]) (List.pairwise_singleton _ _) k
/-- **Also under convention B the index is moved by less than 1.** -/
theorem all_fast (u : CNam) (k : ℕ) : (∀ n, PlayA {u} k n → n < fast u (k+1)) ∧ ∃ n, PlayA {u} k n ∧ fast u k ≤ n :=
  ⟨fun _ p => ((all_greatest u k).2 p).trans_lt (hydA_between u k).2,_,hydA_play u k,(hydA_between u k).1⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

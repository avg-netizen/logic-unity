import LogicUnity.CrossRepo.RoadCrossRootBasesHydra
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteRun
import LogicUnity.CrossRepo.RoadCrossRootOpsFundEx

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

/-! ## Against `F` at the names and `H` at the natural sum of the powers -/

/-- **Lists, convention A**: between the values of `F` one after the other from `k` and from `k+1`. -/
theorem chain_fast : ∀ (l : List CNam) (k : ℕ), chainV fast l k ≤ chainV hyd l k ∧ chainV hyd l k < chainV fast l (k+1)
  | [],k => ⟨le_rfl,Nat.lt_succ_self k⟩
  | u::l,k => by
    have m : ∀ (l : List CNam) {a b : ℕ}, a ≤ b → chainV fast l a ≤ chainV fast l b := fun l => by
      induction l with
      | nil => exact fun h => h
      | cons u l ih => exact fun h => ih ((fast_strict u).monotone h)
    exact ⟨(m l (hyd_between u k).1).trans (chain_fast l _).1,(chain_fast l _).2.trans_le (m l (hyd_between u k).2)⟩
/-- **Lists, convention B**: the same bounds. -/
theorem chainA_fast : ∀ (l : List CNam) (k : ℕ), chainV fast l k ≤ chainV hydA l k ∧ chainV hydA l k < chainV fast l (k+1)
  | [],k => ⟨le_rfl,Nat.lt_succ_self k⟩
  | u::l,k => by
    have m : ∀ (l : List CNam) {a b : ℕ}, a ≤ b → chainV fast l a ≤ chainV fast l b := fun l => by
      induction l with
      | nil => exact fun h => h
      | cons u l ih => exact fun h => ih ((fast_strict u).monotone h)
    exact ⟨(m l (hydA_between u k).1).trans (chainA_fast l _).1,(chainA_fast l _).2.trans_le (m l (hydA_between u k).2)⟩
/-- **No other order of the names gives more**, for both conventions. -/
theorem order_best {l l' : List CNam} (h : l'.Pairwise (· ≤ ·)) (e : l.Perm l') (k : ℕ) : chainV hyd l k ≤ chainV hyd l' k ∧ chainV hydA l k ≤ chainV hydA l' k :=
  ⟨copy_le (run_play l k) h (Multiset.coe_eq_coe.mpr e),all_le (all_play l k) h (Multiset.coe_eq_coe.mpr e)⟩

/-! ## Two names: the wrong order is strictly worse -/

namespace GoodV
variable (g : GoodV f)
include g
theorem strictL : ∀ (l : List CNam) {a b : ℕ}, a < b → chainV f l a < chainV f l b
  | [],_,_,h => h
  | u::l,_,_,h => strictL l (g.strict u h)
theorem order_copies (K : ℕ) (kK : k < K) (hx : Down (K+1) w x) (ha : Down (K+1) w a) : f a ((f x)^[k+1] (k+1)) < (f w)^[K+1] (K+1) := by
  have e : f a ((f x)^[k+1] (k+1)) = chainV f (List.replicate (k+1) x++[a]) (k+1) := by rw [chainV_append,chainV_rep]; rfl
  rw [e]
  refine (g.strictL _ (Nat.succ_lt_succ kK)).trans_le ((g.swallow (w:=w) _ le_rfl fun t m => ?_).trans ?_)
  · rcases List.mem_append.mp m with m|m
    · rw [List.eq_of_mem_replicate m]; exact hx
    · rw [List.mem_singleton.mp m]; exact ha
  · rw [List.length_append,List.length_replicate,List.length_singleton]
    obtain ⟨r,hr⟩ : ∃ r, K+1 = r+(k+1+1) := ⟨K-k-1,by omega⟩
    have : ∀ c, (f w)^[k+1+1] c ≤ (f w)^[r+(k+1+1)] c := fun c => by
      rw [Function.iterate_add_apply (f w) r (k+1+1)]; exact (Nat.le_add_right _ r).trans (iter_ge (g.grow w) r _)
    exact (this _).trans (by rw [← hr])
end GoodV
/-- **The larger of two names first is strictly worse**, convention B, for every counter. -/
theorem orderA_strict (h : a < b) (k : ℕ) : hydA a (hydA b k) < hydA b (hydA a k) := by
  have g := good_hydA
  have z : b ≠ 0 := fun e => absurd (e ▸ h) (not_lt.mpr (zero_le' _))
  have kK := lt_hydA a k
  rw [hydA_call z k,hydA_call z (hydA a k)]
  exact g.order_copies _ kK ((down_inner (step_up z kK.le) (fs_lt z k)).mono (Nat.le_succ _))
    ((down_inner (down_norm h.le ((g.rows a k).trans (Nat.le_succ _))) h).mono (Nat.le_succ _))
/-- **The larger of two names first is strictly worse**, convention A, for every counter. -/
theorem order_strict (h : a < b) (k : ℕ) : hyd a (hyd b k) < hyd b (hyd a k) := by
  have g := good_hyd
  have kK := lt_hyd a k
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have d := down_norm h.le ((g.rows a k).trans (Nat.le_succ _))
    cases c : b.kindC with
    | zero => rw [zero_iff.mp c] at h; exact absurd h (not_lt.mpr (zero_le' _))
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rw [hyd_succ,hyd_succ]
      have := down_inner d h
      rw [fs_succ] at this
      exact g.order_copies _ kK .refl (this.mono (Nat.le_succ _))
    | limit =>
      have z := (limit_iff.mp c).1
      rw [hyd_limit c k]
      rcases lt_or_ge a (fs b k) with l|l
      · exact (ih _ (fs_lt z k) l).trans_le (g.down (step_up z kK.le))
      · have a1 : hyd a (hyd (fs b k) k) ≤ hyd a (hyd a k) := (hyd_strict a).monotone (g.down (down_fs l h k))
        refine a1.trans_lt (lt_of_lt_of_le ?_ (g.down (down_norm_next h (g.rows a k))))
        rw [hyd_succ,iterate_succ_apply]
        exact (hyd_strict a (Nat.lt_succ_self _)).trans_le ((Nat.le_add_right _ _).trans (iter_ge (lt_hyd a) _ _))

theorem sorted_or (l : List CNam) : l.Pairwise (· ≤ ·) ∨ ∃ A b a B, l = A++b::a::B ∧ a < b := by
  induction l with
  | nil => exact .inl .nil
  | cons x l ih =>
    rcases ih with h|⟨A,b,a,B,rfl,h⟩
    · cases l with
      | nil => exact .inl (List.pairwise_singleton _ _)
      | cons y l =>
        rcases le_or_gt x y with q|q
        · refine .inl (List.pairwise_cons.mpr ⟨fun t m => ?_,h⟩)
          rcases List.mem_cons.mp m with rfl|m
          exacts [q,q.trans ((List.pairwise_cons.mp h).1 t m)]
        · exact .inr ⟨[],x,y,l,rfl,q⟩
    · exact .inr ⟨x::A,b,a,B,rfl,h⟩
/-- **Among all orders of the names only the increasing one gives the greatest value**, for both conventions. -/
theorem order_only {l l' : List CNam} (h : l'.Pairwise (· ≤ ·)) (e : l.Perm l') (k : ℕ) (q : chainV hyd l k = chainV hyd l' k ∨ chainV hydA l k = chainV hydA l' k) : l = l' := by
  rcases sorted_or l with s|⟨A,b,a,B,rfl,ab⟩
  · exact e.eq_of_pairwise (fun _ _ _ _ => le_antisymm) s h
  · exfalso
    have e' : (A++a::b::B).Perm l' := ((List.Perm.swap b a B).append_left A).trans e
    obtain ⟨m1,m2⟩ := order_best h e' k
    rcases q with q|q
    · rw [← q,chainV_append,chainV_append] at m1
      exact absurd m1 (not_le.mpr (good_hyd.strictL B (order_strict ab _)))
    · rw [← q,chainV_append,chainV_append] at m2
      exact absurd m2 (not_le.mpr (good_hydA.strictL B (orderA_strict ab _)))

/-- **`hyd` at `u` is at most the Hardy function at `ω^u`**, below `ε₀`, at the same counter. -/
theorem hyd_le_hardy (h : u.ord < ε₀) (hp : p.ord = ω^u.ord) (n : ℕ) : hyd u n ≤ hardy p n := by
  induction u using WellFoundedLT.induction generalizing p n with
  | ind u ih =>
    cases k : u.kindC with
    | zero =>
      obtain rfl := zero_iff.mp k
      obtain rfl : p = 1 := ord_inj (by rw [hp,ord_zero,opow_zero,ord_one])
      rw [hyd_zero,hardy_one]
    | succ =>
      obtain ⟨v,rfl⟩ := succ_iff.mp k
      have a : v < v+1 := lt_succ.mpr le_rfl
      obtain ⟨g,hg⟩ := ord_onto (x:=ω^v.ord) ((opow_le_opow_right omega0_pos (le_ord.mp a.le)).trans_lt (hp ▸ p.ord_lt))
      have ig : Indec g := indec_pow.mpr ⟨_,hg⟩
      obtain rfl : p = g.mulW := ord_inj (by rw [ord_mulW,hp,hg,ord_add,ord_one,opow_add_one])
      have i := ih v a ((lt_ord.mp a).trans h) hg
      have gr : ∀ n, n < hardy g n := fun n => (lt_hyd v n).trans_le (i n)
      rw [hyd_succ,hardy_mulW ig]
      have two : n+2 ≤ 2^(n+1) := by have : n+1 < 2^(n+1) := Nat.lt_two_pow_self; omega
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le two
      rw [hr,Nat.add_comm (n+2) r,Function.iterate_add_apply (hardy g) r (n+2) n]
      refine (iter_le i (hardy_strict g).monotone (n+1) (Nat.succ_le_of_lt (gr n))).trans ?_
      rw [← iterate_succ_apply]
      exact (Nat.le_add_right _ _).trans (iter_ge gr r _)
    | limit =>
      have l := (u.kindC_spec _).mp k
      have lp : p.kindC = .limit := (p.kindC_spec _).mpr (by change IsSuccLimit p.ord; rw [hp]; exact pow_lim (lim_ne l))
      have q : S0 u.ord n < u.ord := sys0.lt h l _
      obtain ⟨v,hv⟩ := ord_onto (q.trans u.ord_lt)
      have vu : v < u := lt_ord.mpr (by rw [hv]; exact q)
      have i := ih v vu ((lt_ord.mp vu).trans h) (p:=fs p n) (by rw [fs_pow_lim h l hp,hv]) n
      rw [hardy_limit lp,hyd_limit k]
      exact le_trans (good_hyd.down (down_entry h l (fs_mathlib h k n) hv (Nat.add_le_add_left (shift_le_late _) _) n)) i

/-- `ps` are names of the powers `ω^u` for the names `u` of `l`, all below `ε₀`. -/
abbrev PowsL (l ps : List CNam) : Prop := List.Forall₂ (fun u p => u.ord < ε₀ ∧ p.ord = ω^u.ord) l ps
/-- **Lists, convention A: at most `H` at the natural sum of the powers, at the same counter.** -/
theorem chain_hardy {l ps : List CNam} (h : PowsL l ps) : ∀ k, chainV hyd l k ≤ hardy (nsumL ps) k := by
  induction h with
  | nil => intro k; rw [nsumL,List.foldr_nil,hardy_zero]; rfl
  | @cons u p l ps h _ ih =>
    intro k
    rw [chainV_cons,nsumL,List.foldr_cons,← nsumL]
    exact ((ih _).trans ((hardy_strict _).monotone (hyd_le_hardy h.1 h.2 k))).trans (left_le p _ k)
/-- **Lists, convention B: below `H` at the natural sum of the powers, at the next counter.** -/
theorem chainA_hardy {l ps : List CNam} (h : PowsL l ps) : ∀ k, chainV hydA l k < hardy (nsumL ps) (k+1) := by
  induction h with
  | nil => intro k; rw [nsumL,List.foldr_nil,hardy_zero]; exact Nat.lt_succ_self k
  | @cons u p l ps h _ ih =>
    intro k
    rw [chainV_cons,nsumL,List.foldr_cons,← nsumL]
    exact ((ih _).trans_le ((hardy_strict _).monotone ((Nat.succ_le_of_lt (hydA_between u k).2).trans (fast_le_hardy0 h.1 h.2 _)))).trans_le (left_le p _ _)
/-- **Every strategy with `k+1` copies against the counter without copies**: below `ε₀` a play from the names of `l` ends at most at `H_s(k)`, and under convention B before `H_s(k+1)`; `s` is the natural sum of the `ω^u`. -/
theorem copy_hardy {l ps : List CNam} (h : PowsL l ps) (k : ℕ) :
    (∀ n, PlayH (l : Multiset CNam) k n → n ≤ hardy (nsumL ps) k) ∧ ∀ n, PlayA (l : Multiset CNam) k n → n < hardy (nsumL ps) (k+1) := by
  have srt := incr_sorted (l : Multiset CNam)
  have e := incr_coe (l : Multiset CNam)
  obtain ⟨qs,h',pq⟩ : ∃ qs, PowsL (incr (l : Multiset CNam)) qs ∧ ps.Perm qs := by
    obtain ⟨qs,a,b⟩ := List.perm_comp_forall₂ (Multiset.coe_eq_coe.mp e) h
    exact ⟨qs,a,b.symm⟩
  have es : nsumL qs = nsumL ps := (List.Perm.foldr_eq (f:=nsum) (lcomm:=⟨fun a b c => by rw [← nsum_assoc,nsum_comm a b,nsum_assoc]⟩) pq 0).symm
  exact ⟨fun n p => (copy_le p srt e.symm).trans (es ▸ chain_hardy h' k),fun n p => (all_le p srt e.symm).trans_lt (es ▸ chainA_hardy h' k)⟩

/-! ## On tapes -/

/-- Convention B on tapes: a tape at rule 1 is taken away; rules 3 and 4 put back `k+1` copies of the call and raise the counter; rules 2 and 5 put back one tape, and the counter stays. -/
inductive HydB : Multiset Pat → ℕ → ℕ → Prop
  | done (k : ℕ) : HydB 0 k k
  | zero {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P = .zero → HydB s (k+1) n → HydB (P ::ₘ s) k n
  | call {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P = .successor ∨ Raw.case P = .limit → HydB (Multiset.replicate (k+1) (rstep 0 0 (P,k)).1+s) (k+1) n → HydB (P ::ₘ s) k n
  | other {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P = .M ∨ Raw.case P = .del → HydB ((rstep 0 0 (P,k)).1 ::ₘ s) k n → HydB (P ::ₘ s) k n

theorem HydB.names {s : Multiset Pat} (p : HydB s k n) : ∀ {t}, Multiset.Rel Cn s t → PlayA t k n := by
  induction p with
  | done k => intro t r; rw [Multiset.rel_zero_left.mp r]; exact .done k
  | zero c _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    rw [cn_zero h c]; exact .zero (ih r')
  | @call P s k n c _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    obtain ⟨v,cv,g⟩ := cn_step h (by rcases c with c|c <;> rw [c] <;> decide) k
    have rr : Multiset.Rel Cn (Multiset.replicate (k+1) (rstep 0 0 (P,k)).1) (Multiset.replicate (k+1) v) := rel_copies cv _
    have go := ih (rr.add r')
    rcases g with ⟨-,-,e⟩|⟨e,-⟩|⟨ku,e,-⟩
    · rcases c with c|c <;> rw [c] at e <;> rcases e with e|e <;> cases e
    · rw [e]; exact .call (succ_ne v) (by rw [fs_succ]; exact go)
    · rw [e] at go; exact .call (limit_iff.mp ku).1 go
  | @other P s k n c _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    obtain ⟨v,cv,g⟩ := cn_step h (by rcases c with c|c <;> rw [c] <;> decide) k
    have go := ih (.cons cv r')
    rcases g with ⟨e,-⟩|⟨-,-,e⟩|⟨-,-,-,e⟩
    · rwa [e] at go
    all_goals rcases c with c|c <;> rw [c] at e <;> cases e
theorem HydB.comp {s t : Multiset Pat} (p : HydB s k m) (q : HydB t m n) : HydB (s+t) k n := by
  induction p with
  | done k => rwa [zero_add]
  | zero c _ ih => rw [Multiset.cons_add]; exact .zero c (ih q)
  | call c _ ih => rw [Multiset.cons_add]; have := ih q; rw [add_assoc] at this; exact .call c this
  | other c _ ih => rw [Multiset.cons_add]; have := ih q; rw [Multiset.cons_add] at this; exact .other c this
theorem hydB_play (h : Cn P u) (k : ℕ) : HydB {P} k (hydA u k) := by
  have acc := raw_calls_accessible h.2
  induction acc generalizing u k with
  | intro P _ ih =>
    by_cases c : Raw.case P = .zero
    · rw [cn_zero h c,hydA_zero]; exact .zero c (.done _)
    obtain ⟨v,cv,g⟩ := cn_step h c k
    have ih := fun k' => ih _ (rstep_call (t:=0) (d:=0) ⟨_,h.2⟩ c k) cv k'
    have copies : ∀ m j, HydB (Multiset.replicate m (rstep 0 0 (P,k)).1) j ((hydA v)^[m] j) := by
      intro m
      induction m with
      | zero => exact fun j => .done j
      | succ m jh => intro j; rw [Multiset.replicate_succ,← Multiset.singleton_add,iterate_succ_apply]; exact (ih j).comp (jh _)
    rcases g with ⟨e,-,f⟩|⟨e,-,f⟩|⟨ku,e,-,f⟩
    · refine .other f ?_
      rw [← e]; exact ih k
    · refine .call (.inl f) ?_
      rw [add_zero,e,hydA_succ]; exact copies _ _
    · refine .call (.inr f) ?_
      rw [add_zero,hydA_call (limit_iff.mp ku).1,← e]; exact copies _ _
/-- **Tapes of the chain cones whose ranks `l` are in increasing order: the greatest final counter over all strategies**, for both conventions. -/
theorem tapes_greatest {Ps : List Pat} {l : List CNam} (r : List.Forall₂ Cn Ps l) (h : l.Pairwise (· ≤ ·)) (k : ℕ) :
    IsGreatest {n | HydT (Ps : Multiset Pat) k n} (chainV hyd l k) ∧ IsGreatest {n | HydB (Ps : Multiset Pat) k n} (chainV hydA l k) := by
  have rel : Multiset.Rel Cn (Ps : Multiset Pat) (l : Multiset CNam) := by
    clear h
    induction r with
    | nil => exact .zero
    | cons a _ ih => exact .cons a ih
  refine ⟨⟨?_,fun n p => copy_le (p.names rel) h rfl⟩,⟨?_,fun n p => all_le (p.names rel) h rfl⟩⟩
  · clear rel h
    induction r generalizing k with
    | nil => exact .done k
    | cons a _ ih => exact (hydT_play a k).comp (ih _)
  · clear rel h
    induction r generalizing k with
    | nil => exact .done k
    | cons a _ ih => exact (hydB_play a k).comp (ih _)
/-- **One tape of a chain cone with rank `u`, any**: the greatest final counters are `hyd u k` and `hydA u k`, both at least `F_u(k)` and below `F_u(k+1)`. -/
theorem tape_greatest (h : Cn P u) (k : ℕ) :
    (IsGreatest {n | HydT {P} k n} (hyd u k) ∧ IsGreatest {n | HydB {P} k n} (hydA u k)) ∧
    fast u k ≤ hyd u k ∧ hyd u k ≤ hydA u k ∧ hydA u k < fast u (k+1) :=
  ⟨tapes_greatest (Ps:=[P]) (l:=[u]) (.cons h .nil) (List.pairwise_singleton _ _) k,(hyd_between u k).1,hyd_le_hydA u k,(hydA_between u k).2⟩

/-! ## Examples -/

theorem hydA_nat : ∀ i, hydA (i • 1) = hydN i
  | 0 => funext fun n => by rw [zero_nsmul,hydA_zero]; rfl
  | i+1 => funext fun n => by rw [succ_nsmul,hydA_succ,hydA_nat i]; rfl
theorem omega_limit : (1:CNam).mulW.kindC = .limit := kind_mulW (ord_ne.mpr (by rw [ord_one]; exact one_ne_zero))
/-- **Rank `ω`**: convention A gives `hydN` at the rank `2^(n+1)`, convention B at the rank `2^(n+1)+1`. -/
theorem copies_omega (n : ℕ) : hyd (1:CNam).mulW n = hydN (2^(n+1)) n ∧ hydA (1:CNam).mulW n = hydN (2^(n+1)+1) n := by
  constructor
  · rw [hyd_limit omega_limit,fs_omega,hyd_nat]
  · rw [(hydA_limit omega_limit n).1,fs_omega,← succ_nsmul,hydA_nat]
/-- **At `ω` and `k = 0`**: 4 under convention A, 14 under convention B, and `H` at `ω^ω` is 10. So under convention B the bound by `H` needs the next counter. -/
theorem omega_zero : hyd (1:CNam).mulW 0 = 4 ∧ hydA (1:CNam).mulW 0 = 14 ∧ hardy omW 0 = 10 := by
  rw [(copies_omega 0).1,(copies_omega 0).2,hardy_omW]; decide
/-- **The order counts**: the ranks 1 and `ω` from the counter 0. Rank `ω` first ends at 10, rank 1 first at `hydN 8 2`, which is more. -/
theorem order_ex : chainV hyd [(1:CNam).mulW,1] 0 = 10 ∧ chainV hyd [1,(1:CNam).mulW] 0 = hydN 8 2 ∧ 10 < hydN 8 2 := by
  have one : hyd (1:CNam) = hydN 1 := by have := hyd_nat 1; rwa [one_nsmul] at this
  refine ⟨?_,?_,?_⟩
  · change hyd 1 (hyd _ 0) = 10; rw [omega_zero.1,one,hydN_one]
  · change hyd _ (hyd 1 0) = _; rw [one,hydN_one,(copies_omega _).1,show 2*0+2 = 2 from rfl,show 2^(2+1) = 8 from rfl]
  · have := hydN_mono (show 2 ≤ 8 by omega) 2
    have := hydN_two 2
    omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

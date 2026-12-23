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

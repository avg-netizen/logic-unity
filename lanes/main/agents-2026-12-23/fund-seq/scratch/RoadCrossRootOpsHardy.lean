import LogicUnity.CrossRepo.RoadCrossRootOpsFundSum

/-!
# CROSS-ROOT: Hardy and fast-growing functions on names

* `fs_omega`, `fs_powW`: `ω[n] = 2^(n+1)`, `ω^(k+1)[n] = ω^k·2^(n+1)`. **`fs_add_fails`**, **`fs_mulW_fails`**: `(x+y)[n] = x+y[n]` is false for `1+ω` and `(x·ω)[n] = x·2^(n+1)` is false for `x = ω+1`, at every `n`.
* `Down k u v`: from `u` to `v` by steps `x → x[k]`. **`down_fs`**: from every name in `[u[n], u)` such steps pass through `u[n]`. `Down.mono`: larger `k` pass through more. **`down_all`**: every `v ≤ u` is reached for all large `k`.
* **`hardy`**, **`fast`**: total programs, by well-founded recursion on names: `hardy_zero`, `hardy_succ`, `hardy_limit`, `fast_zero`, `fast_succ`, `fast_limit`.
* **`hardy_strict`**, **`fast_strict`**: strictly increasing in the argument. **`hardy_lt`**, **`fast_lt`**: a larger name gives a function that is larger from some argument on. `hardy_inj`.
* **`hardy_add`**: `H_(u+v) = H_u ∘ H_v` under the condition of `fs_add`; `hardy_add_all` for all sums. `hardy_nsmul`: `H_(p·k)` is the `k`-th iterate of `H_p`; **`hardy_mulW`**: `H_(p·ω) n` is the `2^(n+1)`-th iterate at `n`, both for powers `p` of ω.
* `hardy_omega`: `H_ω n = n + 2^(n+1)`. `hardy_powW`: `H_(ω^k)` by a recursion on numbers. `fast_le_hardy`: `F_k ≤ H_(ω^k)` for finite `k`.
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
open Function (iterate_succ_apply iterate_succ_apply')
namespace CNam
variable {u v w p : CNam} {i j k m n : ℕ}

/-! ## Values of the sequence -/

theorem mulW_one_ne : (1:CNam).mulW ≠ 0 := fun h => by
  have := (kind_mulW (a:=1) (ord_ne.mpr (by rw [ord_one]; exact one_ne_zero)))
  rw [h,zero_iff.mpr rfl] at this; cases this
theorem indec_one : Indec (1:CNam) := indec_pow.mpr ⟨0,by rw [ord_one,opow_zero]⟩
theorem indec_powW : ∀ k, Indec (powW k)
  | 0 => indec_one
  | k+1 => (indec_powW k).mulW

/-- `ω[n] = 2^(n+1)` and `ω^(k+1)[n] = ω^k·2^(n+1)`. -/
theorem fs_omega (n : ℕ) : fs (1:CNam).mulW n = 2^(n+1) • 1 := fs_mulW_indec indec_one n
theorem fs_powW (k n : ℕ) : fs (powW (k+1)) n = 2^(n+1) • powW k := fs_mulW_indec (indec_powW k) n

/-- **`(x+y)[n] = x + y[n]` is false in general**: for `1+ω` it fails at every `n`. -/
theorem fs_add_fails (n : ℕ) : fs (1+(1:CNam).mulW) n ≠ 1 + fs (1:CNam).mulW n := by
  rw [add_mulW,fs_omega,← succ_nsmul',ne_eq,ord_iff,ord_nsmul,ord_nsmul,ord_one,one_mul,one_mul,Nat.cast_inj]
  omega
/-- `(x·ω)[n] = x·2^(n+1)` fails at every `n` for `x = ω+1`. -/
theorem fs_mulW_fails (n : ℕ) : fs ((1:CNam).mulW+1).mulW n ≠ 2^(n+1) • ((1:CNam).mulW+1) := by
  rw [ne_eq,fs_mulW_iff]
  rintro (h|h)
  · exact absurd h (fun e => by have := kind_add_one (1:CNam).mulW; rw [e,zero_iff.mpr rfl] at this; cases this)
  · have a := indec_one.mulW.lt_mulW
    have l : (1:CNam) < (1:CNam).mulW := indec_one.lt_mulW
    have := h.add_lt (lt_succ.mpr le_rfl) (l.trans (lt_succ.mpr le_rfl))
    exact this.false

/-! ## Descent with a fixed index -/

/-- One step `u → u[k]` from a name other than zero. -/
def DStep (k : ℕ) (u v : CNam) : Prop := u ≠ 0 ∧ v = fs u k
/-- Finitely many steps with index `k`. -/
def Down (k : ℕ) : CNam → CNam → Prop := Relation.ReflTransGen (DStep k)

theorem Down.le (h : Down k u v) : v ≤ u := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨z,rfl⟩ := s; exact (fs_lt z k).le.trans ih

theorem down_of (h : ∀ y, v < y → y ≤ u → v ≤ fs y k) (l : v ≤ u) : Down k u v := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    rcases l.eq_or_lt with rfl|l
    · exact .refl
    have z : u ≠ 0 := fun e => absurd (e ▸ l) (not_lt.mpr (zero_le' _))
    have s := fs_lt z k
    exact .head ⟨z,rfl⟩ (ih _ s (fun y a b => h y a (b.trans s.le)) (h u l le_rfl))

/-- **From every name in `[x[n], x)` the descent with any index passes through `x[n]`.** -/
theorem down_fs (lo : fs u n ≤ v) (hi : v < u) (k : ℕ) : Down k v (fs u n) :=
  down_of (fun _ a b => bachmann a (b.trans_lt hi) k) lo

theorem step_up (z : u ≠ 0) (h : j ≤ k) : Down k u (fs u j) :=
  .head ⟨z,rfl⟩ (down_fs (fs_mono u h) (fs_lt z k) k)

/-- A larger index passes through all points of a smaller one. -/
theorem Down.mono (h : j ≤ k) (d : Down j u v) : Down k u v := by
  induction d with
  | refl => exact .refl
  | tail _ s ih => obtain ⟨z,rfl⟩ := s; exact ih.trans (step_up z h)

/-- **Every smaller name is reached, for all large indices.** -/
theorem down_all (h : v ≤ u) : ∃ N, ∀ k, N ≤ k → Down k u v := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    rcases h.eq_or_lt with rfl|l
    · exact ⟨0,fun _ _ => .refl⟩
    have z : u ≠ 0 := fun e => absurd (e ▸ l) (not_lt.mpr (zero_le' _))
    obtain ⟨n,q⟩ : ∃ n, v ≤ fs u n := by
      cases k : u.kindC with
      | zero => exact absurd (zero_iff.mp k) z
      | succ => obtain ⟨w,rfl⟩ := succ_iff.mp k; exact ⟨0,by rw [fs_succ]; exact lt_succ.mp l⟩
      | limit => exact (fs_cofinal k l).imp fun _ h => h.le
    obtain ⟨N,H⟩ := ih _ (fs_lt z n) q
    exact ⟨max n N,fun k g => (step_up z ((le_max_left _ _).trans g)).trans (H k ((le_max_right _ _).trans g))⟩

/-! ## Hardy functions -/

/-- **The Hardy function**: `H_0 n = n`, `H_(x+1) n = H_x (n+1)`, `H_x n = H_(x[n]) n` for limits. -/
def hardy (u : CNam) (n : ℕ) : ℕ :=
  if h : u = 0 then n else if u.kindC = .limit then hardy (fs u n) n else hardy (fs u n) (n+1)
termination_by u
decreasing_by all_goals exact fs_lt h n

theorem hardy_zero (n : ℕ) : hardy 0 n = n := by rw [hardy,dif_pos rfl]
theorem succ_ne (u : CNam) : u+1 ≠ 0 := fun e => by have := kind_add_one u; rw [e,zero_iff.mpr rfl] at this; cases this
theorem hardy_succ (u : CNam) (n : ℕ) : hardy (u+1) n = hardy u (n+1) := by
  rw [hardy,dif_neg (succ_ne u),if_neg (by rw [kind_add_one]; decide),fs_succ]
theorem hardy_limit (h : u.kindC = .limit) (n : ℕ) : hardy u n = hardy (fs u n) n := by
  rw [hardy,dif_neg (limit_iff.mp h).1,if_pos h]

theorem hardy_both (u : CNam) : StrictMono (hardy u) ∧ ∀ v n, Down n u v → hardy v n ≤ hardy u n := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    cases k : u.kindC with
    | zero =>
      obtain rfl := zero_iff.mp k
      refine ⟨fun a b l => by rwa [hardy_zero,hardy_zero],fun v n d => ?_⟩
      rw [le_antisymm d.le (zero_le' v)]
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp k
      have hw := ih w (lt_succ.mpr le_rfl)
      refine ⟨fun a b l => by rw [hardy_succ,hardy_succ]; exact hw.1 (Nat.succ_lt_succ l),fun v n d => ?_⟩
      rcases d.cases_head with rfl|⟨c,⟨_,rfl⟩,d⟩
      · exact le_rfl
      · rw [fs_succ] at d
        rw [hardy_succ]; exact (hw.2 v n d).trans (hw.1.monotone (Nat.le_succ n))
    | limit =>
      have z := (limit_iff.mp k).1
      refine ⟨strictMono_nat_of_lt_succ fun n => ?_,fun v n d => ?_⟩
      · rw [hardy_limit k,hardy_limit k]
        exact ((ih _ (fs_lt z n)).1 (Nat.lt_succ_self n)).trans_le
          ((ih _ (fs_lt z (n+1))).2 _ _ (down_fs (fs_mono u (Nat.le_succ n)) (fs_lt z _) _))
      · rcases d.cases_head with rfl|⟨c,⟨_,rfl⟩,d⟩
        · exact le_rfl
        · rw [hardy_limit k]; exact (ih _ (fs_lt z n)).2 v n d

/-- **Strictly increasing in the argument.** -/
theorem hardy_strict (u : CNam) : StrictMono (hardy u) := (hardy_both u).1
theorem hardy_down (d : Down n u v) : hardy v n ≤ hardy u n := (hardy_both u).2 v n d
theorem le_hardy (u : CNam) (n : ℕ) : n ≤ hardy u n := (hardy_strict u).le_apply

/-- **A larger name gives a function that is larger from some point on.** -/
theorem hardy_lt (h : v < u) : ∃ N, ∀ n, N ≤ n → hardy v n < hardy u n := by
  have h' : v+1 ≤ u := le_of_not_gt fun l => absurd (lt_succ.mp l) (not_le.mpr h)
  obtain ⟨N,H⟩ := down_all h'
  refine ⟨N,fun n l => lt_of_lt_of_le ?_ (hardy_down (H n l))⟩
  rw [hardy_succ]; exact hardy_strict v (Nat.lt_succ_self n)

/-- Different names have different functions. -/
theorem hardy_inj : hardy u = hardy v ↔ u = v := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  rcases lt_trichotomy u v with l|l|l
  · obtain ⟨N,H⟩ := hardy_lt l; exact absurd (H N le_rfl) (by rw [h]; exact lt_irrefl _)
  · exact l
  · obtain ⟨N,H⟩ := hardy_lt l; exact absurd (H N le_rfl) (by rw [h]; exact lt_irrefl _)

theorem hardy_add_mulW (h : ∀ p ∈ u.parts, v < p.mulW) (n : ℕ) : hardy (u+v) n = hardy u (hardy v n) := by
  induction v using WellFoundedLT.induction generalizing n with
  | ind v ih =>
    cases k : v.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [add_zero,hardy_zero]
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp k
      have l : w < w+1 := lt_succ.mpr le_rfl
      rw [← add_assoc,hardy_succ,hardy_succ,ih w l fun p m => l.trans (h p m)]
    | limit =>
      have z := (limit_iff.mp k).1
      rw [hardy_limit ((kind_add u z).trans k),hardy_limit k,fs_add_mulW k h,ih _ (fs_lt z n) fun p m => (fs_lt z n).trans (h p m)]

/-- **`H_(u+v) = H_u ∘ H_v`**, if no part of `u` is smaller than the first part of `v`. -/
theorem hardy_add (h : ∀ p ∈ u.parts, v.leadP ≤ p) (n : ℕ) : hardy (u+v) n = hardy u (hardy v n) :=
  hardy_add_mulW (fun p m => lead_mulW_mono ((parts_is u).2 p m) (h p m)) n

/-- All sums. -/
theorem hardy_add_all (u v : CNam) (n : ℕ) : hardy (u+v) n = hardy (keepC u v) (hardy v n) := by
  rw [← keepC_add]
  refine hardy_add (fun p m => ?_) n
  rw [keepC,parts_of_sum ((parts_is u).filter' _)] at m
  simpa using (List.mem_filter.mp m).2

/-- **Multiples are iterates.** -/
theorem hardy_nsmul (h : Indec p) (k n : ℕ) : hardy (k • p) n = (hardy p)^[k] n := by
  induction k generalizing n with
  | zero => rw [zero_nsmul,hardy_zero]; rfl
  | succ k ih =>
    rw [succ_nsmul',hardy_add_mulW,ih,iterate_succ_apply']
    intro q m
    rw [parts_indec h,List.mem_singleton] at m
    subst m
    exact CNam.lt_mulW.mpr ⟨k+1,(nsmul_lt h.pos).mpr (Nat.lt_succ_self k)⟩

/-- **`H_(p·ω) n` is the `2^(n+1)`-th iterate of `H_p` at `n`.** -/
theorem hardy_mulW (h : Indec p) (n : ℕ) : hardy p.mulW n = (hardy p)^[2^(n+1)] n := by
  rw [hardy_limit (kind_mulW h.1),fs_mulW_indec h,hardy_nsmul h]

theorem hardy_one (n : ℕ) : hardy 1 n = n+1 := by rw [← zero_add (1:CNam),hardy_succ,hardy_zero]
theorem hardy_nat (k n : ℕ) : hardy (k • 1) n = n+k := by
  rw [hardy_nsmul indec_one]
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply,hardy_one,ih]; omega
/-- `H_ω n = n + 2^(n+1)`. -/
theorem hardy_omega (n : ℕ) : hardy (1:CNam).mulW n = n+2^(n+1) := by
  rw [hardy_limit (kind_mulW indec_one.1),fs_omega,hardy_nat]

/-- `H_(ω^k)` by a recursion on numbers. -/
def hPow : ℕ → ℕ → ℕ
  | 0, n => n+1
  | k+1, n => (hPow k)^[2^(n+1)] n
theorem hardy_powW : ∀ k, hardy (powW k) = hPow k
  | 0 => funext hardy_one
  | k+1 => funext fun n => by rw [powW,hardy_mulW (indec_powW k),hardy_powW k]; rfl

/-! ## The fast-growing functions -/

/-- **The fast-growing function**: `F_0 n = n+1`, `F_(x+1) n = F_x^(n+1) n`, `F_x n = F_(x[n]) n` for limits. -/
def fast (u : CNam) (n : ℕ) : ℕ :=
  if h : u = 0 then n+1 else if u.kindC = .limit then fast (fs u n) n else (fun m => fast (fs u n) m)^[n+1] n
termination_by u
decreasing_by all_goals exact fs_lt h n

theorem fast_zero (n : ℕ) : fast 0 n = n+1 := by rw [fast,dif_pos rfl]
theorem fast_succ (u : CNam) (n : ℕ) : fast (u+1) n = (fast u)^[n+1] n := by
  rw [fast,dif_neg (succ_ne u),if_neg (by rw [kind_add_one]; decide),fs_succ]
theorem fast_limit (h : u.kindC = .limit) (n : ℕ) : fast u n = fast (fs u n) n := by
  rw [fast,dif_neg (limit_iff.mp h).1,if_pos h]

theorem iter_ge {f : ℕ → ℕ} (h : ∀ n, n < f n) (k n : ℕ) : n+k ≤ f^[k] n := by
  induction k generalizing n with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply]; have := ih (f n); have := h n; omega

theorem fast_both (u : CNam) : (∀ n, n < fast u n) ∧ StrictMono (fast u) ∧ ∀ v n, Down n u v → fast v n ≤ fast u n := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    cases k : u.kindC with
    | zero =>
      obtain rfl := zero_iff.mp k
      refine ⟨fun n => by rw [fast_zero]; omega,fun a b l => by rw [fast_zero,fast_zero]; omega,fun v n d => ?_⟩
      rw [le_antisymm d.le (zero_le' v)]
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp k
      obtain ⟨g,s,t⟩ := ih w (lt_succ.mpr le_rfl)
      refine ⟨fun n => by rw [fast_succ]; have := iter_ge g (n+1) n; omega,strictMono_nat_of_lt_succ fun n => ?_,fun v n d => ?_⟩
      · rw [fast_succ,fast_succ,iterate_succ_apply' (fast w) (n+1)]
        exact ((s.iterate (n+1)) (Nat.lt_succ_self n)).trans (g _)
      · rcases d.cases_head with rfl|⟨c,⟨_,rfl⟩,d⟩
        · exact le_rfl
        · rw [fs_succ] at d
          rw [fast_succ,iterate_succ_apply]
          exact (t v n d).trans ((Nat.le_add_right _ _).trans (iter_ge g n _))
    | limit =>
      have z := (limit_iff.mp k).1
      refine ⟨fun n => by rw [fast_limit k]; exact (ih _ (fs_lt z n)).1 n,strictMono_nat_of_lt_succ fun n => ?_,fun v n d => ?_⟩
      · rw [fast_limit k,fast_limit k]
        exact ((ih _ (fs_lt z n)).2.1 (Nat.lt_succ_self n)).trans_le
          ((ih _ (fs_lt z (n+1))).2.2 _ _ (down_fs (fs_mono u (Nat.le_succ n)) (fs_lt z _) _))
      · rcases d.cases_head with rfl|⟨c,⟨_,rfl⟩,d⟩
        · exact le_rfl
        · rw [fast_limit k]; exact (ih _ (fs_lt z n)).2.2 v n d

theorem lt_fast (u : CNam) (n : ℕ) : n < fast u n := (fast_both u).1 n
/-- **Strictly increasing in the argument.** -/
theorem fast_strict (u : CNam) : StrictMono (fast u) := (fast_both u).2.1
theorem fast_down (d : Down n u v) : fast v n ≤ fast u n := (fast_both u).2.2 v n d

/-- **A larger name gives a function that is larger from some point on.** -/
theorem fast_lt (h : v < u) : ∃ N, ∀ n, N ≤ n → fast v n < fast u n := by
  have h' : v+1 ≤ u := le_of_not_gt fun l => absurd (lt_succ.mp l) (not_le.mpr h)
  obtain ⟨N,H⟩ := down_all h'
  refine ⟨max N 1,fun n l => lt_of_lt_of_le ?_ (fast_down (H n ((le_max_left _ _).trans l)))⟩
  have one : 1 ≤ n := (le_max_right _ _).trans l
  rw [fast_succ,iterate_succ_apply]
  have := iter_ge (lt_fast v) n (fast v n)
  omega

theorem lt_hPow : ∀ k n, n < hPow k n
  | 0, n => Nat.lt_succ_self n
  | k+1, n => by
    have := iter_ge (lt_hPow k) (2^(n+1)) n
    have := Nat.two_pow_pos (n+1)
    rw [hPow]; omega

/-- For finite `k`: `F_k ≤ H_(ω^k)`. -/
theorem fast_le_hardy : ∀ k n, fast (k • 1) n ≤ hardy (powW k) n
  | 0, n => by rw [zero_nsmul,fast_zero,powW,hardy_one]
  | k+1, n => by
    rw [succ_nsmul,fast_succ,hardy_powW,hPow]
    have a : (fast (k • 1))^[n+1] n ≤ (hPow k)^[n+1] n := by
      rw [← hardy_powW]; exact (fast_strict _).monotone.iterate_le_of_le (fast_le_hardy k) (n+1) n
    refine a.trans ?_
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n:=n+1)).le
    rw [e,Nat.add_comm (n+1) d,Function.iterate_add_apply _ d (n+1)]
    exact (Nat.le_add_right _ d).trans (iter_ge (lt_hPow k) d _)
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.hardy_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fast_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.hardy_mulW

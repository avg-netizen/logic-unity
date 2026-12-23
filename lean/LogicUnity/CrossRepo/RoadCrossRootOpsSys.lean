import LogicUnity.CrossRepo.RoadCrossRootOpsFundEx

/-!
# CROSS-ROOT: Hardy and fast-growing functions along a system of sequences

Ordinals only, no tapes. `FSys D s`: for every limit `x` of the initial segment `D` the sequence `s x` is below `x`, strictly increasing, cofinal, and has Bachmann's property.

* `ODown s k x v`: from `x` to `v` by predecessors and entries `s y k`. **`odown_seq`**: from every ordinal in `[s x n + j, x)` the descent with index `k ≥ j` passes through `s x n + j`. **`odown_all`**: every `v ≤ x` is reached for all large `k`.
* `hO d s x`: the Hardy function in which a limit step raises the argument by `d`; `d = 0` is the usual one. `fO s x`: the fast-growing function.
* **`hO_strict`**, **`fO_strict`**: strictly increasing in the argument. **`hO_lt`**, **`fO_lt`**: a larger ordinal gives a function that is larger from some argument on.
* **`hO_bounds`**: `H n ≤ H^d n` and `H^d n + d ≤ H (n+d)`.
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
variable {D : Set O} {s : O → ℕ → O} {v x y z : O} {d i j k m n : ℕ}

/-! ## Systems of sequences -/

/-- `s x` is a sequence for each limit `x` of the initial segment `D`: below `x`, strictly increasing, with supremum `x`, and with Bachmann's property. -/
structure FSys (D : Set O) (s : O → ℕ → O) : Prop where
  down : ∀ {x y : O}, x ∈ D → y ≤ x → y ∈ D
  lt : ∀ {x : O}, x ∈ D → IsSuccLimit x → ∀ n, s x n < x
  mono : ∀ {x : O}, x ∈ D → IsSuccLimit x → StrictMono (s x)
  sup : ∀ {x y : O}, x ∈ D → IsSuccLimit x → y < x → ∃ n, y < s x n
  bach : ∀ {x y : O} {n : ℕ}, x ∈ D → IsSuccLimit x → IsSuccLimit y → s x n < y → y < x → s x n ≤ s y 0

theorem ord_kinds (x : O) : x = 0 ∨ (∃ y, x = y+1) ∨ IsSuccLimit x := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit x with h|⟨y,h⟩|h
  · exact .inl h
  · exact .inr (.inl ⟨y,by rw [← h,Order.succ_eq_add_one]⟩)
  · exact .inr (.inr h)
theorem one_inj (h : x+1 = y+1) : x = y := Order.succ_injective (by rwa [Order.succ_eq_add_one,Order.succ_eq_add_one])
theorem lim_ne (h : IsSuccLimit x) : x ≠ 0 := h.ne_bot
theorem lim_nsucc (h : IsSuccLimit x) : ¬ ∃ y, x = y+1 := fun ⟨y,e⟩ => h.isSuccPrelimit.succ_ne y (by rw [Order.succ_eq_add_one,e])

/-! ## Descent -/

/-- One step with index `k`: the predecessor, or entry `k` of the sequence. -/
def OStep (s : O → ℕ → O) (k : ℕ) (x v : O) : Prop := x = v+1 ∨ (IsSuccLimit x ∧ v = s x k)
def ODown (s : O → ℕ → O) (k : ℕ) : O → O → Prop := Relation.ReflTransGen (OStep s k)

theorem ODown.le (h : FSys D s) (hx : x ∈ D) (w : ODown s k x v) : v ≤ x := by
  induction w with
  | refl => exact le_rfl
  | tail _ t ih =>
    rcases t with rfl|⟨l,rfl⟩
    · exact (lt_add_one _).le.trans ih
    · exact ((h.lt (h.down hx ih) l k).le).trans ih

theorem odown_of (h : FSys D s) (hx : x ∈ D) (g : ∀ y, IsSuccLimit y → v < y → y ≤ x → v ≤ s y k) (l : v ≤ x) : ODown s k x v := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases l.eq_or_lt with rfl|l
    · exact .refl
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · exact absurd l (not_lt.mpr zero_le)
    · have a := lt_add_one y
      exact .head (.inl rfl) (ih y a (h.down hx a.le) (fun z lz p q => g z lz p (q.trans a.le)) (Order.lt_add_one_iff.mp l))
    · have a := h.lt hx lx k
      exact .head (.inr ⟨lx,rfl⟩) (ih _ a (h.down hx a.le) (fun z lz p q => g z lz p (q.trans a.le)) (g x lx l le_rfl))

theorem seq_gap (h : FSys D s) (hx : x ∈ D) (l : IsSuccLimit x) (n j : ℕ) : s x n + j ≤ s x (n+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact Order.add_one_le_of_lt (ih.trans_lt (h.mono hx l (Nat.lt_succ_self (n+j))))

/-- **From every ordinal in `[s x n + j, x)` the descent with index `k ≥ j` passes through `s x n + j`.** -/
theorem odown_seq (h : FSys D s) (hx : x ∈ D) (l : IsSuccLimit x) (lo : s x n + j ≤ y) (hi : y < x) (jk : j ≤ k) : ODown s k y (s x n + j) := by
  refine odown_of h (h.down hx hi.le) (fun z lz p q => ?_) lo
  have a : s x n < z := (le_self_add : s x n ≤ s x n + j).trans_lt p
  have b := h.bach hx l lz a (q.trans_lt hi)
  have hz := h.down hx (q.trans hi.le)
  calc s x n + j ≤ s z 0 + k := add_le_add b (by exact_mod_cast jk)
    _ ≤ s z (0+k) := seq_gap h hz lz 0 k
    _ = s z k := by rw [Nat.zero_add]

theorem odown_step (h : FSys D s) (hx : x ∈ D) (l : IsSuccLimit x) (jk : j ≤ k) : ODown s k x (s x j) := by
  have a : ODown s k (s x k) (s x j) := by
    simpa using odown_seq (j:=0) (k:=k) h hx l (n:=j) (y:=s x k) (by simpa using (h.mono hx l).monotone jk) (h.lt hx l k) (Nat.zero_le _)
  exact .head (.inr ⟨l,rfl⟩) a

/-- **Every smaller ordinal is reached, for all large indices.** -/
theorem odown_all (h : FSys D s) (hx : x ∈ D) (l : v ≤ x) : ∃ N, ∀ k, N ≤ k → ODown s k x v := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases l.eq_or_lt with rfl|l
    · exact ⟨0,fun _ _ => .refl⟩
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · exact absurd l (not_lt.mpr zero_le)
    · have a := lt_add_one y
      obtain ⟨N,H⟩ := ih y a (h.down hx a.le) (Order.lt_add_one_iff.mp l)
      exact ⟨N,fun k g => .head (.inl rfl) (H k g)⟩
    · obtain ⟨n,q⟩ := h.sup hx lx l
      have a := h.lt hx lx n
      obtain ⟨N,H⟩ := ih _ a (h.down hx a.le) q.le
      exact ⟨max n N,fun k g => (odown_step h hx lx ((le_max_left _ _).trans g)).trans (H k ((le_max_right _ _).trans g))⟩

/-! ## Hardy functions along a system -/

open Classical in
/-- **Hardy function along `s`, with the argument raised by `d` at limits**: `n` at 0, `H_x (n+1)` at `x+1`, `H_(s x n) (n+d)` at limits. -/
noncomputable def hO (d : ℕ) (s : O → ℕ → O) (x : O) (n : ℕ) : ℕ :=
  if x = 0 then n else if h : ∃ y, x = y+1 then hO d s h.choose (n+1) else if _h : s x n < x then hO d s (s x n) (n+d) else n
termination_by x
decreasing_by
  · exact lt_of_lt_of_eq (lt_add_one _) h.choose_spec.symm
  · assumption

theorem hO_zero : hO d s 0 n = n := by rw [hO,if_pos rfl]
theorem hO_succ (x : O) : hO d s (x+1) n = hO d s x (n+1) := by
  have h : ∃ y, x+1 = y+1 := ⟨x,rfl⟩
  rw [hO,if_neg (lt_of_le_of_lt zero_le (lt_add_one x)).ne',dif_pos h]
  congr 1
  exact (one_inj h.choose_spec).symm
theorem hO_limit (l : IsSuccLimit x) (h : s x n < x) : hO d s x n = hO d s (s x n) (n+d) := by
  rw [hO,if_neg (lim_ne l),dif_neg (lim_nsucc l),dif_pos h]

theorem hO_both (h : FSys D s) (d : ℕ) (hx : x ∈ D) : StrictMono (hO d s x) ∧ ∀ v k, ODown s k x v → hO d s v k ≤ hO d s x k := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · refine ⟨fun a b l => by rwa [hO_zero,hO_zero],fun v n w => ?_⟩
      rw [le_antisymm (w.le h hx) zero_le]
    · have a := lt_add_one y
      have hy := ih y a (h.down hx a.le)
      refine ⟨fun a b l => by rw [hO_succ,hO_succ]; exact hy.1 (Nat.succ_lt_succ l),fun v n w => ?_⟩
      rcases w.cases_head with rfl|⟨c,e|⟨l,_⟩,w⟩
      · exact le_rfl
      · obtain rfl := one_inj e
        rw [hO_succ]; exact (hy.2 v n w).trans (hy.1.monotone (Nat.le_succ n))
      · exact absurd ⟨y,rfl⟩ (lim_nsucc l)
    · have a := h.lt hx lx
      have i := fun n => ih _ (a n) (h.down hx (a n).le)
      refine ⟨strictMono_nat_of_lt_succ fun n => ?_,fun v n w => ?_⟩
      · rw [hO_limit lx (a n),hO_limit lx (a (n+1))]
        refine ((i n).1 (show n+d < n+1+d by omega)).trans_le ((i (n+1)).2 _ _ ?_)
        have := odown_seq (j:=0) (k:=n+1+d) h hx lx (n:=n) (by simpa using (h.mono hx lx).monotone (Nat.le_succ n)) (a (n+1)) (Nat.zero_le _)
        simpa using this
      · rcases w.cases_head with rfl|⟨c,e|⟨_,rfl⟩,w⟩
        · exact le_rfl
        · exact absurd ⟨c,e⟩ (lim_nsucc lx)
        · rw [hO_limit lx (a n)]; exact ((i n).2 v n w).trans ((i n).1.monotone (Nat.le_add_right n d))

/-- **Strictly increasing in the argument.** -/
theorem hO_strict (h : FSys D s) (d : ℕ) (hx : x ∈ D) : StrictMono (hO d s x) := (hO_both h d hx).1

/-- **A larger ordinal gives a function that is larger from some argument on.** -/
theorem hO_lt (h : FSys D s) (d : ℕ) (hx : x ∈ D) (l : v < x) : ∃ N, ∀ n, N ≤ n → hO d s v n < hO d s x n := by
  have l' : v+1 ≤ x := Order.add_one_le_of_lt l
  obtain ⟨N,H⟩ := odown_all h hx l'
  refine ⟨N,fun n g => lt_of_lt_of_le ?_ ((hO_both h d hx).2 _ _ (H n g))⟩
  rw [hO_succ]; exact hO_strict h d (h.down hx l.le) (Nat.lt_succ_self n)

/-- **Raising the argument also at limits changes little**: `H_x n ≤ H^d_x n` and `H^d_x n + d ≤ H_x (n+d)`. -/
theorem hO_bounds (h : FSys D s) (d : ℕ) (hx : x ∈ D) : ∀ n, hO 0 s x n ≤ hO d s x n ∧ hO d s x n + d ≤ hO 0 s x (n+d) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro n
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · rw [hO_zero,hO_zero,hO_zero]; omega
    · have a := lt_add_one y
      have := ih y a (h.down hx a.le) (n+1)
      rw [hO_succ,hO_succ,hO_succ,show n+d+1 = n+1+d by omega]; exact this
    · have a := h.lt hx lx
      have hn := h.down hx (a n).le
      have i := ih _ (a n) hn (n+d)
      rw [hO_limit lx (a n),hO_limit lx (a n),hO_limit lx (a (n+d))]
      refine ⟨((hO_strict h 0 hn).monotone (Nat.le_add_right n d)).trans i.1,i.2.trans ?_⟩
      have e : ∀ (j m : ℕ) (z : O), hO 0 s (z+j) m = hO 0 s z (m+j) := by
        intro j
        induction j with
        | zero => intro m z; simp
        | succ j ih => intro m z; rw [Nat.cast_succ,← add_assoc,hO_succ,ih]; congr 1; omega
      rw [← e d]
      exact (hO_both h 0 (h.down hx (a (n+d)).le)).2 _ _ (odown_seq h hx lx (seq_gap h hx lx n d) (a (n+d)) (Nat.le_add_left d n))

/-! ## Fast-growing functions along a system -/

open Classical in
/-- `n+1` at 0, the `(n+1)`-th iterate at `x+1`, `F_(s x n) n` at limits. -/
noncomputable def fO (s : O → ℕ → O) (x : O) (n : ℕ) : ℕ :=
  if x = 0 then n+1 else if h : ∃ y, x = y+1 then (fun m => fO s h.choose m)^[n+1] n else if _h : s x n < x then fO s (s x n) n else n
termination_by x
decreasing_by
  · exact lt_of_lt_of_eq (lt_add_one _) h.choose_spec.symm
  · assumption

theorem fO_zero : fO s 0 n = n+1 := by rw [fO,if_pos rfl]
theorem fO_succ (x : O) : fO s (x+1) n = (fO s x)^[n+1] n := by
  have h : ∃ y, x+1 = y+1 := ⟨x,rfl⟩
  rw [fO,if_neg (lt_of_le_of_lt zero_le (lt_add_one x)).ne',dif_pos h]
  rw [← one_inj h.choose_spec]
theorem fO_limit (l : IsSuccLimit x) (h : s x n < x) : fO s x n = fO s (s x n) n := by
  rw [fO,if_neg (lim_ne l),dif_neg (lim_nsucc l),dif_pos h]

theorem fO_both (h : FSys D s) (hx : x ∈ D) : (∀ n, n < fO s x n) ∧ StrictMono (fO s x) ∧ ∀ v k, ODown s k x v → fO s v k ≤ fO s x k := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · refine ⟨fun n => by rw [fO_zero]; omega,fun a b l => by rw [fO_zero,fO_zero]; omega,fun v n w => ?_⟩
      rw [le_antisymm (w.le h hx) zero_le]
    · have a := lt_add_one y
      obtain ⟨g,t,r⟩ := ih y a (h.down hx a.le)
      refine ⟨fun n => by rw [fO_succ]; have := CNam.iter_ge g (n+1) n; omega,strictMono_nat_of_lt_succ fun n => ?_,fun v n w => ?_⟩
      · rw [fO_succ,fO_succ,iterate_succ_apply' (fO s y) (n+1)]
        exact ((t.iterate (n+1)) (Nat.lt_succ_self n)).trans (g _)
      · rcases w.cases_head with rfl|⟨c,e|⟨l,_⟩,w⟩
        · exact le_rfl
        · obtain rfl := one_inj e
          rw [fO_succ,iterate_succ_apply]
          exact (r v n w).trans ((Nat.le_add_right _ _).trans (CNam.iter_ge g n _))
        · exact absurd ⟨y,rfl⟩ (lim_nsucc l)
    · have a := h.lt hx lx
      have i := fun n => ih _ (a n) (h.down hx (a n).le)
      refine ⟨fun n => by rw [fO_limit lx (a n)]; exact (i n).1 n,strictMono_nat_of_lt_succ fun n => ?_,fun v n w => ?_⟩
      · rw [fO_limit lx (a n),fO_limit lx (a (n+1))]
        refine ((i n).2.1 (Nat.lt_succ_self n)).trans_le ((i (n+1)).2.2 _ _ ?_)
        have := odown_seq (j:=0) (k:=n+1) h hx lx (n:=n) (by simpa using (h.mono hx lx).monotone (Nat.le_succ n)) (a (n+1)) (Nat.zero_le _)
        simpa using this
      · rcases w.cases_head with rfl|⟨c,e|⟨_,rfl⟩,w⟩
        · exact le_rfl
        · exact absurd ⟨c,e⟩ (lim_nsucc lx)
        · rw [fO_limit lx (a n)]; exact (i n).2.2 v n w

theorem fO_strict (h : FSys D s) (hx : x ∈ D) : StrictMono (fO s x) := (fO_both h hx).2.1
theorem fO_lt (h : FSys D s) (hx : x ∈ D) (l : v < x) : ∃ N, ∀ n, N ≤ n → fO s v n < fO s x n := by
  have l' : v+1 ≤ x := Order.add_one_le_of_lt l
  obtain ⟨N,H⟩ := odown_all h hx l'
  refine ⟨max N 1,fun n g => lt_of_lt_of_le ?_ ((fO_both h hx).2.2 _ _ (H n ((le_max_left _ _).trans g)))⟩
  have one : 1 ≤ n := (le_max_right _ _).trans g
  rw [fO_succ,iterate_succ_apply]
  have := CNam.iter_ge (fO_both h (h.down hx l.le)).1 n (fO s v n)
  omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hO_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hO_bounds
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fO_lt

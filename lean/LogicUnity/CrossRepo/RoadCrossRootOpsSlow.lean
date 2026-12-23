import LogicUnity.CrossRepo.RoadCrossRootOpsRunName

/-!
# CROSS-ROOT: slow-growing functions

`G_0 n = 0`, `G_(x+1) n = G_x n + 1`, `G_x n = G_(s x n) n` for limits. The argument `n` never changes.

* On ordinals, along any system `FSys D s`: `gO`. **`gO_mono`**: monotone in the argument; **`gO_strict`**: strictly for `x ≥ ω`; `gO_nat`: constant below ω. **`gO_lt`**: a larger ordinal gives a function that is larger from some argument on. `gO_hO`: `G_x n + n ≤ H_x n`.
* On tapes: the program `slowT`. **`slowT_eq`**: it is `gO` of the rank in every cone. **`slow_sum`**, **`slow_copies`**, **`slow_pointer`**: literal sums add, `n` copies multiply by `n`, an ω-pointer multiplies by `2^(n+1)`; no condition on absorption.
* **`slow_prefix`**: a proper prefix has a smaller value, for every argument. **`rows_le_slow`**: `|P| ≤ G_P n + 2`; **`rows_call`**: `|call n of P| ≤ G_P n + 2`.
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
open RawFrozenSuffixCopy RawIsolatedProduct
variable {A B D' N P Q R U : Pat} {D : Set O} {s : O → ℕ → O} {v x y z ρ a b : O} {d i j k m n : ℕ}

/-! ## Along a system of sequences -/

open Classical in
/-- **Slow-growing function along `s`.** -/
noncomputable def gO (s : O → ℕ → O) (x : O) (n : ℕ) : ℕ :=
  if x = 0 then 0 else if h : ∃ y, x = y+1 then gO s h.choose n + 1 else if _h : s x n < x then gO s (s x n) n else 0
termination_by x
decreasing_by
  · exact lt_of_lt_of_eq (lt_add_one _) h.choose_spec.symm
  · assumption

theorem gO_zero : gO s 0 n = 0 := by rw [gO,if_pos rfl]
theorem gO_succ (x : O) : gO s (x+1) n = gO s x n + 1 := by
  have h : ∃ y, x+1 = y+1 := ⟨x,rfl⟩
  rw [gO,if_neg (lt_of_le_of_lt zero_le (lt_add_one x)).ne',dif_pos h]
  congr 2
  exact (one_inj h.choose_spec).symm
theorem gO_limit (l : IsSuccLimit x) (h : s x n < x) : gO s x n = gO s (s x n) n := by
  rw [gO,if_neg (lim_ne l),dif_neg (lim_nsucc l),dif_pos h]

theorem gO_add_nat (x : O) (j : ℕ) : gO s (x+j) n = gO s x n + j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ,← add_assoc,gO_succ,ih,Nat.add_assoc]
/-- Constant at finite ordinals. -/
theorem gO_nat (j : ℕ) : gO s (j:O) n = j := by
  have := gO_add_nat (s:=s) (n:=n) 0 j
  rwa [zero_add,gO_zero,zero_add] at this

/-- A descent with index `k` does not raise the value at `k`. -/
theorem gO_down (h : FSys D s) (hx : x ∈ D) (w : ODown s k x v) : gO s v k ≤ gO s x k := by
  induction w with
  | refl => exact le_rfl
  | @tail y z w t ih =>
    refine le_trans ?_ ih
    rcases t with rfl|⟨l,rfl⟩
    · rw [gO_succ]; exact Nat.le_succ _
    · exact (gO_limit l (h.lt (h.down hx (ODown.le h hx w)) l k)).ge

/-- **Monotone in the argument.** -/
theorem gO_mono (h : FSys D s) (hx : x ∈ D) : Monotone (gO s x) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine monotone_nat_of_le_succ fun n => ?_
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · rw [gO_zero,gO_zero]
    · have a := lt_add_one y
      rw [gO_succ,gO_succ]; exact Nat.succ_le_succ (ih y a (h.down hx a.le) (Nat.le_succ n))
    · have a := h.lt hx lx
      rw [gO_limit lx (a n),gO_limit lx (a (n+1))]
      refine (ih _ (a n) (h.down hx (a n).le) (Nat.le_succ n)).trans (gO_down h (h.down hx (a (n+1)).le) ?_)
      have := odown_seq (j:=0) (k:=n+1) h hx lx (n:=n) (by simpa using (h.mono hx lx).monotone (Nat.le_succ n)) (a (n+1)) (Nat.zero_le _)
      simpa using this

/-- **Strictly increasing in the argument for `x ≥ ω`.** -/
theorem gO_strict (h : FSys D s) (hx : x ∈ D) (inf : ω ≤ x) : StrictMono (gO s x) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine strictMono_nat_of_lt_succ fun n => ?_
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · exact absurd inf (not_le.mpr omega0_pos)
    · have a := lt_add_one y
      have g : ω ≤ y := by
        by_contra c
        obtain ⟨j,rfl⟩ := lt_omega0.mp (not_le.mp c)
        exact absurd inf (not_le.mpr (by exact_mod_cast natCast_lt_omega0 (j+1)))
      rw [gO_succ,gO_succ]; exact Nat.succ_lt_succ (ih y a (h.down hx a.le) g (Nat.lt_succ_self n))
    · have a := h.lt hx lx
      rw [gO_limit lx (a n),gO_limit lx (a (n+1))]
      have g : s x n + 1 ≤ s x (n+1) := Order.add_one_le_of_lt (h.mono hx lx (Nat.lt_succ_self n))
      have w := odown_seq (j:=1) (k:=n+1) h hx lx (n:=n) (by simpa using g) (a (n+1)) (by omega)
      have := gO_down h (h.down hx (a (n+1)).le) w
      rw [Nat.cast_one,gO_succ] at this
      exact lt_of_le_of_lt (gO_mono h (h.down hx (a n).le) (Nat.le_succ n)) this

/-- **A larger ordinal gives a function that is larger from some argument on.** -/
theorem gO_lt (h : FSys D s) (hx : x ∈ D) (l : v < x) : ∃ N, ∀ n, N ≤ n → gO s v n < gO s x n := by
  obtain ⟨N,H⟩ := odown_all h hx (Order.add_one_le_of_lt l)
  refine ⟨N,fun n g => ?_⟩
  have := gO_down h hx (H n g)
  rwa [gO_succ] at this

/-- Below the Hardy function. -/
theorem gO_hO (h : FSys D s) (hx : x ∈ D) (n : ℕ) : gO s x n + n ≤ hO 0 s x n := by
  induction x using WellFoundedLT.induction generalizing n with
  | ind x ih =>
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · rw [gO_zero,hO_zero]; omega
    · have a := lt_add_one y
      have hy := h.down hx a.le
      have := ih y a hy (n+1)
      have := gO_mono h hy (Nat.le_succ n)
      rw [gO_succ,hO_succ]; simp only [Nat.succ_eq_add_one] at this; omega
    · have a := h.lt hx lx n
      rw [gO_limit lx a,hO_limit lx a]; exact ih _ a (h.down hx a.le) n

/-! ## The program on tapes -/

/-- **The slow-growing function on tapes**: 0 on two rows, one more under rule 3, call `n` under rule 4, the only call under rules 2 and 5. -/
def slowT (P : RTape) (n : ℕ) : ℕ :=
  if c : Raw.case P.1 = .zero then 0
  else if Raw.case P.1 = .successor then slowT ⟨callR P.1 n,callR_ranked P.2 c n⟩ n + 1
  else slowT ⟨callR P.1 n,callR_ranked P.2 c n⟩ n
termination_by P
decreasing_by all_goals exact callR_ok P.2 c n

theorem slowT_zero (r : Ranked P) (c : Raw.case P = .zero) : slowT ⟨P,r⟩ n = 0 := by rw [slowT,dif_pos c]
theorem slowT_same (r : Ranked P) (q : Ranked Q) (c : Raw.case P ≠ .zero) (g : Raw.case P ≠ .successor) (e : callR P n = Q) : slowT ⟨P,r⟩ n = slowT ⟨Q,q⟩ n := by
  subst e; rw [slowT,dif_neg c,if_neg g]
theorem slowT_succ (r : Ranked P) (q : Ranked Q) (c : Raw.case P = .successor) (e : P.dropLast = Q) : slowT ⟨P,r⟩ n = slowT ⟨Q,q⟩ n + 1 := by
  subst e; rw [slowT,dif_neg (by rw [c]; decide),if_pos c]; simp only [callR_succ c]

theorem callR_del (c : Raw.case P = .del) : callR P n = P.dropLast := by rw [callR,rstep_del c]
theorem callR_M (c : Raw.case P = .M) (e : M P = some Q) : callR P n = Q := by rw [callR,rstep_M c e]

/-- **It is the slow-growing function of the rank**, along the sequences of the cone. -/
theorem slowT_eq (h : Root R) (w : Reaches R P) (r : HasRankRaw P x) (n : ℕ) : slowT ⟨P,x,r⟩ n = gO (coneSeq R) x n := by
  induction r with
  | zero c => rw [gO_zero,slowT_zero _ c]
  | @del p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    rw [slowT_same _ ⟨_,r⟩ (by rw [c]; decide) (by rw [c]; decide) (callR_del c)]
    exact ih (w.trans (.call ⟨0,e⟩))
  | @succ p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    rw [slowT_succ _ ⟨_,r⟩ c rfl,gO_succ,ih (w.trans (.call ⟨0,e⟩))]
  | @trans p q _ c m r ih =>
    have e : rawStep p 0 = some q := by simp [rawStep,c,m]
    rw [slowT_same _ ⟨_,r⟩ (by rw [c]; decide) (by rw [c]; decide) (callR_M c m)]
    exact ih (w.trans (.call ⟨0,e⟩))
  | @lim p f q c m r ih =>
    have e : rawStep p n = some (q n) := by simp only [rawStep,c]; exact m n
    have hp : HasRankRaw p (⨆ m, f m) := .lim f q c m r
    obtain ⟨A,e',ra,lt⟩ := cone_call h w c hp n
    obtain rfl := Option.some.inj (e.symm.trans e')
    rw [slowT_same _ ⟨_,r n⟩ (by rw [c]; decide) (by rw [c]; decide) (callR_lim c e),gO_limit (limit_rank (h.reached w) c hp) lt,hasRankRaw_unique ra (r n)]
    exact ih n (w.trans (.call ⟨n,e⟩))

theorem slowT_mono (h : Root P) (r : Ranked P) : Monotone (slowT ⟨P,r⟩) := by
  obtain ⟨x,r⟩ := r
  have := gO_mono (cone_system h r) (x:=x) (le_refl x)
  rwa [show slowT ⟨P,x,r⟩ = gO (coneSeq P) x from funext (slowT_eq h (.refl P) r)]
theorem slowT_strict (h : Root P) (r : HasRankRaw P x) (inf : ω ≤ x) : StrictMono (slowT ⟨P,x,r⟩) := by
  have := gO_strict (cone_system h r) (x:=x) (le_refl x) inf
  rwa [show slowT ⟨P,x,r⟩ = gO (coneSeq P) x from funext (slowT_eq h (.refl P) r)]
/-- **A tape of larger rank has the larger value from some argument on**, in one cone. -/
theorem slowT_lt (h : Root R) (wp : Reaches R P) (wq : Reaches R Q) (r : HasRankRaw P x) (q : HasRankRaw Q y) (l : y < x) :
    ∃ N, ∀ n, N ≤ n → slowT ⟨Q,y,q⟩ n < slowT ⟨P,x,r⟩ n := by
  obtain ⟨ρ,rR⟩ := h.ranked
  obtain ⟨N,H⟩ := gO_lt (cone_system h rR) ((literal_rank_spectrum rR).mp ⟨P,wp,r⟩ : x ≤ ρ) l
  exact ⟨N,fun n g => by rw [slowT_eq h wq q,slowT_eq h wp r]; exact H n g⟩
/-- Against the run in which only rule 3 raises the counter. -/
theorem slowT_run (h : Root P) (r : Ranked P) (n : ℕ) : slowT ⟨P,r⟩ n + n ≤ runK 0 0 P r n := by
  obtain ⟨x,r⟩ := r
  rw [slowT_eq h (.refl P) r,run_hardy h (.refl P) r]; exact gO_hO (cone_system h r) (x:=x) (le_refl x) n

/-! ## Prefixes and rows -/

/-- **A proper prefix has a smaller value, for every argument.** -/
theorem slow_prefix (h : Root P) (r : Ranked P) (ra : Ranked A) (pre : A <+: P) (ne : A ≠ P) (two : 2 ≤ A.length) (n : ℕ) : slowT ⟨A,ra⟩ n < slowT ⟨P,r⟩ n := by
  obtain ⟨x,r⟩ := r
  have low : ∀ {P : Pat}, A <+: P → A ≠ P → A <+: P.dropLast := fun {P} pre ne => List.prefix_of_prefix_length_le pre (List.dropLast_prefix _) (by
    rw [List.length_dropLast]; have := lt_of_le_of_ne pre.length_le fun g => ne (pre.eq_of_length g); omega)
  induction r with
  | zero c => exact absurd (pre.eq_of_length (le_antisymm pre.length_le (by rw [two_rows c]; exact two))) ne
  | @del p x c r ih =>
    obtain ⟨a,ra⟩ := id ra
    have := (prefix_lt h (.del c r) r (List.dropLast_prefix _) ((two.trans (low pre ne).length_le))).2 (fun e => by
      have := congrArg List.length e; rw [List.length_dropLast] at this; have := pre.length_le; omega)
    exact absurd this (lt_irrefl _)
  | @succ p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    rw [slowT_succ _ ⟨_,r⟩ c rfl]
    by_cases g : A = p.dropLast
    · subst g; exact Nat.lt_succ_self _
    · exact (ih (h.child e) (low pre ne) g).trans (Nat.lt_succ_self _)
  | @trans p q _ c m r ih =>
    have e : rawStep p 0 = some q := by simp [rawStep,c,m]
    rw [slowT_same _ ⟨_,r⟩ (by rw [c]; decide) (by rw [c]; decide) (callR_M c m)]
    refine ih (h.child e) ((low pre ne).trans (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨_,e⟩)) fun g => ?_
    subst g
    exact absurd ((prefix_lt h (.trans c m r) r pre two).2 ne) (lt_irrefl _)
  | @lim p f q c m r ih =>
    have e (i : ℕ) : rawStep p i = some (q i) := by simp only [rawStep,c]; exact m i
    rw [slowT_same _ ⟨_,r n⟩ (by rw [c]; decide) (by rw [c]; decide) (callR_lim c (e n))]
    have p0 := (low pre ne).trans (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨_,e 0⟩)
    have p1 := calls_pre c (Nat.zero_le n) (e 0) (e n)
    refine ih n (h.child (e n)) (p0.trans p1) fun g => ?_
    -- call 0 is longer than the tape without its last row
    have l0 : (q 0).length = p.dropLast.length := by
      refine le_antisymm ?_ (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨_,e 0⟩).length_le
      have := p1.length_le; rw [← g] at this; exact this.trans (low pre ne).length_le
    obtain ⟨t,g0⟩ : ∃ t, p.getLast? = some t := by
      cases g : p.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at g; have := h.valid.starts.length_le; rw [g] at this; simp [base] at this
      | some t => exact ⟨t,rfl⟩
    have e0 : E p 0 = some p.dropLast := by simp only [E,g0,Eiter]
    have e1 : E p 1 = some (q 0) := by have := e 0; simpa only [rawStep,c] using this
    exact absurd l0 (longer h.valid c e0 e1).ne'

/-- **The number of rows is at most `G_P n + 2`**, for every `n`. -/
theorem rows_le_slow (h : Root P) (r : Ranked P) (n : ℕ) : P.length ≤ slowT ⟨P,r⟩ n + 2 := by
  have key : ∀ i, 2+i ≤ P.length → ∀ ra : Ranked (P.take (2+i)), i ≤ slowT ⟨P.take (2+i),ra⟩ n := by
    intro i
    induction i with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ i ih =>
      intro l ra
      have w := reach_pre h (List.take_prefix (2+(i+1)) P) (by rw [List.length_take]; omega)
      have w' := reach_pre h (List.take_prefix (2+i) P) (by rw [List.length_take]; omega)
      refine Nat.succ_le_of_lt ((ih (by omega) (h.reached w').ranked).trans_lt (slow_prefix (h.reached w) ra _ ?_ ?_ ?_ n))
      · exact (List.prefix_take_iff.mpr ⟨List.take_prefix _ _,by rw [List.length_take]; omega⟩)
      · intro e; have := congrArg List.length e; rw [List.length_take,List.length_take] at this; omega
      · rw [List.length_take]; omega
  have two : 2 ≤ P.length := h.valid.starts.length_le
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le two
  have e' : P.take (2+i) = P := List.take_of_length_le e.le
  have := key i e.ge (e'.symm ▸ r)
  have q : slowT ⟨P.take (2+i),e'.symm ▸ r⟩ n = slowT ⟨P,r⟩ n := by congr 2
  omega

/-- **The rows of call `n`** of a limit tape: at most `G n + 2`, for the value of the limit tape itself. -/
theorem rows_call (h : Root P) (r : Ranked P) (c : Raw.case P = .limit) (e : rawStep P n = some Q) : Q.length ≤ slowT ⟨P,r⟩ n + 2 := by
  rw [slowT_same r (ranked_call r e) (by rw [c]; decide) (by rw [c]; decide) (callR_lim c e)]
  exact rows_le_slow (h.child e) _ n

/-! ## Literal sums and ω-pointers -/

/-- **A literal isolated sum adds the values**, without a condition on absorption. -/
theorem slow_sum (u : Valid U) (s : Stable U) (ru : Ranked U) (v : Valid (base++D')) (iso : Isolated D') (rd : Ranked (base++D'))
    (r : Ranked (inflate U D')) (n : ℕ) : slowT ⟨inflate U D',r⟩ n = slowT ⟨U,ru⟩ n + slowT ⟨base++D',rd⟩ n := by
  have key : ∀ {P : Pat} {x : O}, HasRankRaw P x → ∀ (D : Pat) (_ : P = base++D) (_ : Valid P) (_ : Isolated D) (rd : Ranked (base++D))
      (r : Ranked (inflate U D)), slowT ⟨inflate U D,r⟩ n = slowT ⟨U,ru⟩ n + slowT ⟨base++D,rd⟩ n := by
    intro P x h
    have go : ∀ {D Q : Pat} {i : ℕ} (v : Valid (base++D)) (iso : Isolated D) (rd : Ranked (base++D)) (r : Ranked (inflate U D)),
        Raw.case (base++D) ≠ .zero → rawStep (base++D) i = some Q → (∀ W : Pat, Raw.case W = Raw.case (base++D) → ∀ Z, rawStep W i = some Z → callR W n = Z) →
        (∀ (Z : Pat) (_ : Q = base++Z) (_ : Isolated Z) (rd : Ranked (base++Z)) (r : Ranked (inflate U Z)), slowT ⟨inflate U Z,r⟩ n = slowT ⟨U,ru⟩ n + slowT ⟨base++Z,rd⟩ n) →
        slowT ⟨inflate U D,r⟩ n = slowT ⟨U,ru⟩ n + slowT ⟨base++D,rd⟩ n := by
      intro D Q i v iso rd r c e w ih
      have ne : D ≠ [] := by rintro rfl; exact c (by decide)
      obtain ⟨Z,rfl,ez,iz⟩ := lift_call u s v iso e
      have cs := same_case_above u v iso ne
      have r1 := ranked_call rd e
      have r2 := ranked_call r ez
      have i1 := ih Z rfl iz r1 r2
      have w1 := w _ rfl _ e
      have w2 := w _ cs _ ez
      by_cases g : Raw.case (base++D) = .successor
      · rw [callR_succ g] at w1; rw [callR_succ (cs.trans g)] at w2
        rw [slowT_succ r r2 (cs.trans g) w2,slowT_succ rd r1 g w1,i1]; rfl
      · rw [slowT_same r r2 (by rw [cs]; exact c) (by rw [cs]; exact g) w2,slowT_same rd r1 c g w1,i1]
    induction h with
    | @zero P c =>
      rintro D rfl _ _ rd r
      have l := two_rows c
      obtain rfl : D = [] := List.length_eq_zero_iff.mp (by rw [List.length_append,show base.length = 2 from rfl] at l; omega)
      have : inflate U [] = U := by simp [inflate,Lift]
      rw [slowT_zero rd c,Nat.add_zero]
      congr 2
    | @del P _ c h ih =>
      rintro D rfl v iso rd r
      refine go (i:=0) v iso rd r (by rw [c]; decide) (by simp only [rawStep,c]; rfl) (fun W cw Z e => ?_) fun Z eq iz rd r => ih Z eq (raw_call_valid v (i:=0) (by simp only [rawStep,c]; rfl)) iz rd r
      rw [c] at cw; simp [rawStep,cw] at e; rw [callR_del cw,e]
    | @succ P _ c h ih =>
      rintro D rfl v iso rd r
      refine go (i:=0) v iso rd r (by rw [c]; decide) (by simp only [rawStep,c]; rfl) (fun W cw Z e => ?_) fun Z eq iz rd r => ih Z eq (raw_call_valid v (i:=0) (by simp only [rawStep,c]; rfl)) iz rd r
      rw [c] at cw; simp [rawStep,cw] at e; rw [callR_succ cw,e]
    | @trans P Q _ c eq h ih =>
      rintro D rfl v iso rd r
      have e0 : rawStep (base++D) 0 = some Q := by simp only [rawStep,c]; exact eq
      refine go (i:=0) v iso rd r (by rw [c]; decide) e0 (fun W cw Z e => ?_) fun Z eq iz rd r => ih Z eq (raw_call_valid v e0) iz rd r
      rw [c] at cw; simp [rawStep,cw] at e; exact callR_M cw e
    | @lim P f q c eq h ih =>
      rintro D rfl v iso rd r
      have e0 : rawStep (base++D) n = some (q n) := by simp only [rawStep,c]; exact eq n
      refine go (i:=n) v iso rd r (by rw [c]; decide) e0 (fun W cw Z e => ?_) fun Z eq iz rd r => ih n Z eq (raw_call_valid v e0) iz rd r
      rw [c] at cw; exact callR_lim cw e
  obtain ⟨x,h⟩ := id rd
  exact key h D' rfl v iso rd r

/-- `m` copies multiply by `m`. -/
theorem slow_copies (v : Valid (base++D')) (s : Stable (base++D')) (iso : Isolated D') (rd : Ranked (base++D')) (m : ℕ)
    (r : Ranked (base++RawTransientClosure.copies 3 D' m)) (n : ℕ) :
    slowT ⟨base++RawTransientClosure.copies 3 D' m,r⟩ n = m * slowT ⟨base++D',rd⟩ n := by
  obtain ⟨a,ra⟩ := id rd
  induction m with
  | zero => rw [Nat.zero_mul]; exact slowT_zero r (by simp only [RawTransientClosure.copies,List.append_nil]; decide)
  | succ m ih =>
    obtain ⟨vn,sn,rn⟩ := repeated_isolated v s iso ra m
    have e : inflate (base++RawTransientClosure.copies 3 D' m) D' = base++RawTransientClosure.copies 3 D' (m+1) := by
      have de : (base++RawTransientClosure.copies 3 D' m).length-2 = D'.length*m := by simp [RawTransientClosure.copies_len,base]
      simp only [inflate,Lift,de,RawTransientClosure.copies,List.append_assoc]
    have r' : Ranked (inflate (base++RawTransientClosure.copies 3 D' m) D') := e ▸ r
    have : slowT ⟨base++RawTransientClosure.copies 3 D' (m+1),r⟩ n = slowT ⟨inflate (base++RawTransientClosure.copies 3 D' m) D',r'⟩ n := by congr 2; exact e.symm
    rw [this,slow_sum vn sn ⟨_,rn⟩ v iso rd r' n,ih ⟨_,rn⟩,Nat.succ_mul]

/-- **An ω-pointer multiplies by `2^(n+1)`.** -/
theorem slow_pointer (l : 0 < D'.length) (v : Valid (base++D')) (s : Stable (base++D')) (iso : Isolated D') (rd : Ranked (base++D'))
    (r : Ranked (omegaPointer D')) (n : ℕ) : slowT ⟨omegaPointer D',r⟩ n = 2^(n+1) * slowT ⟨base++D',rd⟩ n := by
  obtain ⟨a,ra⟩ := id rd
  have c : Raw.case (omegaPointer D') = .limit := case_node _ 3 _
  have e : rawStep (omegaPointer D') n = some (base++RawTransientClosure.copies 3 D' (2^(n+1))) := by
    simp only [rawStep,c]; exact omega_children l v n
  have rn : Ranked (base++RawTransientClosure.copies 3 D' (2^(n+1))) := ⟨_,(repeated_isolated v s iso ra _).2.2⟩
  rw [slowT_same r rn (by rw [c]; decide) (by rw [c]; decide) (callR_lim c e),slow_copies v s iso rd]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.slow_sum
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_call

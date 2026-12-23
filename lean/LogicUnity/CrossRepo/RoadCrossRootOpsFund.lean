import LogicUnity.CrossRepo.RoadCrossRootOpsPartTape

/-!
# CROSS-ROOT: the sequence of a limit name

For a limit name take the canonical tape, follow the calls of rules 2 and 5 (they keep the rank) to the first limit tape, and read the ranks of its calls.

* **`cone_total`**: in the cone of a root, of two tapes one is always in the cone of the other. **`limit_unique`**: so a cone has at most one limit tape of each rank.
* `limN P h`: the first limit tape, by search; it exists for every limit rank (`tie_ends`).
* **`CNam.fs u n`**: the program. For a limit `u` the canonical name of call `n` of the limit tape; `fs (u+1) n = u` (`fs_succ`), `fs 0 n = 0` (`fs_zero`).
* **`fs_lt`** (below `u`, for `u ≠ 0`), **`fs_strict`** (strictly increasing for limits), **`fs_cofinal`**, **`fs_lub`**, **`fs_sup`** (supremum `u`).
* **`fs_any`**: every limit tape of rank `u` in any chain cone gives this sequence. The canonical tape is only one way to find it.
* **`bachmann`**: `u[n] < v < u` gives `u[n] ≤ v[m]` for every `m`, also `m = 0`. On tapes: `bach_tape`, for two limit tapes in one cone of a root.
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
variable {N A B C P Q M' Y : Pat} {x y a b : O} {n m i j k : ℕ}

/-! ## A cone is one chain -/

/-- **Of two tapes in the cone of a root, one is in the cone of the other**, also if the ranks are equal. -/
theorem cone_total (acc : Acc (StepR rawStep) N) : ∀ {A C : Pat}, Root N → Reaches N A → Reaches N C → Reaches A C ∨ Reaches C A := by
  induction acc with
  | intro N _ ih =>
    intro A C h wa wc
    rcases reach_cases wc with rfl|⟨c,⟨j,ej⟩,rc⟩
    · exact .inr wa
    rcases reach_cases wa with rfl|⟨a,⟨i,ei⟩,ra⟩
    · exact .inl wc
    rcases le_total i j with le|le
    · exact ih c ⟨j,ej⟩ (h.child ej) ((step_join h ei ej le).trans ra) rc
    · exact ih a ⟨i,ei⟩ (h.child ei) ra ((step_join h ej ei le).trans rc)

/-- A call of a limit tape has smaller rank, and so has everything below it. -/
theorem limit_below (h : Root N) (c : Raw.case N = .limit) (r : HasRankRaw N x) (w : Reaches N Q) (q : HasRankRaw Q y) (ne : N ≠ Q) : y < x := by
  rcases reach_cases w with e|⟨R,⟨i,e⟩,t⟩
  · exact absurd e ne
  obtain ⟨z,rz⟩ := (h.child e).ranked
  obtain ⟨u,l,ru⟩ := reach_rank t rz
  rw [hasRankRaw_unique q ru]
  exact l.trans_lt ((h.strict_iff e r rz).mpr (by rw [c]; decide))

/-- **A cone has at most one limit tape of each rank.** -/
theorem limit_unique (h : Root P) (wa : Reaches P N) (wb : Reaches P M') (cn : Raw.case N = .limit) (cm : Raw.case M' = .limit)
    (rn : HasRankRaw N x) (rm : HasRankRaw M' x) : N = M' := by
  obtain ⟨_,r⟩ := h.ranked
  by_contra ne
  rcases cone_total (raw_calls_accessible r) h wa wb with w|w
  · exact (limit_below (h.reached wa) cn rn w rm ne).false
  · exact (limit_below (h.reached wb) cm rm w rn (Ne.symm ne)).false

/-! ## The limit tape of a tape -/

/-- One call that keeps the rank, if rule 2 or rule 5 applies. -/
def tie1 (P : Pat) : Pat := match Raw.case P with
  | .del => P.dropLast
  | .M => (M P).getD P
  | _ => P

def tie : ℕ → Pat → Pat
  | 0, P => P
  | k+1, P => tie k (tie1 P)

/-- **The calls of rules 2 and 5 end at a limit tape**, if the rank is a limit. -/
theorem tie_ends (r : HasRankRaw P x) (l : IsSuccLimit x) : ∃ k, Raw.case (tie k P) = .limit ∧ Reaches P (tie k P) ∧ HasRankRaw (tie k P) x := by
  induction r with
  | zero _ => exact absurd l fun h => h.ne_bot rfl
  | @del p _ c d ih =>
    obtain ⟨k,e,w,q⟩ := ih l
    have t : tie1 p = p.dropLast := by simp only [tie1,c]
    exact ⟨k+1,by rwa [tie,t],by rw [tie,t]; exact (Reaches.call ⟨0,by simp [rawStep,c]⟩).trans w,by rwa [tie,t]⟩
  | succ _ _ _ => exact absurd l fun h => h.isSuccPrelimit.succ_ne _ rfl
  | @lim p f q c m s _ => exact ⟨0,c,.refl _,.lim f q c m s⟩
  | @trans p q _ c m d ih =>
    obtain ⟨k,e,w,z⟩ := ih l
    have t : tie1 p = q := by simp only [tie1,c,m,Option.getD_some]
    exact ⟨k+1,by rwa [tie,t],by rw [tie,t]; exact (Reaches.call ⟨0,by simp [rawStep,c,m]⟩).trans w,by rwa [tie,t]⟩

/-- The first limit tape. -/
def limN (P : Pat) (h : ∃ k, Raw.case (tie k P) = .limit) : Pat := tie (Nat.find h) P

/-- `N` is the limit tape to `P`. -/
structure LimAt (P N : Pat) (x : O) : Prop where
  tag : Raw.case N = .limit
  path : Reaches P N
  rank : HasRankRaw N x

theorem limAt_tie (r : HasRankRaw P x) (l : IsSuccLimit x) : ∃ k, LimAt P (tie k P) x := (tie_ends r l).imp fun _ h => ⟨h.1,h.2.1,h.2.2⟩

theorem tie_lim (c : Raw.case P = .limit) : ∀ k, tie k P = P
  | 0 => rfl
  | k+1 => by rw [tie,show tie1 P = P by simp only [tie1,c],tie_lim c k]

theorem tie_add (k m : ℕ) (P : Pat) : tie (k+m) P = tie m (tie k P) := by
  induction k generalizing P with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add,tie,ih]; rfl

theorem limN_at (h : ∃ k, Raw.case (tie k P) = .limit) (r : HasRankRaw P x) (l : IsSuccLimit x) : LimAt P (limN P h) x := by
  obtain ⟨k,t⟩ := limAt_tie r l
  have e : limN P h = tie k P := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' h t.tag)
    rw [tie_add,tie_lim (Nat.find_spec h)]; rfl
  rw [e]; exact t

/-! ## The calls of a limit tape -/

theorem lim_call (c : Raw.case N = .limit) (r : HasRankRaw N x) (n : ℕ) : ∃ Q, rawStep N n = some Q := by
  cases r with
  | zero h | del h _ | succ h _ | trans h _ _ => rw [c] at h; cases h
  | lim f q _ e _ => exact ⟨q n,by simp only [rawStep,c]; exact e n⟩

/-- A longer tape over a prefix has greater rank. -/
theorem prefix_lt (h : Root P) (r : HasRankRaw P x) (q : HasRankRaw Q y) (pre : Q <+: P) (two : 2 ≤ Q.length) : y ≤ x ∧ (Q ≠ P → y < x) := by
  by_cases e : Q = P
  · subst e; exact ⟨(hasRankRaw_unique q r).le,fun n => absurd rfl n⟩
  have l : Q.length < P.length := lt_of_le_of_ne pre.length_le fun g => e (pre.eq_of_length g)
  have := (lt_add_one y).trans_le (prefix_gap h.valid h.stable h.free r q pre two l)
  exact ⟨this.le,fun _ => this⟩

/-- **Later calls are longer tapes over earlier ones.** -/
theorem calls_pre (c : Raw.case N = .limit) (le : n ≤ m) (ea : rawStep N n = some A) (eb : rawStep N m = some B) : A <+: B := by
  simp only [rawStep,c] at ea eb
  exact DotConeDescent.E_prefix_at (Nat.succ_le_succ le) ea eb

/-- **A prefix of smaller rank stays below the walk.** -/
theorem keep (h : Root P) (w : Reaches P Q) (pre : A <+: P) (ra : HasRankRaw A a) (rq : HasRankRaw Q x) (l : a < x) : A <+: Q := by
  revert h pre
  induction w with
  | refl => exact fun _ pre => pre
  | @tail R P t st ih =>
    intro h pre
    obtain ⟨i,e⟩ := st
    have hR := h.child e
    refine ih hR ?_
    have ne : A.length ≠ P.length := fun g => by
      obtain rfl := pre.eq_of_length g
      obtain ⟨y,le,ry⟩ := reach_rank ((Reaches.call ⟨i,e⟩).trans t) ra
      rw [hasRankRaw_unique rq ry] at l
      exact absurd l (not_lt.mpr le)
    have dp : A <+: P.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix _) (by rw [List.length_dropLast]; have := pre.length_le; omega)
    exact dp.trans (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨_,e⟩)

/-- **Bachmann's property on tapes.** `N` and `Y` are limit tapes in one cone. If call `n` of `N` has rank `a < y < x`, then every call of `Y` has rank at least `a`. -/
theorem bach_tape (h : Root P) (wn : Reaches P N) (wy : Reaches P Y) (cn : Raw.case N = .limit) (cy : Raw.case Y = .limit)
    (rn : HasRankRaw N x) (ry : HasRankRaw Y y) (ea : rawStep N n = some A) (ra : HasRankRaw A a) (eb : rawStep Y m = some B) (rb : HasRankRaw B b)
    (lo : a < y) (hi : y < x) : a ≤ b := by
  obtain ⟨_,rp⟩ := h.ranked
  have hN := h.reached wn
  have hY := h.reached wy
  have w : Reaches N Y := by
    rcases cone_total (raw_calls_accessible rp) h wn wy with w|w
    · exact w
    · obtain ⟨z,l,q⟩ := reach_rank w ry
      rw [hasRankRaw_unique rn q] at hi
      exact absurd hi (not_lt.mpr l)
  have two : 2 ≤ A.length := (hN.child ea).valid.starts.length_le
  rcases reach_cases w with e|⟨c,⟨j,ej⟩,t⟩
  · subst e; exact absurd (hasRankRaw_unique ry rn) hi.ne
  have hc := hN.child ej
  obtain ⟨z,rz⟩ := hc.ranked
  obtain ⟨u,l,ru⟩ := reach_rank t rz
  obtain rfl := hasRankRaw_unique ry ru
  have pre : A <+: c := by
    rcases le_total n j with le|le
    · exact calls_pre cn le ea ej
    · have := (prefix_lt (hN.child ea) ra rz (calls_pre cn le ej ea) hc.valid.starts.length_le).1
      exact absurd (lo.trans_le l) (not_lt.mpr this)
  have py := keep hc t pre ra ry lo
  have ne : A.length ≠ Y.length := fun g => by
    obtain rfl := py.eq_of_length g
    exact lo.ne (hasRankRaw_unique ra ry)
  have dp : A <+: Y.dropLast := List.prefix_of_prefix_length_le py (List.dropLast_prefix _) (by rw [List.length_dropLast]; have := py.length_le; omega)
  exact (prefix_lt (hY.child eb) rb ra (dp.trans (RawStablePrefixAccess.stable_step_prefix hY.valid hY.stable ⟨_,eb⟩)) two).1

/-- **The ranks of the calls grow strictly**: two equal neighbours would repeat for ever, below the supremum. -/
theorem calls_strict (h : Root N) (c : Raw.case N = .limit) (ea : rawStep N n = some A) (eb : rawStep N (n+1) = some B)
    (ra : HasRankRaw A a) (rb : HasRankRaw B b) : a < b := by
  have two : 2 ≤ A.length := (h.child ea).valid.starts.length_le
  refine (prefix_lt (h.child eb) rb ra (calls_pre c (Nat.le_succ n) ea eb) two).2 fun e => ?_
  subst e
  obtain ⟨x,r⟩ := h.ranked
  have low := (h.strict_iff ea r ra).mpr (by rw [c]; decide)
  have all : ∀ k, rawStep N (n+k) = some A := by
    intro k
    induction k with
    | zero => exact ea
    | succ k ih =>
      simp only [rawStep,c] at ea eb ih ⊢
      rw [DotConeDescent.E_add N (n+1) 1,ea,Option.bind_some] at eb
      rw [show n+(k+1)+1 = n+k+1+1 by omega,DotConeDescent.E_add N (n+k+1) 1,ih,Option.bind_some]
      exact eb
  cases r with
  | zero h | del h _ | succ h _ | trans h _ _ => rw [c] at h; cases h
  | lim f q _ e s =>
    refine absurd low (not_lt.mpr (Ordinal.iSup_le fun m => ?_))
    have em : rawStep N m = some (q m) := by simp only [rawStep,c]; exact e m
    exact (prefix_lt (h.child (all m)) ra (s m) (calls_pre c (Nat.le_add_left m n) em (all m)) (h.child em).valid.starts.length_le).1

/-- **The rank of a limit tape is the supremum of its calls.** -/
theorem calls_sup (c : Raw.case N = .limit) (r : HasRankRaw N x) (l : y < x) : ∃ n A a, rawStep N n = some A ∧ HasRankRaw A a ∧ y < a := by
  cases r with
  | zero h | del h _ | succ h _ | trans h _ _ => rw [c] at h; cases h
  | lim f q _ e s =>
    obtain ⟨m,h⟩ := Ordinal.lt_iSup_iff.mp l
    exact ⟨m,q m,f m,by simp only [rawStep,c]; exact e m,s m,h⟩

/-! ## The sequence of a name -/
namespace CNam
variable {u v w : CNam}

/-- The tape of a name lies in a chain cone. -/
theorem tapeC_cone (u : CNam) : ∃ n, Reaches (family epsStep n) (tapeC u) := by
  obtain ⟨Q,h,_⟩ := u.ord_spec
  refine ⟨u.1.1,?_⟩
  unfold tapeC tapeN
  rw [h]; exact cwalk_reach (rootAt epsilon_jump u.1.1).1 h

theorem cone_up (l : n ≤ m) (w : Reaches (family epsStep n) P) : Reaches (family epsStep m) P :=
  (reach_pre (rootAt epsilon_jump m).1 (ordered l) (rootAt epsilon_jump n).1.valid.starts.length_le).trans w

/-- **Any two tapes of chain cones lie in one cone.** -/
theorem cone_two (p : ∃ n, Reaches (family epsStep n) P) (q : ∃ n, Reaches (family epsStep n) Q) :
    ∃ n, Reaches (family epsStep n) P ∧ Reaches (family epsStep n) Q := by
  obtain ⟨i,p⟩ := p
  obtain ⟨j,q⟩ := q
  exact ⟨max i j,cone_up (le_max_left _ _) p,cone_up (le_max_right _ _) q⟩

theorem lim_ex (h : u.kindC = .limit) : ∃ k, Raw.case (tie k (tapeC u)) = .limit :=
  (tie_ends (tapeC_rank u) ((u.kindC_spec _).mp h)).imp fun _ h => h.1

/-- The limit tape of a limit name. -/
def limC (u : CNam) (h : u.kindC = .limit) : Pat := limN (tapeC u) (lim_ex h)

theorem limC_at (h : u.kindC = .limit) : LimAt (tapeC u) (limC u h) u.ord := limN_at _ (tapeC_rank u) ((u.kindC_spec _).mp h)

theorem call_ok (h : u.kindC = .limit) (n : ℕ) : ∃ Q, rawStep (limC u h) n = some Q ∧ OrdK Q := by
  have t := limC_at h
  obtain ⟨Q,e⟩ := lim_call t.tag t.rank n
  obtain ⟨m,w⟩ := tapeC_cone u
  exact ⟨Q,e,.path (n:=m) ((w.trans t.path).trans (.call ⟨n,e⟩))⟩

/-- Call `n` of the limit tape. -/
def callC (u : CNam) (h : u.kindC = .limit) (n : ℕ) : Pat := (rawStep (limC u h) n).getD []

theorem callC_eq (h : u.kindC = .limit) (n : ℕ) : rawStep (limC u h) n = some (callC u h n) := by
  obtain ⟨Q,e,_⟩ := call_ok h n
  rw [callC,e]; rfl
theorem callC_in (h : u.kindC = .limit) (n : ℕ) : OrdK (callC u h n) := by
  obtain ⟨Q,e,o⟩ := call_ok h n
  rw [callC,e]; exact o

/-- **The sequence of a name.** For a limit: the name of call `n` of its limit tape. For `x+1` it is `x`, for 0 it is 0. -/
def fs (u : CNam) (n : ℕ) : CNam := if h : u.kindC = .limit then ofTape (callC u h n) (callC_in h n) else u.predC

theorem fs_rank (h : u.kindC = .limit) (n : ℕ) : HasRankRaw (callC u h n) (fs u n).ord := by
  obtain ⟨x,r⟩ := (callC_in h n).rank
  rw [fs,dif_pos h,ord_ofTape _ r]; exact r

theorem limC_cone (h : u.kindC = .limit) : ∃ n, Reaches (family epsStep n) (limC u h) := (tapeC_cone u).imp fun _ w => w.trans (limC_at h).path
theorem limC_root (h : u.kindC = .limit) : Root (limC u h) := by
  obtain ⟨n,w⟩ := limC_cone h
  exact (rootAt epsilon_jump n).1.reached w

/-- **Any limit tape of rank `u` in a chain cone gives the sequence.** Limit tapes outside the chain cones can give others (`two_seqs`). -/
theorem fs_any (p : ∃ m, Reaches (family epsStep m) N) (c : Raw.case N = .limit) (r : HasRankRaw N u.ord) (e : rawStep N n = some A) :
    HasRankRaw A (fs u n).ord := by
  have l : IsSuccLimit u.ord := by
    obtain ⟨m,w⟩ := p
    have hN := (rootAt epsilon_jump m).1.reached w
    refine Ordinal.isSuccLimit_iff.mpr ⟨fun z => ?_,Order.isSuccPrelimit_of_succ_lt fun b l => ?_⟩
    · obtain ⟨_,rA⟩ := (hN.child e).ranked
      have := (hN.strict_iff e r rA).mpr (by rw [c]; decide)
      rw [z] at this; exact absurd this (not_lt.mpr zero_le)
    · obtain ⟨n,A,a,e,ra,l⟩ := calls_sup c r l
      exact (Order.succ_le_of_lt l).trans_lt ((hN.strict_iff e r ra).mpr (by rw [c]; decide))
  have h : u.kindC = .limit := (u.kindC_spec _).mpr l
  obtain ⟨m,w,z⟩ := cone_two p (limC_cone h)
  have t := limC_at h
  obtain rfl := limit_unique (rootAt epsilon_jump m).1 w z c t.tag r t.rank
  obtain rfl := Option.some.inj (e.symm.trans (callC_eq h n))
  exact fs_rank h n

theorem fs_zero (n : ℕ) : fs 0 n = 0 := by
  have h : (0:CNam).kindC = .zero := zero_iff.mpr rfl
  rw [fs,dif_neg (by rw [h]; decide),predC_of (by rw [h]; decide)]
theorem fs_succ (u : CNam) (n : ℕ) : fs (u+1) n = u := by
  rw [fs,dif_neg (by rw [kind_add_one]; decide),CNam.pred_succ]

/-- **Below the name**, unless the name is zero. -/
theorem fs_lt (h : u ≠ 0) (n : ℕ) : fs u n < u := by
  cases k : u.kindC with
  | zero => exact absurd (zero_iff.mp k) h
  | succ => obtain ⟨v,rfl⟩ := succ_iff.mp k; rw [fs_succ]; exact lt_succ.mpr le_rfl
  | limit => exact lt_ord.mpr (((limC_root k).strict_iff (callC_eq k n) (limC_at k).rank (fs_rank k n)).mpr (by rw [(limC_at k).tag]; decide))

/-- **Strictly increasing** for limits. -/
theorem fs_strict (h : u.kindC = .limit) : StrictMono (fs u) :=
  strictMono_nat_of_lt_succ fun n => lt_ord.mpr (calls_strict (limC_root h) (limC_at h).tag (callC_eq h n) (callC_eq h (n+1)) (fs_rank h n) (fs_rank h _))
theorem fs_mono (u : CNam) : Monotone (fs u) := by
  by_cases h : u.kindC = .limit
  · exact (fs_strict h).monotone
  · intro n m _; rw [fs,fs,dif_neg h,dif_neg h]

/-- **The supremum is the name.** -/
theorem fs_cofinal (h : u.kindC = .limit) (l : v < u) : ∃ n, v < fs u n := by
  obtain ⟨n,A,a,e,ra,l⟩ := calls_sup (limC_at h).tag (limC_at h).rank (lt_ord.mp l)
  obtain rfl := Option.some.inj (e.symm.trans (callC_eq h n))
  exact ⟨n,lt_ord.mpr (by rwa [hasRankRaw_unique ra (fs_rank h n)] at l)⟩
theorem fs_lub (h : u.kindC = .limit) : IsLUB (Set.range (fs u)) u := by
  have ne : u ≠ 0 := (limit_iff.mp h).1
  refine ⟨fun _ ⟨n,e⟩ => e ▸ (fs_lt ne n).le,fun v b => le_of_not_gt fun l => ?_⟩
  obtain ⟨n,k⟩ := fs_cofinal h l
  exact absurd k (not_lt.mpr (b ⟨n,rfl⟩))
/-- As ordinals. -/
theorem fs_sup (h : u.kindC = .limit) : (⨆ n, (fs u n).ord) = u.ord := by
  refine le_antisymm (Ordinal.iSup_le fun n => (lt_ord.mp (fs_lt (limit_iff.mp h).1 n)).le) (le_of_not_gt fun l => ?_)
  obtain ⟨n,A,a,e,ra,l⟩ := calls_sup (limC_at h).tag (limC_at h).rank l
  obtain rfl := Option.some.inj (e.symm.trans (callC_eq h n))
  rw [hasRankRaw_unique ra (fs_rank h n)] at l
  exact absurd l (not_lt.mpr (Ordinal.le_iSup (fun n => (fs u n).ord) n))

/-- **Bachmann's property**: `x[n] < y < x` gives `x[n] ≤ y[m]` for every `m`, also `m = 0`. -/
theorem bachmann (lo : fs u n < v) (hi : v < u) (m : ℕ) : fs u n ≤ fs v m := by
  cases kv : v.kindC with
  | zero => rw [zero_iff.mp kv] at lo; exact absurd lo (not_lt.mpr (zero_le' _))
  | succ => obtain ⟨w,rfl⟩ := succ_iff.mp kv; rw [fs_succ]; exact lt_succ.mp lo
  | limit =>
    have ku : u.kindC = .limit := by
      cases ku : u.kindC with
      | zero => rw [zero_iff.mp ku] at hi; exact absurd hi (not_lt.mpr (zero_le' _))
      | succ => obtain ⟨w,rfl⟩ := succ_iff.mp ku; rw [fs_succ] at lo; exact absurd (lt_succ.mp hi) (not_le.mpr lo)
      | limit => rfl
    obtain ⟨i,w,z⟩ := cone_two (limC_cone ku) (limC_cone kv)
    exact le_ord.mpr (bach_tape (rootAt epsilon_jump i).1 w z (limC_at ku).tag (limC_at kv).tag (limC_at ku).rank (limC_at kv).rank
      (callC_eq ku n) (fs_rank ku n) (callC_eq kv m) (fs_rank kv m) (lt_ord.mp lo) (lt_ord.mp hi))

end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_any
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_sup
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.bachmann

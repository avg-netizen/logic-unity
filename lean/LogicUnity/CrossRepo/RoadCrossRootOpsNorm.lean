import LogicUnity.CrossRepo.RoadCrossRootOpsLongest

/-!
# CROSS-ROOT: the least number of rows as a function on names

For a name `u` of an ordinal below the height, `rowsC u` is the least number of rows of a tape of rank `u` in the chain cones. No bound on the rank.
* The program: go on from the canonical tape of `u+1` by rules 2 and 5 until rule 3 applies, and drop the last row. **`leastT u`** is this tape, `rowsC u` its number of rows.
  **`rowsC_least`**: no tape of rank `u` in any chain cone has fewer rows. **`rowsC_cone`**: `leastT u` lies in every chain cone whose root has at least the rank `u`; so the least number does
  not depend on the root.
* **`rowsC_prefix`**: every proper prefix of a tape of a chain cone has the least number of rows for its rank; `leastT_unique`: `leastT u` is the only such prefix of rank `u`. `rowsC_term`: below `ε_(ω^ω)` it is `rowsT`.
* **`rowsC_max`**: the calls of the limit tape are such prefixes; hence `u[n]` is the largest name below `u` with at most `rowsC u[n]` rows. `rowsC_cut`: for every number `k` the largest name
  below `u` with at most `k` rows is the rank of the first `k` rows of any longer call.
* **`call_exact`**: call `n` of a limit tape `W` with the last row `(0,1,2,z,…)` has `z-1 + 2^(n+1)·(|W|-z)` rows; `rowsC_fs`, `fs_low`: so has `u[n]`, and this is at least `2^(n+1)+2`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open RawFrozenSuffixCopy RawIsolatedProduct
variable {a b w x y : O} {i j k m n z L : ℕ} {A B N P Q W : Pat}

/-! ## Stopped tapes and proper prefixes -/

/-- **A cone has at most one tape of each rank on which rule 1, 3 or 4 applies.** -/
theorem stop_unique (h : Root N) (wa : Reaches N P) (wb : Reaches N Q) (ca : Raw.case P ≠ .M ∧ Raw.case P ≠ .del) (cb : Raw.case Q ≠ .M ∧ Raw.case Q ≠ .del)
    (ra : HasRankRaw P x) (rb : HasRankRaw Q x) : P = Q := by
  have one : ∀ {P Q : Pat}, Reaches N P → Raw.case P ≠ .M → HasRankRaw P x → HasRankRaw Q x → Reaches P Q → P = Q := fun {P Q} w c r s t => by
    rcases reach_cases t with e|⟨C,⟨j,e⟩,t⟩
    · exact e
    · have hP := h.reached w
      obtain ⟨c',rc⟩ := (hP.child e).ranked
      obtain ⟨y,l,ry⟩ := reach_rank t rc
      obtain rfl := hasRankRaw_unique s ry
      exact absurd ((hP.strict_iff e r rc).mpr c) (not_lt.mpr l)
  obtain ⟨_,r⟩ := h.ranked
  rcases cone_total (raw_calls_accessible r) h wa wb with t|t
  · exact one wa ca.1 ra rb t
  · exact (one wb cb.1 rb ra t).symm

/-- A proper prefix, with at least two rows, of a tape of a chain cone. -/
def Early (A : Pat) : Prop := 2 ≤ A.length ∧ ∃ i W, Reaches (family epsStep i) W ∧ A <+: W ∧ A ≠ W

theorem Early.cone (h : Early A) : ∃ i, Reaches (family epsStep i) A := by
  obtain ⟨two,i,W,w,p,_⟩ := h
  exact ⟨i,w.trans (reach_pre ((rootAt epsilon_jump i).1.reached w) p two)⟩
/-- **It has the least number of rows for its rank, in all chain cones.** -/
theorem Early.least (h : Early A) (ra : HasRankRaw A x) (w : Reaches (family epsStep j) P) (r : HasRankRaw P x) : A.length ≤ P.length := by
  obtain ⟨two,i,W,wW,p,ne⟩ := h
  obtain ⟨m,a,b⟩ := CNam.cone_two ⟨i,wW⟩ ⟨j,w⟩
  exact prefix_floor (rootAt epsilon_jump m).1 a p ne two ra b r
theorem early_drop (w : Reaches (family epsStep i) W) (h : 3 ≤ W.length) : Early W.dropLast := by
  refine ⟨by rw [List.length_dropLast]; omega,i,W,w,List.dropLast_prefix _,fun e => ?_⟩
  have := congrArg List.length e
  rw [List.length_dropLast] at this; omega
/-- A call of a limit tape is a proper prefix of the next call. -/
theorem early_call (w : Reaches (family epsStep i) W) (c : Raw.case W = .limit) (e : rawStep W n = some A) : Early A := by
  have hW := (rootAt epsilon_jump i).1.reached w
  obtain ⟨x,r⟩ := hW.ranked
  obtain ⟨B,eB⟩ := lim_call c r (n+1)
  obtain ⟨a,ra⟩ := (hW.child e).ranked
  obtain ⟨b,rb⟩ := (hW.child eB).ranked
  exact ⟨by have := call_rows_ge w c e; omega,i,B,w.trans (.call ⟨_,eB⟩),calls_pre c (Nat.le_succ n) e eB,
    fun q => (calls_strict hW c e eB ra rb).ne (hasRankRaw_unique ra (q ▸ rb))⟩

/-! ## One such prefix for each rank -/

theorem early_acyclic {A : Pat} (acc : Acc (StepR rawStep) A) : ∀ c, StepR rawStep c A → ¬ Reaches c A := by
  induction acc with
  | intro A _ ih =>
    intro c s w
    rcases reach_cases w with rfl|⟨d,t,v⟩
    · exact ih _ s _ s w
    · exact ih c s d t (v.trans (.call s))

theorem early_reach (h : Root P) (w : Reaches P Q) (pre : A <+: P) (ne : A ≠ P) (two : 2 ≤ A.length) (ra : HasRankRaw A a) (rq : HasRankRaw Q a) : Reaches A Q := by
  obtain ⟨xs,hx⟩ := reach_walk w
  clear w
  induction xs generalizing P with
  | nil =>
    obtain rfl : P = Q := Option.some.inj hx
    exact absurd ((prefix_lt h rq ra pre two).2 ne) (lt_irrefl _)
  | cons i xs ih =>
    obtain ⟨c,e,f⟩ := Option.bind_eq_some_iff.mp hx
    have dp : A <+: P.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix _) (by
      have l : A.length < P.length := lt_of_le_of_ne pre.length_le fun g => ne (pre.eq_of_length g)
      rw [List.length_dropLast]; omega)
    have pc : A <+: c := dp.trans (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨_,e⟩)
    by_cases q : A = c
    · exact q ▸ walk_reach f
    · exact ih (h.child e) pc q f

/-- **For each rank there is at most one such prefix**, in all chain cones together. -/
theorem early_unique (hA : Early A) (hB : Early B) (ra : HasRankRaw A x) (rb : HasRankRaw B x) : A = B := by
  obtain ⟨tA,i,V,wV,pV,nV⟩ := id hA
  obtain ⟨tB,j,W,wW,pW,nW⟩ := id hB
  obtain ⟨k,wa⟩ := hA.cone
  obtain ⟨l,wb⟩ := hB.cone
  have key : ∀ {A B V : Pat} {i l : ℕ}, 2 ≤ A.length → Reaches (family epsStep i) V → A <+: V → A ≠ V → Reaches (family epsStep l) B → HasRankRaw A x → HasRankRaw B x → Reaches A B := by
    intro A B V i l two wV pV nV wb ra rb
    obtain ⟨m,p,q⟩ := CNam.cone_two ⟨i,wV⟩ ⟨l,wb⟩
    have hN := (rootAt epsilon_jump m).1
    obtain ⟨z,rz⟩ := hN.ranked
    obtain ⟨v,rv⟩ := (hN.reached p).ranked
    exact early_reach (hN.reached p) (cone_chain (raw_calls_accessible rz) hN q p rb rv ((prefix_lt (hN.reached p) rv ra pV two).2 nV)) pV nV two ra rb
  have ab := key tA wV pV nV wb ra rb
  have ba := key tB wW pW nW wa rb ra
  rcases reach_cases ab with e|⟨c,s,t⟩
  · exact e
  · exact absurd (t.trans ba) (early_acyclic (raw_calls_accessible ra) c s)

/-! ## The exact number of rows of a call -/

theorem optMap_rows {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, optMap f l = some r → r.length = l.length
  | [], r, h => by obtain rfl := Option.some.inj h; rfl
  | x::l, r, h => by
    unfold optMap at h
    split at h
    · rename_i y ys _ e2
      obtain rfl := Option.some.inj h
      rw [List.length_cons,List.length_cons,optMap_rows e2]
    · cases h

/-- One round of rule 4 copies the rows from `a` on. -/
theorem estep_len (h1 : 1 ≤ z) (h2 : z ≤ A.length) (e : Estep z A = some Q) : Q.length = 2*A.length+1-z := by
  unfold Estep copied at e
  split at e
  · cases e
  rw [List.getLast?_concat] at e
  dsimp only at e
  unfold copiedWith at e
  split at e
  · cases e
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp e
  have l := optMap_rows hr
  rw [List.length_append,List.dropLast_concat,l,List.length_take,List.length_drop,List.length_append]
  have f1 : fromEnd [z,A.length+1,A.length+2] (1+2) = z := rfl
  have f2 : fromEnd [z,A.length+1,A.length+2] (1+1) = A.length+1 := rfl
  rw [f1,f2,List.length_singleton]
  omega

theorem eiter_len (h1 : 1 ≤ z) : ∀ m {A Q : Pat}, z ≤ A.length → Eiter z m A = some Q → Q.length+1 = z+2^m*(A.length+1-z)
  | 0, A, Q, h, e => by obtain rfl := Option.some.inj e; rw [pow_zero]; omega
  | m+1, A, Q, h, e => by
    rw [Eiter,Option.bind_eq_some_iff] at e
    obtain ⟨B,e1,e2⟩ := e
    have l := estep_len h1 h e1
    rw [eiter_len h1 m (by omega) e2,l,pow_succ,Nat.mul_assoc]
    congr 2; omega

/-- **The number of rows of a call**, `z` the reference of the last row of the limit tape. -/
theorem call_exact (w : Reaches (family epsStep i) W) (c : Raw.case W = .limit) : ∃ z, 3 ≤ z ∧ z < W.length ∧
    W.getLast? = some ([0,1,2,z,W.length,W.length+1],3) ∧ ∀ n Q, rawStep W n = some Q → Q.length+1 = z+2^(n+1)*(W.length-z) := by
  have four := limit_four w c
  obtain ⟨g,n,rfl,G⟩ := Shape.cone_lawful w
  rw [Shape.tape_length] at four ⊢
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have L := G (n+1) (by omega) (by omega)
  have last : (Shape.tape g (n+1)).getLast? = some (Shape.row g (n+1)) := by rw [Shape.tape_succ,List.getLast?_concat]
  have k : ∃ z, g (n+1) = .N z := by
    have c' := c
    unfold Raw.case at c'
    split at c'
    · cases c'
    split at c'
    · cases c'
    unfold kind at c'
    rw [if_neg ‹_›,last] at c'
    cases e : g (n+1) with
    | N z => exact ⟨z,rfl⟩
    | B => have := (Shape.law_B e).mp L; omega
    | R => rw [Shape.row_R e] at c'; simp at c'
    | K b => rw [Shape.row_K e] at c'; simp at c'
    | F b => rw [Shape.row_F e] at c'; simp at c'; split at c' <;> cases c'
    | S t z => have := (Shape.law_S e).mp L; rw [Shape.row_S e] at c'; simp at c'; omega
    | V =>
      rw [Shape.row_V e] at c'; simp at c'
  obtain ⟨z,e⟩ := k
  have l := (Shape.law_N e).mp L
  refine ⟨z,l.1,l.2.1,by rw [last,Shape.row_N e],fun m Q q => ?_⟩
  simp only [rawStep,c] at q
  unfold E at q
  rw [last,Shape.row_N e] at q
  have r : Eiter z (m+1) (Shape.tape g n) = some Q := by rw [← Shape.tape_dropLast]; exact q
  have := eiter_len (by omega) (m+1) (by rw [Shape.tape_length]; omega) r
  rwa [Shape.tape_length] at this

namespace CNam
variable {u v p : CNam}

/-! ## The program -/

/-- The tape of rank `u+1` on which rule 3 applies. -/
def succT (u : CNam) : Pat := stopT (tapeC (u+1)) ⟨_,tapeC_rank (u+1)⟩
/-- **A tape of rank `u` with the least number of rows.** -/
def leastT (u : CNam) : Pat := (succT u).dropLast
/-- **The least number of rows for the rank `u`.** -/
def rowsC (u : CNam) : ℕ := (leastT u).length

theorem succT_spec (u : CNam) : Raw.case (succT u) = .successor ∧ (∃ i, Reaches (family epsStep i) (succT u)) ∧ HasRankRaw (succT u) (u.ord+1) := by
  obtain ⟨c,w,r⟩ := stopT_spec ⟨_,tapeC_rank (u+1)⟩ (tapeC_rank (u+1))
  obtain ⟨i,t⟩ := tapeC_cone (u+1)
  have tw := t.trans w
  have h := (rootAt epsilon_jump i).1.reached tw
  replace r : HasRankRaw (succT u) (u.ord+1) := by
    have e : (u+1).ord = u.ord+1 := by rw [ord_add,ord_one]
    exact e ▸ (r : HasRankRaw (succT u) (u+1).ord)
  refine ⟨?_,⟨i,tw⟩,r⟩
  change Raw.case (stopT _ _) = _
  cases q : Raw.case (stopT (tapeC (u+1)) ⟨_,tapeC_rank (u+1)⟩) with
  | M => exact absurd q c.1
  | del => exact absurd q c.2
  | successor => rfl
  | zero => exact absurd (hasRankRaw_unique r (.zero q)) (lt_of_le_of_lt zero_le (lt_add_one _)).ne'
  | limit => exact absurd ⟨_,rfl⟩ (lim_nsucc (limit_rank h q r))

theorem succT_len (u : CNam) : 3 ≤ (succT u).length := by
  obtain ⟨c,⟨i,w⟩,r⟩ := succT_spec u
  have two := ((rootAt epsilon_jump i).1.reached w).valid.starts.length_le
  have : base.length = 2 := rfl
  by_contra! q
  have : (succT u).length = 2 := by omega
  unfold Raw.case at c; rw [if_pos this] at c; cases c

theorem leastT_early (u : CNam) : Early (leastT u) := by
  obtain ⟨_,⟨i,w⟩,_⟩ := succT_spec u
  exact early_drop w (succT_len u)
theorem leastT_rank (u : CNam) : HasRankRaw (leastT u) u.ord := by
  obtain ⟨c,⟨i,w⟩,r⟩ := succT_spec u
  have e : rawStep (succT u) 0 = some (succT u).dropLast := by simp [rawStep,c]
  obtain ⟨y,ry⟩ := (((rootAt epsilon_jump i).1.reached w).child e).ranked
  have := one_inj (hasRankRaw_unique r (.succ c ry))
  rw [this]; exact ry
theorem rowsC_two (u : CNam) : 2 ≤ rowsC u := (leastT_early u).1

/-- **`rowsC u` is the least number of rows** of a tape of rank `u` in the chain cones; `leastT u` attains it. -/
theorem rowsC_least (w : Reaches (family epsStep i) P) (r : HasRankRaw P u.ord) : rowsC u ≤ P.length := (leastT_early u).least (leastT_rank u) w r
/-- **Every proper prefix of a tape of a chain cone has the least number of rows.** -/
theorem rowsC_prefix (h : Early A) (r : HasRankRaw A u.ord) : rowsC u = A.length := by
  obtain ⟨i,w⟩ := h.cone
  obtain ⟨j,v⟩ := (leastT_early u).cone
  exact le_antisymm (rowsC_least w r) (h.least r v (leastT_rank u))

/-- `leastT u` is the only tape of rank `u` that is a proper prefix of a tape of a chain cone. -/
theorem leastT_unique (h : Early A) (r : HasRankRaw A u.ord) : A = leastT u := early_unique h (leastT_early u) r (leastT_rank u)

/-- **No dependence on the root**: every chain cone with a tape of rank `u` contains one with `rowsC u` rows. -/
theorem rowsC_cone (w : Reaches (family epsStep i) P) (r : HasRankRaw P u.ord) :
    ∃ A, Reaches (family epsStep i) A ∧ HasRankRaw A u.ord ∧ A.length = rowsC u := by
  obtain ⟨h,rR⟩ := rootAt epsilon_jump i
  rcases (chain_le w r).lt_or_eq with l|l
  · obtain ⟨Q,wQ,rQ⟩ := realize_of_le_rank rR (Order.add_one_le_of_lt l)
    obtain ⟨c,t,s⟩ := stopT_spec ⟨_,rQ⟩ rQ
    obtain ⟨cu,wu,ru⟩ := succT_spec u
    obtain ⟨m,a,b⟩ := cone_two ⟨i,wQ.trans t⟩ wu
    have e := stop_unique (rootAt epsilon_jump m).1 a b c (by rw [cu]; decide) s ru
    have wi : Reaches (family epsStep i) (succT u) := e ▸ wQ.trans t
    exact ⟨leastT u,wi.trans (.call ⟨0,by simp [rawStep,cu,leastT]⟩),leastT_rank u,rfl⟩
  · -- the root itself
    have ne : family epsStep i ≠ family epsStep (i+1) := fun e => by
      have a := rR
      rw [e] at a
      exact (ceiling_strict epsilon_jump (Nat.lt_succ_self i)).ne (hasRankRaw_unique a (rootAt epsilon_jump (i+1)).2)
    have ea : Early (family epsStep i) := ⟨h.valid.starts.length_le,i+1,_,.refl _,ordered (Nat.le_succ i),ne⟩
    exact ⟨_,.refl _,l ▸ rR,(rowsC_prefix ea (l ▸ rR)).symm⟩

/-- Below `ε_(ω^ω)` the number is computed from the term by `rowsT`. -/
theorem rowsC_term {t : Compose.Tm} (h : Compose.Tm.Nf t) (l : Compose.Tm.val t < powerLimit) (e : u.ord = Compose.Tm.val t) : rowsC u = rowsT t := by
  obtain ⟨P,w,p,ne⟩ := sumT_room epsilon_jump 0 h l
  have two : 2 ≤ (sumT t).length := by simp [sumT,base]
  rw [rowsC_prefix ⟨two,0,P,w,p,ne⟩ (e ▸ sumT_rank h l),sumT_len]

/-! ## The largest name with few rows -/

/-- For a proper prefix `A` of a tape `W`: the names below `W` with at most `|A|` rows lie up to `A`. -/
theorem early_max (wW : Reaches (family epsStep i) W) (rW : HasRankRaw W w) (pre : A <+: W) (ra : HasRankRaw A a) (l : v.ord < w) (h : rowsC v ≤ A.length) : v.ord ≤ a := by
  obtain ⟨j,wv⟩ := (leastT_early v).cone
  obtain ⟨m,p,q⟩ := cone_two ⟨i,wW⟩ ⟨j,wv⟩
  exact prefix_max (rootAt epsilon_jump m).1 p rW pre ra q (leastT_rank v) l h

theorem rowsC_call (h : u.kindC = .limit) (n : ℕ) : rowsC (fs u n) = (callC u h n).length := by
  obtain ⟨i,w⟩ := limC_cone h
  exact rowsC_prefix (early_call w (limC_at h).tag (callC_eq h n)) (fs_rank h n)

/-- **`u[n]` is the largest name below `u` with at most as many rows as `u[n]`.** -/
theorem rowsC_max (h : u.kindC = .limit) (n : ℕ) : IsGreatest {v | v < u ∧ rowsC v ≤ rowsC (fs u n)} (fs u n) := by
  refine ⟨⟨fs_lt (limit_iff.mp h).1 n,le_rfl⟩,fun v ⟨l,le⟩ => ?_⟩
  obtain ⟨m,hm⟩ := fs_cofinal h l
  obtain ⟨i,w⟩ := limC_cone h
  have t := (limC_at h).tag
  rw [rowsC_call h] at le
  exact le_ord.mpr (early_max (w.trans (.call ⟨_,callC_eq h (max n m)⟩)) (fs_rank h (max n m)) (calls_pre t (le_max_left n m) (callC_eq h n) (callC_eq h _)) (fs_rank h n)
    (lt_ord.mp (hm.trans_le (fs_mono u (le_max_right n m)))) le)

/-- **For every number `k`**: the largest name below the limit `u` with at most `k` rows is the rank of the first `k` rows of any call with at least `k` rows. -/
theorem rowsC_cut (h : u.kindC = .limit) (two : 2 ≤ k) (hk : k ≤ (callC u h n).length) (r : HasRankRaw ((callC u h n).take k) v.ord) :
    IsGreatest {v | v < u ∧ rowsC v ≤ k} v := by
  obtain ⟨i,w⟩ := limC_cone h
  have t := (limC_at h).tag
  have E := early_call w t (callC_eq h n)
  have len : ((callC u h n).take k).length = k := by rw [List.length_take]; omega
  have hn := ((rootAt epsilon_jump i).1.reached w).child (callC_eq h n)
  refine ⟨⟨lt_ord.mpr (((prefix_lt hn (fs_rank h n) r (List.take_prefix _ _) (by omega)).1).trans_lt (lt_ord.mp (fs_lt (limit_iff.mp h).1 n))),?_⟩,fun x ⟨l,le⟩ => ?_⟩
  · have := rowsC_least (w.trans ((Reaches.call ⟨_,callC_eq h n⟩).trans (reach_pre hn (List.take_prefix k _) (by omega)))) r
    omega
  · obtain ⟨m,hm⟩ := fs_cofinal h l
    exact le_ord.mpr (early_max (w.trans (.call ⟨_,callC_eq h (max n m)⟩)) (fs_rank h (max n m))
      ((List.take_prefix _ _).trans (calls_pre t (le_max_left n m) (callC_eq h n) (callC_eq h _))) r
      (lt_ord.mp (hm.trans_le (fs_mono u (le_max_right n m)))) (by omega))

/-! ## The rows of the sequence -/

/-- **`rowsC u[n]` exactly**: `W` the limit tape of `u`, `z` the reference of its last row. -/
theorem rowsC_fs (h : u.kindC = .limit) : ∃ z, 3 ≤ z ∧ z < (limC u h).length ∧ (limC u h).getLast? = some ([0,1,2,z,(limC u h).length,(limC u h).length+1],3) ∧
    ∀ n, rowsC (fs u n)+1 = z+2^(n+1)*((limC u h).length-z) := by
  obtain ⟨i,w⟩ := limC_cone h
  obtain ⟨z,a,b,c,d⟩ := call_exact w (limC_at h).tag
  exact ⟨z,a,b,c,fun n => by rw [rowsC_call h]; exact d n _ (callC_eq h n)⟩

/-- **At least `2^(n+1)+2` rows.** -/
theorem fs_low (h : u.kindC = .limit) (n : ℕ) : 2^(n+1)+2 ≤ rowsC (fs u n) := by
  obtain ⟨z,a,b,_,d⟩ := rowsC_fs h
  have := d n
  have q : 2^(n+1)*1 ≤ 2^(n+1)*((limC u h).length-z) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **From above by the rows of `u`**: the limit tape has at most `N+N²` rows, `N = rowsC u`. -/
theorem fs_high (h : u.kindC = .limit) (n : ℕ) :
    rowsC u ≤ (limC u h).length ∧ (limC u h).length ≤ rowsC u+rowsC u*rowsC u ∧ rowsC (fs u n)+2 ≤ 2^(n+1)*((limC u h).length+1) := by
  obtain ⟨i,w⟩ := limC_cone h
  have t := limC_at h
  refine ⟨rowsC_least w t.rank,?_,by rw [rowsC_call h]; exact call_rows t.tag (callC_eq h n)⟩
  obtain ⟨j,wv⟩ := (leastT_early u).cone
  have r := leastT_rank u
  obtain ⟨c,g,s⟩ := stopT_spec ⟨_,r⟩ r
  obtain ⟨m,p,q⟩ := cone_two ⟨i,w⟩ ⟨j,wv.trans g⟩
  rw [stop_unique (rootAt epsilon_jump m).1 p q (by rw [t.tag]; decide) c t.rank s]
  exact (stretch_chain wv ⟨_,r⟩).2
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.rowsC_cone
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.rowsC_max
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.rowsC_cut
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_high

import LogicUnity.CrossRepo.RoadCrossRootIncOmega

/-!
# CROSS-ROOT: exact rank of `mstar` and `base ++ copies 3 mrows k`

Resolves item #7 of `lanes/main/BLOCKED-OPUS56.md` (`mstar = omegaPointer mrows`, an ω-pointer
over the stable non-isolated body `mrows` of rank 3).

Main results (all Lean-checked, standard axioms only):
* `copiesAt_rankNoDel`: for any `GoodBase U b` and any `k : ℕ`, appending `k` copies of `mrows`
  shifted to anchor `b` adds exactly `3 * (2 ^ k - 1)` to the rank and introduces no deletions
  in the cone.
* `mrows_copies_rank`: for every `k : ℕ`, `base ++ RawTransientClosure.copies 3 mrows k` has
  exact rank `3 * (2 ^ k - 1)` and no deletion in its cone (matching `3, 9, 21, 45, 93, ...`).
* `mstar_rank`: `HasRankRaw mstar ω`.
* `mstar_no_del` and `mstar_root`: `mstar` is a deletion-free `Root` tape of exact rank `ω`
  whose body is not `Isolated`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootMstar

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Product RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## Section 1: `NoComp` and `M = copied` -/

/-- At row `i`, if the row is suitable for completion, the completion chain terminates in one step
so `fullcomp` inserts nothing (`T = []`). -/
def NoCompAt (p : Pat) (i : ℕ) : Prop :=
  suitable (p.getD i ([], 0)).1 = true →
    let r := p.getD i ([], 0)
    let x := r.1.getD r.2 0
    x - 1 < p.length ∧ fromEnd (p.getD (x - 1) ([], 0)).1 3 ≤ r.1.getD (r.2 - 1) 0

/-- Every suitable row of `p` has empty completion list. -/
def NoComp (p : Pat) : Prop :=
  ∀ i < p.length, NoCompAt p i

theorem chainXs_stop (p : Pat) (lo x : ℕ)
    (h : fromEnd (p.getD (x - 1) ([], 0)).1 3 ≤ lo) :
    ((chainXs p lo x x).drop 1).dropLast = [] := by
  cases x with
  | zero => simp [chainXs]
  | succ y =>
    simp only [chainXs]
    split_ifs with hlt
    · have hz : chainXs p lo y (fromEnd (p.getD y ([], 0)).1 3) =
          [fromEnd (p.getD y ([], 0)).1 3] := by
        cases y with
        | zero => rfl
        | succ f =>
          simp only [chainXs]
          split_ifs with hlt2
          · exfalso; exact Nat.not_lt.mpr h hlt2
          · rfl
      rw [Nat.add_sub_cancel, hz]
      rfl
    · rfl

theorem fullcomp_eq_self (p : Pat) (k : ℕ) (hk : k < p.length)
    (hsuit : suitable (p.getD k ([], 0)).1 = true) (hnc : NoCompAt p k) :
    fullcomp p (k + 1) = p := by
  have ⟨_, hle⟩ := hnc hsuit
  unfold fullcomp
  have hget : p[k]? = some (p.getD k ([], 0)) := by
    rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]
  simp only [Nat.add_sub_cancel, hget]
  have hT := chainXs_stop p ((p.getD k ([], 0)).1.getD ((p.getD k ([], 0)).2 - 1) 0)
    ((p.getD k ([], 0)).1.getD (p.getD k ([], 0)).2 0) hle
  rw [hT]
  simp [comp]

theorem foldl_fullcomp_eq_self (q : Pat) (hnc : NoComp q) :
    ∀ ks : List ℕ, (∀ k ∈ ks, k < q.length ∧ suitable (q.getD k ([], 0)).1 = true) →
      ks.foldl (fun acc k => fullcomp acc (k + 1)) q = q
  | [], _ => rfl
  | k :: ks, hk => by
    simp only [List.foldl_cons]
    have ⟨hkl, hks⟩ := hk k (List.mem_cons_self ..)
    rw [fullcomp_eq_self q k hkl hks (hnc k hkl)]
    exact foldl_fullcomp_eq_self q hnc ks (fun j hj => hk j (List.mem_cons_of_mem _ hj))

theorem M_eq_copied {p q : Pat} (hc : copied p = some q) (hnc : NoComp q) :
    M p = some q := by
  unfold M
  rw [hc]
  simp only [Option.map_some, Option.some.injEq]
  apply foldl_fullcomp_eq_self q hnc
  intro k hk
  simp only [List.mem_filter, List.mem_reverse, List.mem_range] at hk
  exact hk

theorem getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hi (by simp)),
      List.getD_eq_getElem _ _ hi,
      List.getElem_append_left hi]

theorem getD_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α)
    (hi₁ : l₁.length ≤ i) (hi₂ : i < (l₁ ++ l₂).length) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  have hsub : i - l₁.length < l₂.length := by
    rw [List.length_append] at hi₂; omega
  rw [List.getD_eq_getElem _ _ hi₂, List.getD_eq_getElem _ _ hsub,
      List.getElem_append_right hi₁]

theorem noComp_append {U W : Pat} (hU : NoComp U)
    (hW : ∀ i, U.length ≤ i → i < (U ++ W).length → NoCompAt (U ++ W) i) :
    NoComp (U ++ W) := by
  intro i hi
  by_cases hlt : i < U.length
  · intro hsuit
    rw [getD_append_left U W i _ hlt] at hsuit ⊢
    have ⟨hx, hle⟩ := hU i hlt hsuit
    refine ⟨Nat.lt_of_lt_of_le hx (by simp), ?_⟩
    rw [getD_append_left U W _ _ hx]
    exact hle
  · exact hW i (Nat.le_of_not_lt hlt) hi

/-! ## Section 2: Row constructors, `copiesAt`, `AnchorChain`, and `GoodBase` -/

def leafRow (b x : ℕ) : Row × ℕ := ([b, b + 1, b + 2, x, x + 1], 2)
def capRow (b : ℕ) : Row × ℕ := ([b, b + 1, b + 2, b + 3], 1)
def closeRow (b s : ℕ) : Row × ℕ := ([b, b + 1, b + 2, s, s + 1, s + 2, s + 3], 3)
def mBlock (b s : ℕ) : Pat := [leafRow b s, leafRow b (s + 1), closeRow b s]

def copiesAt (b : ℕ) : ℕ → Pat
  | 0 => []
  | k + 1 => copiesAt b k ++ mBlock b (b + 3 + 3 * k)

theorem copiesAt_length (b k : ℕ) : (copiesAt b k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [copiesAt, mBlock, ih]; omega

theorem copiesAt_zero_eq (k : ℕ) : copiesAt 0 k = RawTransientClosure.copies 3 mrows k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copiesAt, RawTransientClosure.copies, ih]
    congr 1
    simp [mBlock, leafRow, closeRow, mrows, nodeRow, mapRow, sh]
    omega

/-! ### `ap` evaluations -/

theorem apEntry_closeRow {b s x : ℕ} (hbs : b + 2 < s) (hlo : b ≤ x) (hhi : x ≤ s) :
    apEntry (closeRow b s).1 3 x = some (x + (s - b)) := by
  unfold apEntry closeRow fromEnd
  simp only [List.length_cons, List.length_nil, List.headD_cons]
  have h1 : ¬ (s < x) := Nat.not_lt.mpr hhi
  have h2 : ¬ (x < b) := Nat.not_lt.mpr hlo
  simp only [List.getD_cons_zero, List.getD_cons_succ, h1, h2, ↓reduceIte]
  by_cases h3 : x < b + 2
  · simp only [h3, ↓reduceIte]
    have hcases : x = b ∨ x = b + 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [List.mem_cons, true_or, ↓reduceIte, List.idxOf_cons_self,
        List.getD_cons_zero, Option.some.injEq]
      omega
    · have hne : (b == b + 1) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      simp only [List.mem_cons, true_or, or_true, ↓reduceIte, List.idxOf_cons, hne,
        beq_self_eq_true, cond_false, cond_true, List.getD_cons_succ, List.getD_cons_zero,
        Option.some.injEq]
      omega
  · simp only [h3, ↓reduceIte, Option.some.injEq]
    omega

theorem optMap_some_of_forall {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → optMap f l = some (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [optMap, h x (List.mem_cons_self ..),
      optMap_some_of_forall xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.map_cons]

theorem ap_closeRow_of_bounds {b s : ℕ} (hbs : b + 2 < s) (r : Row)
    (hb : ∀ x ∈ r, b ≤ x ∧ x ≤ s) :
    ap r (closeRow b s).1 3 = some (r.map (· + (s - b))) := by
  unfold ap
  have hcond : ¬ ((closeRow b s).1.length < 3 + 2 ∨ fromEnd (closeRow b s).1 (3 + 2) = 0) := by
    simp [closeRow, fromEnd]
  simp only [hcond, ↓reduceIte]
  exact optMap_some_of_forall r (fun x hx => apEntry_closeRow hbs (hb x hx).1 (hb x hx).2)

theorem copiesAt_bounds (b k : ℕ) :
    ∀ r ∈ copiesAt b k, ∀ x ∈ r.1, b ≤ x ∧ x ≤ b + 3 + 3 * k := by
  induction k with
  | zero => intro r hr; cases hr
  | succ k ih =>
    intro r hr x hx
    simp only [copiesAt, List.mem_append] at hr
    rcases hr with hr | hr
    · have ⟨h1, h2⟩ := ih r hr x hx
      exact ⟨h1, by omega⟩
    · simp only [mBlock, leafRow, closeRow, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)

theorem copiesAt_shift (b s k : ℕ) (hbs : b ≤ s) :
    (copiesAt b k).map (fun r => (r.1.map (· + (s - b)), r.2)) = copiesAt s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [copiesAt, List.map_append, ih]
    congr 1
    simp only [mBlock, leafRow, closeRow, List.map_cons, List.map_nil, Prod.mk.injEq,
      List.cons.injEq, and_true]
    omega

theorem ap_leafRow_capRow {b s : ℕ} (hbs : b + 2 < s) :
    ap (leafRow b (s + 1)).1 (capRow s).1 1 = some (leafRow b (s + 2)).1 := by
  unfold ap leafRow capRow fromEnd
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
    List.getD_cons_zero, List.getD_cons_succ]
  have hcond : ¬ (4 < 3 ∨ s + 1 = 0) := by omega
  simp only [hcond, ↓reduceIte]
  simp only [optMap, apEntry, fromEnd, List.length_cons, List.length_nil, List.headD_cons,
    Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]
  have h1 : ¬ (s + 2 < b) := by omega
  have h2 : b < s := by omega
  have h3 : ¬ (s + 2 < b + 1) := by omega
  have h4 : b + 1 < s := by omega
  have h5 : ¬ (s + 2 < b + 2) := by omega
  have h6 : b + 2 < s := by omega
  have h7 : ¬ (s + 2 < s + 1) := by omega
  have h8 : ¬ (s + 1 < s) := by omega
  have h9 : ¬ (s + 1 < s + 1) := by omega
  have h10 : ¬ (s + 2 < s + 2) := by omega
  have h11 : ¬ (s + 2 < s) := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte,
    Option.some.injEq, List.cons.injEq, and_true, true_and]
  omega

theorem ap_leafRow_leafRow {b' b x : ℕ} (hb : b' + 2 < b) (_ : b + 2 < x) :
    ap (leafRow b' (b + 1)).1 (leafRow b x).1 2 = some (leafRow b' x).1 := by
  unfold ap leafRow fromEnd
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
    List.getD_cons_zero, List.getD_cons_succ]
  have hcond : ¬ (5 < 4 ∨ b + 1 = 0) := by omega
  simp only [hcond, ↓reduceIte]
  simp only [optMap, apEntry, fromEnd, List.length_cons, List.length_nil, List.headD_cons,
    Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]
  have h1 : ¬ (b + 2 < b') := by omega
  have h2 : b' < b := by omega
  have h3 : ¬ (b + 2 < b' + 1) := by omega
  have h4 : b' + 1 < b := by omega
  have h5 : ¬ (b + 2 < b' + 2) := by omega
  have h6 : b' + 2 < b := by omega
  have h7 : ¬ (b + 2 < b + 1) := by omega
  have h8 : ¬ (b + 1 < b) := by omega
  have h9 : ¬ (b + 1 < b + 1) := by omega
  have h10 : ¬ (b + 2 < b + 2) := by omega
  have h11 : ¬ (b + 2 < b) := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte,
    Option.some.injEq, List.cons.injEq, and_true, true_and]
  omega

theorem ap_row0_leafRow0 {x : ℕ} (_ : 2 < x) :
    ap [0, 1, 2] (leafRow 0 x).1 2 = some [2, x, x + 1] := by
  unfold ap leafRow fromEnd
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
    List.getD_cons_zero, List.getD_cons_succ]
  have hcond : ¬ (5 < 4 ∨ 1 = 0) := by omega
  simp only [hcond, ↓reduceIte]
  simp only [optMap, apEntry, fromEnd, List.length_cons, List.length_nil, List.headD_cons,
    Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ,
    List.mem_cons, List.idxOf_cons_self, true_or, ↓reduceIte]
  have h1 : ¬ (2 < 0) := by omega
  have h2 : ¬ (0 < 0) := by omega
  have h3 : 0 < 1 := by omega
  have h4 : ¬ (2 < 1) := by omega
  have h5 : ¬ (1 < 0) := by omega
  have h6 : ¬ (1 < 1) := by omega
  have h7 : ¬ (2 < 2) := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte,
    Option.some.injEq, List.cons.injEq, and_true, true_and]
  omega

/-! ### `AnchorChain` and `GoodBase` -/

inductive AnchorChain (U : Pat) : ℕ → Prop
  | zero :
      U[0]? = some ([0, 1, 2], 1) →
      U[1]? = some (capRow 0) →
      AnchorChain U 0
  | step {b' b : ℕ} : b' + 2 < b →
      U[b]? = some (leafRow b' (b + 1)) →
      U[b + 1]? = some (capRow b) →
      AnchorChain U b' → AnchorChain U b

theorem AnchorChain.append {U W : Pat} {b : ℕ} (h : AnchorChain U b) :
    AnchorChain (U ++ W) b := by
  induction h with
  | zero h0 h1 =>
    have l0 : 0 < U.length := by
      by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h0
    have l1 : 1 < U.length := by
      by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h1
    exact .zero (by rw [List.getElem?_append_left l0]; exact h0)
                (by rw [List.getElem?_append_left l1]; exact h1)
  | @step b' b hlt hb hbp _ ih =>
    have lb : b < U.length := by
      by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hb
    have lbp : b + 1 < U.length := by
      by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hbp
    exact .step hlt (by rw [List.getElem?_append_left lb]; exact hb)
                    (by rw [List.getElem?_append_left lbp]; exact hbp) ih

theorem AnchorChain.cap {U : Pat} {b : ℕ} (h : AnchorChain U b) :
    U[b + 1]? = some (capRow b) := by
  cases h with
  | zero _ h1 => exact h1
  | step _ _ hbp _ => exact hbp

theorem AnchorChain.cap_lt {U : Pat} {b : ℕ} (h : AnchorChain U b) : b + 1 < U.length := by
  have hc := h.cap
  by_contra hge
  simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc

structure GoodBase (U : Pat) (b : ℕ) : Prop where
  len : U.length = b + 2
  nocomp : NoComp U
  anchors : AnchorChain U b

theorem goodBase_base : GoodBase base 0 := by
  refine ⟨rfl, ?_, .zero rfl rfl⟩
  intro i hi hsuit
  have : i = 0 ∨ i = 1 := by simp [base] at hi; omega
  rcases this with rfl | rfl <;> simp [base, suitable] at hsuit

theorem noComp_append_leafRow {V : Pat} {b x : ℕ} (hnc : NoComp V) (ha : AnchorChain V b) :
    NoComp (V ++ [leafRow b x]) := by
  apply noComp_append hnc
  intro i hi₁ hi₂ _
  have hi : i = V.length := by simp at hi₂; omega
  subst hi
  have hcur : (V ++ [leafRow b x]).getD V.length ([], 0) = leafRow b x := by
    rw [getD_append_right V [leafRow b x] V.length _ le_rfl (by simp)]
    simp
  have hlt := ha.cap_lt
  have hcap := ha.cap
  have hget : (V ++ [leafRow b x]).getD (b + 1) ([], 0) = capRow b := by
    rw [getD_append_left V _ (b + 1) _ hlt, List.getD_eq_getElem _ _ hlt]
    rw [List.getElem?_eq_getElem hlt] at hcap
    exact Option.some.inj hcap
  dsimp only
  rw [hcur]
  have hxval : (leafRow b x).1.getD (leafRow b x).2 0 = b + 2 := rfl
  have hlo : (leafRow b x).1.getD ((leafRow b x).2 - 1) 0 = b + 1 := rfl
  rw [hxval, hlo, show b + 2 - 1 = b + 1 by omega]
  refine ⟨by simp; omega, ?_⟩
  rw [hget]
  simp [capRow, fromEnd]

theorem noComp_copiesAt {U : Pat} {b : ℕ} (hU : GoodBase U b) (k : ℕ) :
    NoComp (U ++ copiesAt b k) := by
  induction k with
  | zero => simpa [copiesAt] using hU.nocomp
  | succ k ih =>
    rw [copiesAt, ← List.append_assoc]
    apply noComp_append ih
    intro i hi₁ hi₂ _
    set P := U ++ copiesAt b k
    set s := b + 3 + 3 * k
    have hPlen : P.length = s - 1 := by
      simp [P, s, hU.len, copiesAt_length]
    have hrel : i - P.length = 0 ∨ i - P.length = 1 ∨ i - P.length = 2 := by
      simp [mBlock] at hi₂; omega
    have hcur_eq : (P ++ mBlock b s).getD i ([], 0) = (mBlock b s).getD (i - P.length) ([], 0) :=
      getD_append_right P (mBlock b s) i _ hi₁ hi₂
    dsimp only
    rw [hcur_eq]
    rcases hrel with h0 | h1 | h2
    · rw [h0]
      have hrow : (mBlock b s).getD 0 ([], 0) = leafRow b s := rfl
      rw [hrow]
      have hxval : (leafRow b s).1.getD (leafRow b s).2 0 = b + 2 := rfl
      have hlo : (leafRow b s).1.getD ((leafRow b s).2 - 1) 0 = b + 1 := rfl
      rw [hxval, hlo, show b + 2 - 1 = b + 1 by omega]
      have hlt : b + 1 < U.length := by rw [hU.len]; omega
      have hcap := hU.anchors.cap
      have hget : (P ++ mBlock b s).getD (b + 1) ([], 0) = capRow b := by
        rw [getD_append_left P _ (b + 1) _ (by simp [P]; omega),
            getD_append_left U _ (b + 1) _ hlt, List.getD_eq_getElem _ _ hlt]
        rw [List.getElem?_eq_getElem hlt] at hcap
        exact Option.some.inj hcap
      refine ⟨by simp [P, hU.len]; omega, ?_⟩
      rw [hget]; simp [capRow, fromEnd]
    · rw [h1]
      have hrow : (mBlock b s).getD 1 ([], 0) = leafRow b (s + 1) := rfl
      rw [hrow]
      have hxval : (leafRow b (s + 1)).1.getD (leafRow b (s + 1)).2 0 = b + 2 := rfl
      have hlo : (leafRow b (s + 1)).1.getD ((leafRow b (s + 1)).2 - 1) 0 = b + 1 := rfl
      rw [hxval, hlo, show b + 2 - 1 = b + 1 by omega]
      have hlt : b + 1 < U.length := by rw [hU.len]; omega
      have hcap := hU.anchors.cap
      have hget : (P ++ mBlock b s).getD (b + 1) ([], 0) = capRow b := by
        rw [getD_append_left P _ (b + 1) _ (by simp [P]; omega),
            getD_append_left U _ (b + 1) _ hlt, List.getD_eq_getElem _ _ hlt]
        rw [List.getElem?_eq_getElem hlt] at hcap
        exact Option.some.inj hcap
      refine ⟨by simp [P, hU.len]; omega, ?_⟩
      rw [hget]; simp [capRow, fromEnd]
    · rw [h2]
      have hrow : (mBlock b s).getD 2 ([], 0) = closeRow b s := rfl
      rw [hrow]
      have hxval : (closeRow b s).1.getD (closeRow b s).2 0 = s := rfl
      have hlo : (closeRow b s).1.getD ((closeRow b s).2 - 1) 0 = b + 2 := rfl
      rw [hxval, hlo]
      have hget : (P ++ mBlock b s).getD (s - 1) ([], 0) = leafRow b s := by
        rw [← hPlen, getD_append_right P (mBlock b s) P.length _ le_rfl (by simp [mBlock])]
        simp [mBlock]
      refine ⟨by simp [hPlen, mBlock], ?_⟩
      rw [hget]; simp [leafRow, fromEnd]

/-! ## Section 3: Reduction lemmas and exact rank induction -/

/-- Exact rank `α` together with no deletion anywhere in the cone. -/
def RankNoDel (P : Pat) (α : O) : Prop :=
  HasRankRaw P α ∧ ∀ Q, Reaches P Q → Raw.case Q ≠ .del

theorem RankNoDel.succ {P : Pat} {α : O} (hc : Raw.case P = .successor)
    (h : RankNoDel P.dropLast α) : RankNoDel P (α + 1) := by
  refine ⟨.succ hc h.1, fun Q rq => ?_⟩
  rcases reaches_head rq with rfl | ⟨i, P', st, rq'⟩
  · rw [hc]; decide
  · simp only [rawStep, hc] at st
    split_ifs at st
    obtain rfl := Option.some.inj st
    exact h.2 Q rq'

theorem RankNoDel.trans {P Q : Pat} {α : O} (hc : Raw.case P = .M) (hm : M P = some Q)
    (h : RankNoDel Q α) : RankNoDel P α := by
  refine ⟨.trans hc hm h.1, fun R rq => ?_⟩
  rcases reaches_head rq with rfl | ⟨i, P', st, rq'⟩
  · rw [hc]; decide
  · simp only [rawStep, hc] at st
    split_ifs at st
    rw [hm] at st
    obtain rfl := Option.some.inj st
    exact h.2 R rq'

theorem drop_take_one {α : Type*} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) :
    (l.drop i).take 1 = [a] := by
  have hi : i < l.length := by
    by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  rw [List.getElem?_eq_getElem hi] at h
  obtain rfl := Option.some.inj h
  rw [List.drop_eq_getElem_cons hi]
  rfl

theorem copied_append_leafRow_zero {V : Pat} {x : ℕ} (hVlen : 2 ≤ V.length)
    (h0 : V[0]? = some ([0, 1, 2], 1)) (hx : 2 < x) :
    copied (V ++ [leafRow 0 x]) = some (V ++ [([2, x, x + 1], 1)]) := by
  unfold copied copiedWith
  have hlen : (V ++ [leafRow 0 x]).length ≠ 2 := by simp; omega
  simp only [hlen, ↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton]
  dsimp only [leafRow]
  have hcond : ¬ (([0, 1, 2, x, x + 1] : Row).length < 2 + 2 ∨ fromEnd [0, 1, 2, x, x + 1] (2 + 2) < 1) := by
    simp [fromEnd]
  simp only [hcond, ↓reduceIte]
  have hfe1 : fromEnd [0, 1, 2, x, x + 1] (2 + 2) = 1 := by simp [fromEnd]
  have hfe2 : fromEnd [0, 1, 2, x, x + 1] (2 + 1) = 2 := by simp [fromEnd]
  rw [hfe1, hfe2]
  have h0' : (V ++ [([0, 1, 2, x, x + 1], 2)])[0]? = some ([0, 1, 2], 1) := by
    rw [List.getElem?_append_left (by omega)]; exact h0
  rw [show 1 - 1 = 0 by rfl, show 2 - 1 = 1 by rfl, drop_take_one h0']
  simp only [optMap]
  rw [show ap [0, 1, 2] [0, 1, 2, x, x + 1] 2 = some [2, x, x + 1] from ap_row0_leafRow0 hx]
  simp

theorem copied_append_leafRow_step {V : Pat} {b' b x : ℕ} (hVlen : 2 ≤ V.length)
    (hbb : b' + 2 < b) (hb : V[b]? = some (leafRow b' (b + 1))) (hx : b + 2 < x) :
    copied (V ++ [leafRow b x]) = some (V ++ [leafRow b' x]) := by
  unfold copied copiedWith
  have hlen : (V ++ [leafRow b x]).length ≠ 2 := by simp; omega
  simp only [hlen, ↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton]
  dsimp only [leafRow]
  have hcond : ¬ (([b, b + 1, b + 2, x, x + 1] : Row).length < 2 + 2 ∨
      fromEnd [b, b + 1, b + 2, x, x + 1] (2 + 2) < 1) := by
    simp [fromEnd]
  simp only [hcond, ↓reduceIte]
  have hfe1 : fromEnd [b, b + 1, b + 2, x, x + 1] (2 + 2) = b + 1 := by simp [fromEnd]
  have hfe2 : fromEnd [b, b + 1, b + 2, x, x + 1] (2 + 1) = b + 2 := by simp [fromEnd]
  rw [hfe1, hfe2]
  have hblt : b < V.length := by
    by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb
  have hb' : (V ++ [([b, b + 1, b + 2, x, x + 1], 2)])[b]? = some (leafRow b' (b + 1)) := by
    rw [List.getElem?_append_left hblt]; exact hb
  rw [Nat.add_sub_cancel, show b + 2 - (b + 1) = 1 by omega, drop_take_one hb']
  simp only [optMap]
  rw [show ap (leafRow b' (b + 1)).1 [b, b + 1, b + 2, x, x + 1] 2 = some [b', b' + 1, b' + 2, x, x + 1]
    from ap_leafRow_leafRow hbb hx]
  simp [leafRow]

/-- Peeling any `leafRow b x` (`b + 2 < x`) over a tape `V` with `AnchorChain V b` and `NoComp V`
adds `1` to the rank and introduces no deletions. -/
theorem peel_leafRow {V : Pat} {b x : ℕ} {α : O}
    (hVlen : 2 ≤ V.length) (hnc : NoComp V) (ha : AnchorChain V b) (hx : b + 2 < x)
    (hr : RankNoDel V α) : RankNoDel (V ++ [leafRow b x]) (α + 1) := by
  induction ha with
  | zero h0 _ =>
    have hcop := copied_append_leafRow_zero hVlen h0 hx
    have hcase : Raw.case (V ++ [leafRow 0 x]) = .successor := by
      unfold Raw.case kind
      have hlen : (V ++ [leafRow 0 x]).length ≠ 2 := by simp; omega
      rw [hcop]
      simp only [hlen, ↓reduceIte, reduceCtorEq, List.getLast?_append_of_ne_nil _
        (List.cons_ne_nil _ _), List.getLast?_singleton]
      simp [leafRow]
    exact RankNoDel.succ hcase (by simpa using hr)
  | @step b' b hbb hb _ ha' ih =>
    have hcop := copied_append_leafRow_step hVlen hbb hb hx
    have hnc' : NoComp (V ++ [leafRow b' x]) := noComp_append_leafRow hnc ha'
    have hm : M (V ++ [leafRow b x]) = some (V ++ [leafRow b' x]) := M_eq_copied hcop hnc'
    have hcase : Raw.case (V ++ [leafRow b x]) = .M := by
      unfold Raw.case kind
      have hlen : (V ++ [leafRow b x]).length ≠ 2 := by simp; omega
      have hb0 : b ≠ 0 := by omega
      rw [hcop]
      simp only [hlen, ↓reduceIte, reduceCtorEq, List.getLast?_append_of_ne_nil _
        (List.cons_ne_nil _ _), List.getLast?_singleton]
      simp [leafRow, hb0]
    exact RankNoDel.trans hcase hm (ih (by omega))

/-- Peeling `[leafRow b s, leafRow b (s + 1), capRow s]` over `U ++ copiesAt b k` adds `3` to the
rank and introduces no deletions. -/
theorem peel_capRow {U : Pat} {b k : ℕ} {α : O} (hU : GoodBase U b)
    (hr : RankNoDel (U ++ copiesAt b k) α) :
    let s := b + 3 + 3 * k
    RankNoDel (U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1), capRow s]) (α + 3) := by
  intro s
  set U0 := U ++ copiesAt b k
  set U1 := U0 ++ [leafRow b s]
  set U2 := U1 ++ [leafRow b (s + 1)]
  set U' := U2 ++ [capRow s]
  have hU0len : U0.length = s - 1 := by simp [U0, s, hU.len, copiesAt_length]
  have hU0len2 : 2 ≤ U0.length := by simp [U0, hU.len]; omega
  have hU0nc : NoComp U0 := noComp_copiesAt hU k
  have hU0a : AnchorChain U0 b := hU.anchors.append
  have hr1 : RankNoDel U1 (α + 1) := peel_leafRow hU0len2 hU0nc hU0a (by omega) hr
  have hU1len2 : 2 ≤ U1.length := by simp [U1]; omega
  have hU1nc : NoComp U1 := noComp_append_leafRow hU0nc hU0a
  have hU1a : AnchorChain U1 b := hU0a.append
  have hr2 : RankNoDel U2 (α + 1 + 1) := peel_leafRow hU1len2 hU1nc hU1a (by omega) hr1
  have hU2len2 : 2 ≤ U2.length := by simp [U2]; omega
  have hU2nc : NoComp U2 := noComp_append_leafRow hU1nc hU1a
  have hU2a : AnchorChain U2 b := hU1a.append
  have hr3 : RankNoDel (U2 ++ [leafRow b (s + 2)]) (α + 1 + 1 + 1) :=
    peel_leafRow hU2len2 hU2nc hU2a (by omega) hr2
  have hcop : copied U' = some (U2 ++ [leafRow b (s + 2)]) := by
    unfold copied copiedWith
    have hlen : U'.length ≠ 2 := by simp [U', U2, U1, hU0len]
    simp only [U', hlen, ↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton]
    dsimp only [capRow]
    have hcond : ¬ (([s, s + 1, s + 2, s + 3] : Row).length < 1 + 2 ∨
        fromEnd [s, s + 1, s + 2, s + 3] (1 + 2) < 1) := by
      simp [fromEnd]
    simp only [hcond, ↓reduceIte]
    have hfe1 : fromEnd [s, s + 1, s + 2, s + 3] (1 + 2) = s + 1 := by simp [fromEnd]
    have hfe2 : fromEnd [s, s + 1, s + 2, s + 3] (1 + 1) = s + 2 := by simp [fromEnd]
    rw [hfe1, hfe2]
    have hsget : (U2 ++ [([s, s + 1, s + 2, s + 3], 1)])[s]? = some (leafRow b (s + 1)) := by
      have hU1len : U1.length = s := by simp [U1, hU0len]; omega
      rw [List.getElem?_append_left (by simp [U2, hU1len])]
      rw [show U2 = U1 ++ [leafRow b (s + 1)] from rfl,
          List.getElem?_append_right (by omega), hU1len, Nat.sub_self]
      rfl
    rw [Nat.add_sub_cancel, show s + 2 - (s + 1) = 1 by omega, drop_take_one hsget]
    simp only [optMap]
    rw [show ap (leafRow b (s + 1)).1 [s, s + 1, s + 2, s + 3] 1 = some (leafRow b (s + 2)).1
      from ap_leafRow_capRow (b := b) (s := s) (by omega)]
    simp [leafRow]
  have hm : M U' = some (U2 ++ [leafRow b (s + 2)]) :=
    M_eq_copied hcop (noComp_append_leafRow hU2nc hU2a)
  have hcase : Raw.case U' = .M := by
    unfold Raw.case kind
    have hlen : U'.length ≠ 2 := by simp [U', U2, U1, hU0len]
    rw [hcop]
    simp only [hlen, ↓reduceIte, reduceCtorEq]
    simp only [U', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton]
    simp [capRow]
  have heq : U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1), capRow s] = U' := by
    simp [U', U2, U1, U0, List.append_assoc]
  have h3 : (α + 1 + 1 + 1 : O) = α + 3 := by
    rw [add_assoc, add_assoc]
    norm_cast
  rw [heq, ← h3]
  exact RankNoDel.trans hcase hm hr3

theorem goodBase_next {U : Pat} {b k : ℕ} (hU : GoodBase U b) :
    let s := b + 3 + 3 * k
    GoodBase (U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1), capRow s]) s := by
  intro s
  set U0 := U ++ copiesAt b k
  set U1 := U0 ++ [leafRow b s]
  set U2 := U1 ++ [leafRow b (s + 1)]
  set U' := U2 ++ [capRow s]
  have heq : U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1), capRow s] = U' := by
    simp [U', U2, U1, U0, List.append_assoc]
  rw [heq]
  have hU0len : U0.length = s - 1 := by simp [U0, s, hU.len, copiesAt_length]
  have hU1len : U1.length = s := by simp [U1, hU0len]; omega
  have hU2len : U2.length = s + 1 := by simp [U2, hU1len]
  have hU0nc : NoComp U0 := noComp_copiesAt hU k
  have hU0a : AnchorChain U0 b := hU.anchors.append
  have hU1nc : NoComp U1 := noComp_append_leafRow hU0nc hU0a
  have hU1a : AnchorChain U1 b := hU0a.append
  have hU2nc : NoComp U2 := noComp_append_leafRow hU1nc hU1a
  have hU2a : AnchorChain U2 b := hU1a.append
  refine ⟨by simp [U', hU2len], ?_, ?_⟩
  · apply noComp_append hU2nc
    intro i hi₁ hi₂ hsuit
    have hi : i = U2.length := by simp at hi₂; omega
    subst hi
    rw [getD_append_right U2 [capRow s] U2.length _ le_rfl (by simp)] at hsuit
    simp [capRow, suitable] at hsuit
  · refine .step (by omega) ?_ ?_ hU2a.append
    · rw [List.getElem?_append_left (by omega)]
      rw [show U2 = U1 ++ [leafRow b (s + 1)] from rfl,
          List.getElem?_append_right (by omega), hU1len, Nat.sub_self]
      rfl
    · rw [List.getElem?_append_right (by omega), hU2len, Nat.sub_self]
      rfl

theorem copied_copiesAt_succ {U : Pat} {b k : ℕ} (hU : GoodBase U b) :
    let s := b + 3 + 3 * k
    copied (U ++ copiesAt b (k + 1)) =
      some (U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1), capRow s] ++ copiesAt s k) := by
  intro s
  set P := U ++ copiesAt b (k + 1)
  have hPeq : P = (U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1)]) ++ [closeRow b s] := by
    simp [P, copiesAt, mBlock, s, List.append_assoc]
  unfold copied copiedWith
  rw [hPeq]
  have hlen' : ((U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1)]) ++ [closeRow b s]).length ≠ 2 := by
    simp [hU.len, copiesAt_length]; omega
  simp only [hlen', ↓reduceIte, List.getLast?_append_of_ne_nil _
    (List.cons_ne_nil _ _), List.getLast?_singleton]
  dsimp only [closeRow]
  have hcond : ¬ (([b, b + 1, b + 2, s, s + 1, s + 2, s + 3] : Row).length < 3 + 2 ∨
      fromEnd [b, b + 1, b + 2, s, s + 1, s + 2, s + 3] (3 + 2) < 1) := by
    simp [fromEnd]
  simp only [hcond, ↓reduceIte]
  have hfe1 : fromEnd [b, b + 1, b + 2, s, s + 1, s + 2, s + 3] (3 + 2) = b + 2 := by simp [fromEnd]
  have hfe2 : fromEnd [b, b + 1, b + 2, s, s + 1, s + 2, s + 3] (3 + 1) = s := by simp [fromEnd]
  rw [hfe1, hfe2]
  have hslice :
      (((U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1)]) ++
        [([b, b + 1, b + 2, s, s + 1, s + 2, s + 3], 3)]).drop (b + 2 - 1)).take
        (s - (b + 2)) = capRow b :: copiesAt b k := by
    have hUdrop : U.drop (b + 1) = [capRow b] := by
      have hcap := hU.anchors.cap
      have hlt : b + 1 < U.length := by rw [hU.len]; omega
      rw [List.getElem?_eq_getElem hlt] at hcap
      obtain hcap' := Option.some.inj hcap
      rw [List.drop_eq_getElem_cons hlt, hcap']
      have hnil : U.drop (b + 1 + 1) = [] := by
        rw [List.drop_eq_nil_iff, hU.len]
      rw [hnil]
    rw [show b + 2 - 1 = b + 1 by omega, show s - (b + 2) = 3 * k + 1 by omega]
    rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by rw [hU.len]; omega),
        hUdrop]
    simp only [List.cons_append, List.nil_append, List.take_succ_cons]
    congr 1
    rw [← copiesAt_length b k, List.take_left]
  rw [hslice]
  have hmap : optMap (fun r : Row × ℕ => (ap r.1 [b, b + 1, b + 2, s, s + 1, s + 2, s + 3] 3).map
      (fun s' => (s', r.2)))
      (capRow b :: copiesAt b k) = some (capRow s :: copiesAt s k) := by
    have h1 := optMap_some_of_forall
      (f := fun r : Row × ℕ => (ap r.1 [b, b + 1, b + 2, s, s + 1, s + 2, s + 3] 3).map
        (fun s' => (s', r.2)))
      (g := fun r : Row × ℕ => (r.1.map (· + (s - b)), r.2))
      (capRow b :: copiesAt b k) (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · have hb : ∀ x ∈ (capRow b).1, b ≤ x ∧ x ≤ s := by
            intro x hx; simp [capRow] at hx; omega
          rw [show ap (capRow b).1 [b, b + 1, b + 2, s, s + 1, s + 2, s + 3] 3 =
            some ((capRow b).1.map (· + (s - b))) from ap_closeRow_of_bounds (by omega) _ hb]; rfl
        · have hb : ∀ x ∈ r.1, b ≤ x ∧ x ≤ s := copiesAt_bounds b k r hr
          rw [show ap r.1 [b, b + 1, b + 2, s, s + 1, s + 2, s + 3] 3 =
            some (r.1.map (· + (s - b))) from ap_closeRow_of_bounds (by omega) _ hb]; rfl)
    rw [h1]
    congr 1
    rw [List.map_cons, copiesAt_shift b s k (by omega)]
    congr 1
    simp only [capRow, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true]
    omega
  rw [hmap]
  simp [List.append_assoc]

/-- **Main recursion**: for any `GoodBase U b` and any `k : ℕ`, appending `copiesAt b k` adds
`3 * (2 ^ k - 1)` to the rank and introduces no deletion in the cone. -/
theorem copiesAt_rankNoDel : ∀ (k : ℕ) {U : Pat} {b : ℕ} {α : O},
    GoodBase U b → RankNoDel U α →
    RankNoDel (U ++ copiesAt b k) (α + ((3 * (2 ^ k - 1) : ℕ) : O))
  | 0, U, b, α, _, hr => by simpa [copiesAt] using hr
  | k + 1, U, b, α, hU, hr => by
    set s := b + 3 + 3 * k
    set U' := U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1), capRow s]
    have hcop : copied (U ++ copiesAt b (k + 1)) = some (U' ++ copiesAt s k) :=
      copied_copiesAt_succ hU
    have hU' : GoodBase U' s := goodBase_next hU
    have hm : M (U ++ copiesAt b (k + 1)) = some (U' ++ copiesAt s k) :=
      M_eq_copied hcop (noComp_copiesAt hU' k)
    have hcase : Raw.case (U ++ copiesAt b (k + 1)) = .M := by
      unfold Raw.case kind
      have hPeq : U ++ copiesAt b (k + 1) =
          (U ++ copiesAt b k ++ [leafRow b s, leafRow b (s + 1)]) ++ [closeRow b s] := by
        simp [copiesAt, mBlock, s, List.append_assoc]
      have hlen : (U ++ copiesAt b (k + 1)).length ≠ 2 := by
        simp [hU.len, copiesAt_length]; omega
      rw [hcop]
      simp only [hlen, ↓reduceIte, reduceCtorEq]
      rw [hPeq]
      simp [closeRow]
    have hr1 : RankNoDel (U ++ copiesAt b k) (α + ((3 * (2 ^ k - 1) : ℕ) : O)) :=
      copiesAt_rankNoDel k hU hr
    have hr2 : RankNoDel U' (α + ((3 * (2 ^ k - 1) : ℕ) : O) + 3) :=
      peel_capRow hU hr1
    have hr3 : RankNoDel (U' ++ copiesAt s k)
        (α + ((3 * (2 ^ k - 1) : ℕ) : O) + 3 + ((3 * (2 ^ k - 1) : ℕ) : O)) :=
      copiesAt_rankNoDel k hU' hr2
    have harith :
        α + ((3 * (2 ^ k - 1) : ℕ) : O) + 3 + ((3 * (2 ^ k - 1) : ℕ) : O) =
        α + ((3 * (2 ^ (k + 1) - 1) : ℕ) : O) := by
      rw [add_assoc, add_assoc]
      congr 1
      have hnat : 3 * (2 ^ k - 1) + (3 + 3 * (2 ^ k - 1)) = 3 * (2 ^ (k + 1) - 1) := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      rw [← hnat]
      push_cast
      rfl
    rw [← harith]
    exact RankNoDel.trans hcase hm hr3

/-! ## Section 4: Exact rank of `base ++ copies 3 mrows k` and `mstar` -/

theorem base_rankNoDel : RankNoDel base 0 := by
  unfold RankNoDel
  have h := unary_sound 1 base 0 (by decide)
  simpa using h

/-- **Exact rank of `k` copies of `mrows`**: for every `k : ℕ`, `base ++ copies 3 mrows k` has
rank `3 * (2 ^ k - 1)` and no deletion in its cone. -/
theorem mrows_copies_rank (k : ℕ) :
    HasRankRaw (base ++ RawTransientClosure.copies 3 mrows k) ((3 * (2 ^ k - 1) : ℕ) : O) ∧
    ∀ Q, Reaches (base ++ RawTransientClosure.copies 3 mrows k) Q → Raw.case Q ≠ .del := by
  have h := copiesAt_rankNoDel k goodBase_base base_rankNoDel
  rw [copiesAt_zero_eq k, zero_add] at h
  exact h

/-- **Exact rank of `mstar`**: `HasRankRaw mstar ω`. -/
theorem mstar_rank : HasRankRaw mstar ω := by
  have hsup : HasRankRaw mstar (⨆ m : ℕ, ((3 * (2 ^ (2 ^ (m + 1)) - 1) : ℕ) : O)) :=
    omega_sup (by decide) mbody_valid (fun m => ((3 * (2 ^ (2 ^ (m + 1)) - 1) : ℕ) : O))
      (fun m => (mrows_copies_rank (2 ^ (m + 1))).1)
  have hval : (⨆ m : ℕ, ((3 * (2 ^ (2 ^ (m + 1)) - 1) : ℕ) : O)) = ω := by
    apply le_antisymm
    · exact ciSup_le fun m => le_of_lt (Ordinal.natCast_lt_omega0 _)
    · rw [Ordinal.omega0_le]
      intro n
      have hle : n ≤ 3 * (2 ^ (2 ^ (n + 1)) - 1) := by
        have h1 : n < 2 ^ (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
          (Nat.le_of_lt Nat.lt_two_pow_self)
        have h2 : 2 ^ (n + 1) < 2 ^ (2 ^ (n + 1)) := Nat.lt_two_pow_self
        omega
      calc (n : O) ≤ ((3 * (2 ^ (2 ^ (n + 1)) - 1) : ℕ) : O) := by exact_mod_cast hle
        _ ≤ ⨆ m : ℕ, ((3 * (2 ^ (2 ^ (m + 1)) - 1) : ℕ) : O) :=
          le_ciSup Ordinal.bddAbove_of_small n
  rwa [hval] at hsup

/-- `mstar` has no deletion anywhere in its cone. -/
theorem mstar_no_del : ∀ Q, Reaches mstar Q → Raw.case Q ≠ .del := by
  intro Q rq
  rcases reaches_head rq with rfl | ⟨i, P', st, rq'⟩
  · rw [mstar_case]; decide
  · simp only [rawStep, mstar_case] at st
    unfold mstar at st
    rw [omega_children (by decide) mbody_valid i] at st
    obtain rfl := Option.some.inj st
    exact (mrows_copies_rank (2 ^ (i + 1))).2 Q rq'

/-- `mstar` is stable. -/
theorem mstar_stable : Stable mstar := (stableOK_iff mstar_valid).mp (by decide)

/-- `mstar` is a deletion-free root tape of rank `ω` whose body is not `Isolated`. -/
theorem mstar_root :
    Root mstar ∧
    HasRankRaw mstar ω ∧
    ∀ D, Isolated D → omegaPointer D ≠ mstar :=
  ⟨⟨mstar_valid, mstar_stable, mstar_no_del, ⟨ω, mstar_rank⟩⟩, mstar_rank, mstar_times⟩

end LogicUnity.CrossRepo.GeminiCrossRootMstar

#print axioms LogicUnity.CrossRepo.GeminiCrossRootMstar.copiesAt_rankNoDel
#print axioms LogicUnity.CrossRepo.GeminiCrossRootMstar.mrows_copies_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootMstar.mstar_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootMstar.mstar_no_del
#print axioms LogicUnity.CrossRepo.GeminiCrossRootMstar.mstar_root


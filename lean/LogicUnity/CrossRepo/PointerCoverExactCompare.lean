import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.PointerCoverCompare
import LogicUnity.CrossRepo.PointerCoverLocal
import LogicUnity.CrossRepo.BOPathPositionLV

/-!
# Exact executable rank comparison for all recursive moving diagrams

Resolves the open within-grade comparison target of A-R2266 (`PointerCoverPeak`):
every `Mixed` diagram compiles to a normalized moving-section expression `Expr`
with flat Cantor normal forms over `Option Expr × NONote`. The computable
comparator `Mixed.cmp : Mixed → Mixed → Ordering` decides `<`, `=`, and `>`
on `Mixed.rank F` for **all** pairs of `Mixed` diagrams — equal or unequal
grades, arbitrary independent local base changes, arbitrary moving nesting,
and arbitrary crossed pointer words — uniformly over every supported base
`g : Jumps T F`.

Corollaries proved here:
- `Mixed.cmp_spec`: exact `Ordering.Compares (u.cmp v) (u.rank F) (v.rank F)`
  for every `g : Jumps T F`;
- `Mixed.rank_lt_base_invariant`, `Mixed.rank_eq_base_invariant`: strict order
  and equality of `Mixed` ranks are independent of the choice of supported base;
- `Mixed.raw_cmp_spec`: decides exact comparison of literal `HasRankRaw` ranks
  of the compiled Qi tapes `u.tape T` and `v.tape T`;
- `Mixed.exactLt_wf`: unconditional well-foundedness of the executable strict
  order `Mixed.exactLt` (via `BOPath.Above.Product.epsilon_jump`);
- `Mixed.Cover.cmp_ne_gt`: compatibility with the structural WQO covering;
- Concrete `decide`-checked equal-grade witnesses, including distinct diagrams
  of the same grade with strictly ordered ranks and with provably equal ranks.
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open Script
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag Sec sec_zero_coef sec_fix mem_range_sec
  base_fix_of_sec range_sec_mono le_diag diag_normal sec_normal)

/-! ## Part 1: Computable normalized expressions and exact comparator -/

/-- A `Mixed` diagram with outer `.raise` layers pushed down to explicit
`stage : ℕ` tags and pointer words normalized to flat Cantor normal forms
over atomic `Mixed` ranks (`some e`) and `< ε₀` exponents (`NONote`). -/
inductive Expr where
  | seed
  | move (stage : ℕ) (p q : Expr) (c : List (Option Expr × NONote))

/-- Flat Cantor normal form of an `amount` expression over atomic `Expr`s
and `< ε₀` exponents (`NONote`). -/
abbrev Cnf := List (Option Expr × NONote)

mutual
  def Expr.wt : Expr → ℕ
    | .seed => 1
    | .move _ p q c => 1 + p.wt + q.wt + cnfWt c

  def cnfWt : Cnf → ℕ
    | [] => 0
    | (none, _) :: t => 1 + cnfWt t
    | (some e, _) :: t => 1 + e.wt + cnfWt t
end

/-- Decidable comparison on `NONote` returning `Ordering`. -/
def cmpNONote (a b : NONote) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Compare two CNF head exponents given a comparator on `Expr`. -/
def cmpHead (cmpE : Expr → Expr → Ordering)
    (o₁ : Option Expr) (e₁ : NONote) (o₂ : Option Expr) (e₂ : NONote) : Ordering :=
  match o₁, o₂ with
  | none, none => cmpNONote e₁ e₂
  | none, some _ => .lt
  | some _, none => .gt
  | some a₁, some a₂ =>
    match cmpE a₁ a₂ with
    | .eq => cmpNONote e₁ e₂
    | r => r

/-- Ordering for `c = 0` vs `c > 0` on a `Cnf` when the coefficient equals the target. -/
def cnfIsNilOrd : Cnf → Ordering
  | [] => .eq
  | _ :: _ => .gt

/-! Fuelled structural-recursion comparator on `Expr` and `Cnf`.
Running with fuel `u.wt + v.wt + 1` is guaranteed never to exhaust fuel and
reduces cleanly inside Lean's kernel (`by decide`). -/
mutual
  def cmpExprFuel : ℕ → Expr → Expr → Ordering
    | 0, _, _ => .eq
    | _ + 1, .seed, .seed => .eq
    | _ + 1, .seed, .move _ _ _ _ => .lt
    | _ + 1, .move _ _ _ _, .seed => .gt
    | k + 1, .move n₁ p₁ q₁ c₁, .move n₂ p₂ q₂ c₂ =>
      let u := Expr.move n₁ p₁ q₁ c₁
      let v := Expr.move n₂ p₂ q₂ c₂
      if n₁ < n₂ then
        match cmpExprFuel k p₁ v with
        | .lt =>
          match cmpExprFuel k q₁ v with
          | .gt => Ordering.gt
          | .eq => cnfIsNilOrd c₁
          | .lt => cmpCnfExprFuel k c₁ v
        | .eq => Ordering.gt
        | .gt => Ordering.gt
      else if n₂ < n₁ then
        (match cmpExprFuel k p₂ u with
        | .lt =>
          match cmpExprFuel k q₂ u with
          | .gt => Ordering.gt
          | .eq => cnfIsNilOrd c₂
          | .lt => cmpCnfExprFuel k c₂ u
        | .eq => Ordering.gt
        | .gt => Ordering.gt).swap
      else
        match cmpExprFuel k p₁ p₂ with
        | .lt =>
          match cmpExprFuel k q₁ v with
          | .gt => Ordering.gt
          | .eq => cnfIsNilOrd c₁
          | .lt => cmpCnfExprFuel k c₁ v
        | .gt =>
          (match cmpExprFuel k q₂ u with
          | .gt => Ordering.gt
          | .eq => cnfIsNilOrd c₂
          | .lt => cmpCnfExprFuel k c₂ u).swap
        | .eq =>
          match cmpExprFuel k q₁ q₂ with
          | .lt => cmpCnfExprFuel k c₁ v
          | .gt => (cmpCnfExprFuel k c₂ u).swap
          | .eq => cmpCnfFuel k c₁ c₂

  def cmpCnfExprFuel : ℕ → Cnf → Expr → Ordering
    | 0, _, _ => .eq
    | _ + 1, [], _ => .lt
    | _ + 1, (none, _) :: _, _ => .lt
    | k + 1, (some a, e) :: rest, v =>
      match cmpExprFuel k a v with
      | .lt => .lt
      | .gt => .gt
      | .eq =>
        if (0 : NONote) < e then .gt
        else
          match rest with
          | [] => .eq
          | _ :: _ => .gt

  def cmpCnfFuel : ℕ → Cnf → Cnf → Ordering
    | 0, _, _ => .eq
    | _ + 1, [], [] => .eq
    | _ + 1, [], _ :: _ => .lt
    | _ + 1, _ :: _, [] => .gt
    | k + 1, (o₁, e₁) :: t₁, (o₂, e₂) :: t₂ =>
      match cmpHead (cmpExprFuel k) o₁ e₁ o₂ e₂ with
      | .eq => cmpCnfFuel k t₁ t₂
      | r => r
end

def cmpExpr (u v : Expr) : Ordering := cmpExprFuel (u.wt + v.wt + 1) u v

/-- Compare two CNF exponents `(o₁, e₁)` and `(o₂, e₂)`. -/
def cmpOptExp (o₁ : Option Expr) (e₁ : NONote) (o₂ : Option Expr) (e₂ : NONote) : Ordering :=
  cmpHead cmpExpr o₁ e₁ o₂ e₂

/-- Drop terms in `xs` strictly below `(o₂, e₂)` and append `ys`. -/
def cnfAddOnto (o₂ : Option Expr) (e₂ : NONote) (ys : Cnf) : Cnf → Cnf
  | [] => ys
  | (o₁, e₁) :: t₁ =>
    match cmpOptExp o₁ e₁ o₂ e₂ with
    | .lt => ys
    | _ => (o₁, e₁) :: cnfAddOnto o₂ e₂ ys t₁

/-- Exact addition on sorted `Cnf`s. -/
def cnfAdd (xs ys : Cnf) : Cnf :=
  match ys with
  | [] => xs
  | (o₂, e₂) :: _ => cnfAddOnto o₂ e₂ ys xs

/-- Exact right-multiplication by `ω ^ f` on a sorted `Cnf`. -/
def cnfMulPow (xs : Cnf) (f : NONote) : Cnf :=
  match xs with
  | [] => []
  | (o, e) :: _ => if (0 : NONote) < f then [(o, e + f)] else xs

/-- Compile a `Script` over `d` child `Expr`s into a normalized `Cnf`. -/
def scriptToCnf (d : ℕ) (kids : Fin d → Expr) : Script → Cnf
  | .nil => []
  | .say p => if h : p < d then [(some (kids ⟨p, h⟩), 0)] else [(none, 0)]
  | .seq s t => cnfAdd (scriptToCnf d kids s) (scriptToCnf d kids t)
  | .loop s t => cnfMulPow (scriptToCnf d kids s) (cnf t)

/-- Compile any `Mixed` diagram at base stage `n` to a normalized `Expr`. -/
def Mixed.toExpr (n : ℕ) : Mixed → Expr
  | .seed => .seed
  | .raise t => t.toExpr (n + 1)
  | .move p q d kids w =>
    .move n (p.toExpr n) (q.toExpr n)
      (scriptToCnf d (fun i => (kids i).toExpr n) (read d w))

/-- Executable exact comparator for all `Mixed` diagrams (all grades, equal or unequal). -/
def Mixed.cmp (u v : Mixed) : Ordering := cmpExpr (u.toExpr 0) (v.toExpr 0)

/-- Executable strict order on `Mixed` diagrams. -/
def Mixed.exactLt (u v : Mixed) : Bool := u.cmp v == .lt

/-- Executable rank-equality test on `Mixed` diagrams. -/
def Mixed.exactEq (u v : Mixed) : Bool := u.cmp v == .eq

/-! ## Part 2: Ordinal semantics, helper lemmas, and soundness proof -/

noncomputable section

set_option maxHeartbeats 1600000

variable {T S : ℕ → Pat} {F G : K → K}

/-- Every `ONote` represents an ordinal strictly below `coreBound`. -/
theorem onote_repr_lt_coreBound (o : ONote) : o.repr < coreBound := by
  have h1 : (1 : K) < coreBound := strong
  have hω : (ω : K) < coreBound := by
    calc (ω : K) = (ω : K) ^ (1 : K) := (opow_one _).symm
      _ < (ω : K) ^ coreBound := (isNormal_opow one_lt_omega0).strictMono h1
      _ = coreBound := core_power
  have hadd := isPrincipal_add_omega0_opow coreBound
  rw [core_power] at hadd
  have hmul := isPrincipal_mul_omega0_opow_opow coreBound
  rw [core_power, core_power] at hmul
  induction o with
  | zero => exact zero_lt_one.trans h1
  | oadd e n t ihe iht =>
    change (ω : K) ^ e.repr * (n.val : K) + t.repr < coreBound
    have he : (ω : K) ^ e.repr < coreBound :=
      ((isNormal_opow one_lt_omega0).strictMono ihe).trans_eq core_power
    have hn : (n.val : K) < coreBound := (natCast_lt_omega0 n.val).trans hω
    exact hadd (hmul he hn) iht

theorem nonote_repr_lt_coreBound (e : NONote) : e.repr < coreBound :=
  onote_repr_lt_coreBound e.val

theorem nonote_eq_zero_of_not_pos {e : NONote} (h : ¬ ((0 : NONote) < e)) : e.repr = 0 := by
  have hle : e ≤ 0 := le_of_not_gt h
  have h0 : e = 0 := le_antisymm hle (by change (0 : K) ≤ e.repr; exact zero_le)
  rw [h0]
  rfl

theorem cmpNONote_spec (a b : NONote) :
    Ordering.Compares (cmpNONote a b) a.repr b.repr := by
  unfold cmpNONote
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · exact congrArg NONote.repr (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1))

mutual
  /-- Ordinal evaluation of a normalized `Expr` over base `F`. -/
  def Expr.val (F : K → K) : Expr → K
    | .seed => coreBound
    | .move n p q c => sectionAfter (stage F n) (p.val F) (q.val F) (cnfVal F c)

  /-- Ordinal evaluation of a `Cnf` over base `F`. -/
  def cnfVal (F : K → K) : Cnf → K
    | [] => 0
    | (none, e) :: t => (ω : K) ^ e.repr + cnfVal F t
    | (some u, e) :: t => (ω : K) ^ (u.val F + e.repr) + cnfVal F t
end

def optExp (F : K → K) : Option Expr → NONote → K
  | none, e => e.repr
  | some u, e => u.val F + e.repr

theorem cnfVal_cons (F : K → K) (o : Option Expr) (e : NONote) (t : Cnf) :
    cnfVal F ((o, e) :: t) = (ω : K) ^ (optExp F o e) + cnfVal F t := by
  cases o <;> rfl

/-- Basic ordinal properties of every `Expr.val F`: it is `≥ coreBound` and an ε-number. -/
theorem Expr.val_ge_coreBound (g : Jumps T F) : ∀ u : Expr, coreBound ≤ u.val F
  | .seed => le_rfl
  | .move n p q c => by
    have j := support g n
    have hp := p.val_ge_coreBound g
    have hgt : p.val F < sectionAfter (stage F n) (p.val F) (q.val F) (cnfVal F c) :=
      ((section_tail j.normal j.eps (p.val F) (q.val F) _).mp ⟨cnfVal F c, rfl⟩).1
    exact hp.trans hgt.le

theorem Expr.val_pos (g : Jumps T F) (u : Expr) : 0 < u.val F :=
  (zero_lt_one.trans strong).trans_le (u.val_ge_coreBound g)

theorem Expr.val_eps (g : Jumps T F) : ∀ u : Expr, (ω : K) ^ (u.val F) = u.val F
  | .seed => core_power
  | .move n p q c => by
    have j := support g n
    exact j.eps.atLevel j.normal (p.val F) (q.val F) _

theorem Expr.val_add_principal (g : Jumps T F) (u : Expr) {x y : K}
    (hx : x < u.val F) (hy : y < u.val F) : x + y < u.val F := by
  have h := isPrincipal_add_omega0_opow (u.val F)
  rw [u.val_eps g] at h
  exact h hx hy

theorem optExp_lt_iff_of_eps (g : Jumps T F) (u v : Expr) (e₁ e₂ : NONote) :
    (u.val F < v.val F → optExp F (some u) e₁ < optExp F (some v) e₂) ∧
    (u.val F = v.val F → (optExp F (some u) e₁ < optExp F (some v) e₂ ↔ e₁.repr < e₂.repr) ∧
      (optExp F (some u) e₁ = optExp F (some v) e₂ ↔ e₁.repr = e₂.repr)) := by
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · simp only [optExp]
    have he1 : e₁.repr < v.val F := (nonote_repr_lt_coreBound e₁).trans_le (v.val_ge_coreBound g)
    exact (v.val_add_principal g hlt he1).trans_le le_self_add
  · simp only [optExp, heq]
    exact ⟨add_lt_add_iff_left _, add_right_inj _⟩

/-- Nonincreasing-exponent chain predicate on `Cnf` (non-mutual!). -/
def cnfChain (F : K → K) : Cnf → Prop
  | [] => True
  | [_] => True
  | (o₁, e₁) :: (o₂, e₂) :: t => optExp F o₂ e₂ ≤ optExp F o₁ e₁ ∧ cnfChain F ((o₂, e₂) :: t)

mutual
  /-- Semantic well-formedness (`Expr.WF`). -/
  def Expr.WF (F : K → K) : Expr → Prop
    | .seed => True
    | .move _ p q c => p.WF F ∧ q.WF F ∧ cnfAllWF F c ∧ cnfChain F c

  def cnfAllWF (F : K → K) : Cnf → Prop
    | [] => True
    | (none, _) :: t => cnfAllWF F t
    | (some u, _) :: t => u.WF F ∧ cnfAllWF F t
end

def cnfSorted (F : K → K) (c : Cnf) : Prop :=
  cnfAllWF F c ∧ cnfChain F c

theorem cnfSorted_tail {F : K → K} {o : Option Expr} {e : NONote} {t : Cnf}
    (h : cnfSorted F ((o, e) :: t)) : cnfSorted F t := by
  obtain ⟨ha, hc⟩ := h
  refine ⟨?_, ?_⟩
  · cases o with
    | none => exact ha
    | some u => exact ha.2
  · cases t with
    | nil => trivial
    | cons hd t' => exact hc.2

def optWF (F : K → K) : Option Expr → Prop
  | none => True
  | some u => u.WF F

theorem cnfSorted_head_wf {F : K → K} {u : Expr} {e : NONote} {t : Cnf}
    (h : cnfSorted F ((some u, e) :: t)) : u.WF F := h.1.1

theorem cnfSorted_head_opt_wf {F : K → K} {o : Option Expr} {e : NONote} {t : Cnf}
    (h : cnfSorted F ((o, e) :: t)) : optWF F o := by
  cases o with
  | none => trivial
  | some u => exact h.1.1

theorem cnfSorted_head_le {F : K → K} {o₁ o₂ : Option Expr} {e₁ e₂ : NONote} {t : Cnf}
    (h : cnfSorted F ((o₁, e₁) :: (o₂, e₂) :: t)) : optExp F o₂ e₂ ≤ optExp F o₁ e₁ := h.2.1

/-- For a sorted `Cnf` with head exponent `≤ α`, its value is strictly below `ω ^ (α + 1)`. -/
theorem cnfVal_lt_opow_succ (F : K → K) :
    ∀ {xs : Cnf} {α : K}, cnfSorted F xs →
      (match xs with | [] => True | (o, e) :: _ => optExp F o e ≤ α) →
      cnfVal F xs < (ω : K) ^ (α + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro α _ _
    exact opow_pos _ omega0_pos
  | cons hd t ih =>
    rcases hd with ⟨o, e⟩
    intro α hs hle
    rw [cnfVal_cons]
    have ht : cnfVal F t < (ω : K) ^ (α + 1) := by
      apply ih (cnfSorted_tail hs)
      cases t with
      | nil => trivial
      | cons hd' t' =>
        rcases hd' with ⟨o', e'⟩
        exact (cnfSorted_head_le hs).trans hle
    have hhead : (ω : K) ^ (optExp F o e) < (ω : K) ^ (α + 1) :=
      (isNormal_opow one_lt_omega0).strictMono (hle.trans_lt (lt_add_one α))
    exact isPrincipal_add_omega0_opow (α + 1) hhead ht

/-- For a nonempty `Cnf`, its value is positive. -/
theorem cnfVal_pos_cons (F : K → K) (o : Option Expr) (e : NONote) (t : Cnf) :
    0 < cnfVal F ((o, e) :: t) := by
  rw [cnfVal_cons]
  exact (opow_pos _ omega0_pos).trans_le le_self_add

/-- Key section lemma: if `a < y` and `level a G b y = y`, then `sectionAfter G a b y = y`. -/
theorem sectionAfter_eq_self_of_sec_fix {G : K → K} (vn : Order.IsNormal G) (ve : EpsilonRange G)
    {a b y : K} (hay : a < y) (hfix : level a G b y = y) :
    sectionAfter G a b y = y :=
  ((section_tail vn ve a b).fixed (level_normal vn ve a b) (section_normal vn ve a b)
    (ve.atLevel vn a b)).mpr ⟨hay, hfix⟩

theorem sectionAfter_diag_zero {G : K → K} (vn : Order.IsNormal G) (ve : EpsilonRange G)
    {a y : K} (hay : a < y) (hdiag : Diag a G y = y) :
    sectionAfter G a y 0 = y := by
  unfold sectionAfter
  rw [add_zero]
  have h0 : a < level a G y 0 := by
    change a < Diag a G y
    rwa [hdiag]
  have hoff : offset (level a G y) a = 0 :=
    le_antisymm ((offset_spec (level_normal vn ve a y) a).2 h0) zero_le
  rw [hoff]
  exact hdiag

/-- Key comparison helper for `sectionAfter G a b c` against `y` when `a < y` and
`Diag a G y = y` (covers both `n₁ < n₂ ∧ p₁ < v` and `n₁ = n₂ ∧ p₁ < p₂`). -/
theorem sectionAfter_cmp_of_diag {G : K → K} (vn : Order.IsNormal G) (ve : EpsilonRange G)
    {a b c y : K} (hay : a < y) (hdiag : Diag a G y = y) :
    (y < b → y < sectionAfter G a b c) ∧
    (b = y → (c = 0 → sectionAfter G a b c = y) ∧ (0 < c → y < sectionAfter G a b c)) ∧
    (b < y →
      (c < y → sectionAfter G a b c < y) ∧
      (c = y → sectionAfter G a b c = y) ∧
      (y < c → y < sectionAfter G a b c)) := by
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hlt => ?_⟩
  · have hmem : sectionAfter G a b c ∈ Set.range (level a G b) :=
      ((section_tail vn ve a b _).mp ⟨c, rfl⟩).2
    exact hlt.trans_le (reach_coeff vn ve hmem)
  · subst heq
    have h0 := sectionAfter_diag_zero vn ve hay hdiag
    exact ⟨fun hc0 => by rw [hc0, h0],
      fun hcpos => lt_of_eq_of_lt h0.symm ((section_normal vn ve a b).strictMono hcpos)⟩
  · have hmem : y ∈ Set.range (Sec a G y) := ⟨0, hdiag⟩
    have hfix : level a G b y = y := (sec_fix a vn (ve.pos 0) hlt hmem).1
    have hsy : sectionAfter G a b y = y := sectionAfter_eq_self_of_sec_fix vn ve hay hfix
    have hsm := (section_normal vn ve a b).strictMono
    exact ⟨fun h => (hsm h).trans_eq hsy, fun h => by rw [h, hsy], fun h => hsy ▸ hsm h⟩

/-- If `n₁ < n₂`, any value of `stage F n₂` fixes `stage F n₁` and all its diagonals below itself. -/
theorem stage_large_mem (g : Jumps T F) {n₁ n₂ : ℕ} (h : n₁ < n₂) {z : K}
    (hz : z ∈ Set.range (stage F n₂)) : FixAll z (stage F n₁) z := by
  have j₁ := support g n₁
  have hsub : Set.range (stage F n₂) ⊆ Set.range (stage F (n₁ + 1)) := by
    clear hz z
    induction n₂, h using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k hk ih =>
      intro x hx
      apply ih
      rw [stage_succ] at hx
      have jk := support g k
      have hx' := (large_mem jk.normal jk.eps).mp hx
      exact ⟨x, hx'.1⟩
  have hmem : z ∈ Set.range (largeOn (stage F n₁)) := by
    rw [← stage_succ]
    exact hsub hz
  exact (large_mem j₁.normal j₁.eps).mp hmem

/-- Helper: `Ordering.Compares o b a → Ordering.Compares o.swap a b`. -/
theorem compares_swap {a b : K} {o : Ordering} (h : Ordering.Compares o b a) :
    Ordering.Compares o.swap a b := by
  cases o with
  | lt => exact h
  | eq => exact h.symm
  | gt => exact h

/-- Unified correctness of `cmpExprFuel`, `cmpCnfExprFuel`, and `cmpCnfFuel`
by ordinary induction on `fuel`. -/
theorem cmpFuel_correct (g : Jumps T F) :
    ∀ fuel : ℕ,
      (∀ u v : Expr, u.WF F → v.WF F → u.wt + v.wt < fuel →
        Ordering.Compares (cmpExprFuel fuel u v) (u.val F) (v.val F)) ∧
      (∀ (xs : Cnf) (v : Expr), cnfSorted F xs → v.WF F → cnfWt xs + v.wt < fuel →
        Ordering.Compares (cmpCnfExprFuel fuel xs v) (cnfVal F xs) (v.val F)) ∧
      (∀ xs ys : Cnf, cnfSorted F xs → cnfSorted F ys → cnfWt xs + cnfWt ys < fuel →
        Ordering.Compares (cmpCnfFuel fuel xs ys) (cnfVal F xs) (cnfVal F ys)) := by
  intro fuel
  induction fuel with
  | zero =>
    exact ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
           fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
           fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ihE, ihCE, ihC⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    -- 1. cmpExprFuel (k + 1) u v
    · intro u v hu hv hN
      cases u with
      | seed =>
        cases v with
        | seed => rfl
        | move n₂ p₂ q₂ c₂ =>
          have j₂ := support g n₂
          have hgt : p₂.val F < sectionAfter (stage F n₂) (p₂.val F) (q₂.val F) (cnfVal F c₂) :=
            ((section_tail j₂.normal j₂.eps _ _ _).mp ⟨cnfVal F c₂, rfl⟩).1
          exact (p₂.val_ge_coreBound g).trans_lt hgt
      | move n₁ p₁ q₁ c₁ =>
        cases v with
        | seed =>
          have j₁ := support g n₁
          have hgt : p₁.val F < sectionAfter (stage F n₁) (p₁.val F) (q₁.val F) (cnfVal F c₁) :=
            ((section_tail j₁.normal j₁.eps _ _ _).mp ⟨cnfVal F c₁, rfl⟩).1
          exact (p₁.val_ge_coreBound g).trans_lt hgt
        | move n₂ p₂ q₂ c₂ =>
          set u := Expr.move n₁ p₁ q₁ c₁
          set v := Expr.move n₂ p₂ q₂ c₂
          have hu' : u.WF F := hu
          have hv' : v.WF F := hv
          obtain ⟨hp₁, hq₁, hca₁, hch₁⟩ := hu
          obtain ⟨hp₂, hq₂, hca₂, hch₂⟩ := hv
          have hc₁ : cnfSorted F c₁ := ⟨hca₁, hch₁⟩
          have hc₂ : cnfSorted F c₂ := ⟨hca₂, hch₂⟩
          have huwt : u.wt = 1 + p₁.wt + q₁.wt + cnfWt c₁ := rfl
          have hvwt : v.wt = 1 + p₂.wt + q₂.wt + cnfWt c₂ := rfl
          have j₁ := support g n₁
          have j₂ := support g n₂
          have hpu : p₁.val F < u.val F :=
            ((section_tail j₁.normal j₁.eps _ _ _).mp ⟨cnfVal F c₁, rfl⟩).1
          have hpv : p₂.val F < v.val F :=
            ((section_tail j₂.normal j₂.eps _ _ _).mp ⟨cnfVal F c₂, rfl⟩).1
          have hv_mem : v.val F ∈ Set.range (level (p₂.val F) (stage F n₂) (q₂.val F)) :=
            ((section_tail j₂.normal j₂.eps _ _ _).mp ⟨cnfVal F c₂, rfl⟩).2
          have hu_mem : u.val F ∈ Set.range (level (p₁.val F) (stage F n₁) (q₁.val F)) :=
            ((section_tail j₁.normal j₁.eps _ _ _).mp ⟨cnfVal F c₁, rfl⟩).2
          have diagBranchL :
              p₁.val F < v.val F → Diag (p₁.val F) (stage F n₁) (v.val F) = v.val F →
              Ordering.Compares
                (match cmpExprFuel k q₁ v with
                | .gt => Ordering.gt
                | .eq => cnfIsNilOrd c₁
                | .lt => cmpCnfExprFuel k c₁ v)
                (u.val F) (v.val F) := by
            intro hpv_lt hdiag
            have hcmp := sectionAfter_cmp_of_diag j₁.normal j₁.eps hpv_lt hdiag
              (b := q₁.val F) (c := cnfVal F c₁)
            have hq := ihE q₁ v hq₁ hv' (by omega)
            cases hqe : cmpExprFuel k q₁ v with
            | gt =>
              rw [hqe] at hq
              exact hcmp.1 hq
            | eq =>
              rw [hqe] at hq
              cases c₁ with
              | nil => exact (hcmp.2.1 hq).1 rfl
              | cons hd t =>
                rcases hd with ⟨o, e⟩
                exact (hcmp.2.1 hq).2 (cnfVal_pos_cons F o e t)
            | lt =>
              rw [hqe] at hq
              have hce := ihCE c₁ v hc₁ hv' (by omega)
              cases hcee : cmpCnfExprFuel k c₁ v with
              | lt => rw [hcee] at hce; exact (hcmp.2.2 hq).1 hce
              | eq => rw [hcee] at hce; exact (hcmp.2.2 hq).2.1 hce
              | gt => rw [hcee] at hce; exact (hcmp.2.2 hq).2.2 hce
          have diagBranchR :
              p₂.val F < u.val F → Diag (p₂.val F) (stage F n₂) (u.val F) = u.val F →
              Ordering.Compares
                (match cmpExprFuel k q₂ u with
                | .gt => Ordering.gt
                | .eq => cnfIsNilOrd c₂
                | .lt => cmpCnfExprFuel k c₂ u).swap
                (u.val F) (v.val F) := by
            intro hpu_lt hdiag
            apply compares_swap
            have hcmp := sectionAfter_cmp_of_diag j₂.normal j₂.eps hpu_lt hdiag
              (b := q₂.val F) (c := cnfVal F c₂)
            have hq := ihE q₂ u hq₂ hu' (by omega)
            cases hqe : cmpExprFuel k q₂ u with
            | gt =>
              rw [hqe] at hq
              exact hcmp.1 hq
            | eq =>
              rw [hqe] at hq
              cases c₂ with
              | nil => exact (hcmp.2.1 hq).1 rfl
              | cons hd t =>
                rcases hd with ⟨o, e⟩
                exact (hcmp.2.1 hq).2 (cnfVal_pos_cons F o e t)
            | lt =>
              rw [hqe] at hq
              have hce := ihCE c₂ u hc₂ hu' (by omega)
              cases hcee : cmpCnfExprFuel k c₂ u with
              | lt => rw [hcee] at hce; exact (hcmp.2.2 hq).1 hce
              | eq => rw [hcee] at hce; exact (hcmp.2.2 hq).2.1 hce
              | gt => rw [hcee] at hce; exact (hcmp.2.2 hq).2.2 hce
          change Ordering.Compares (cmpExprFuel (k + 1) (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂))
            (u.val F) (v.val F)
          dsimp only [cmpExprFuel]
          split_ifs with hlt₁ hlt₂
          · -- n₁ < n₂
            have hv_fix : stage F n₂ (v.val F) = v.val F :=
              base_fix_of_sec (p₂.val F) j₂.normal (j₂.eps.pos 0) (q₂.val_pos g) hv_mem
            have hv_all : FixAll (v.val F) (stage F n₁) (v.val F) :=
              stage_large_mem g hlt₁ ⟨v.val F, hv_fix⟩
            have hp := ihE p₁ v hp₁ hv' (by omega)
            cases hpe : cmpExprFuel k p₁ v with
            | lt =>
              rw [hpe] at hp
              dsimp only []
              exact diagBranchL hp (hv_all.2 _ hp)
            | eq =>
              rw [hpe] at hp
              exact hp ▸ hpu
            | gt =>
              rw [hpe] at hp
              exact hp.trans hpu
          · -- n₂ < n₁
            have hu_fix : stage F n₁ (u.val F) = u.val F :=
              base_fix_of_sec (p₁.val F) j₁.normal (j₁.eps.pos 0) (q₁.val_pos g) hu_mem
            have hu_all : FixAll (u.val F) (stage F n₂) (u.val F) :=
              stage_large_mem g hlt₂ ⟨u.val F, hu_fix⟩
            have hp := ihE p₂ u hp₂ hu' (by omega)
            cases hpe : cmpExprFuel k p₂ u with
            | lt =>
              rw [hpe] at hp
              dsimp only []
              exact diagBranchR hp (hu_all.2 _ hp)
            | eq =>
              rw [hpe] at hp
              exact compares_swap (hp ▸ hpv)
            | gt =>
              rw [hpe] at hp
              exact compares_swap (hp.trans hpv)
          · -- n₁ = n₂
            have hn : n₁ = n₂ := by omega
            subst hn
            have hp := ihE p₁ p₂ hp₁ hp₂ (by omega)
            cases hpe : cmpExprFuel k p₁ p₂ with
            | lt =>
              rw [hpe] at hp
              dsimp only []
              have hv_all := sec_fix (p₂.val F) j₁.normal (j₁.eps.pos 0) (q₂.val_pos g) hv_mem
              rw [sec_zero_coef] at hv_all
              exact diagBranchL (hp.trans hpv) (hv_all.2 _ hp)
            | gt =>
              rw [hpe] at hp
              dsimp only []
              have hu_all := sec_fix (p₁.val F) j₁.normal (j₁.eps.pos 0) (q₁.val_pos g) hu_mem
              rw [sec_zero_coef] at hu_all
              exact diagBranchR (hp.trans hpu) (hu_all.2 _ hp)
            | eq =>
              rw [hpe] at hp
              have hq := ihE q₁ q₂ hq₁ hq₂ (by omega)
              cases hqe : cmpExprFuel k q₁ q₂ with
              | lt =>
                rw [hqe] at hq
                have hfix : level (p₁.val F) (stage F n₁) (q₁.val F) (v.val F) = v.val F := by
                  rw [hp]
                  exact (sec_fix (p₂.val F) j₁.normal (j₁.eps.pos 0) hq hv_mem).1
                have hsy := sectionAfter_eq_self_of_sec_fix j₁.normal j₁.eps (hp ▸ hpv) hfix
                have hsm := (section_normal j₁.normal j₁.eps (p₁.val F) (q₁.val F)).strictMono
                have hce := ihCE c₁ v hc₁ hv' (by omega)
                cases hcee : cmpCnfExprFuel k c₁ v with
                | lt => rw [hcee] at hce; exact (hsm hce).trans_eq hsy
                | eq => rw [hcee] at hce; change sectionAfter _ _ _ _ = _; rw [hce, hsy]
                | gt => rw [hcee] at hce; exact hsy ▸ hsm hce
              | gt =>
                rw [hqe] at hq
                apply compares_swap
                have hfix : level (p₂.val F) (stage F n₁) (q₂.val F) (u.val F) = u.val F := by
                  rw [← hp]
                  exact (sec_fix (p₁.val F) j₁.normal (j₁.eps.pos 0) hq hu_mem).1
                have hsy := sectionAfter_eq_self_of_sec_fix j₁.normal j₁.eps (hp ▸ hpu) hfix
                have hsm := (section_normal j₁.normal j₁.eps (p₂.val F) (q₂.val F)).strictMono
                have hce := ihCE c₂ u hc₂ hu' (by omega)
                cases hcee : cmpCnfExprFuel k c₂ u with
                | lt => rw [hcee] at hce; exact (hsm hce).trans_eq hsy
                | eq => rw [hcee] at hce; change sectionAfter _ _ _ _ = _; rw [hce, hsy]
                | gt => rw [hcee] at hce; exact hsy ▸ hsm hce
              | eq =>
                rw [hqe] at hq
                have hcc := ihC c₁ c₂ hc₁ hc₂ (by omega)
                have hsm := (section_normal j₁.normal j₁.eps (p₁.val F) (q₁.val F)).strictMono
                cases hcce : cmpCnfFuel k c₁ c₂ with
                | lt =>
                  rw [hcce] at hcc
                  change sectionAfter _ _ _ _ < sectionAfter _ _ _ _
                  rw [← hp, ← hq]
                  exact hsm hcc
                | eq =>
                  rw [hcce] at hcc
                  change sectionAfter _ _ _ _ = sectionAfter _ _ _ _
                  rw [hp, hq, hcc]
                | gt =>
                  rw [hcce] at hcc
                  change sectionAfter _ _ _ _ < sectionAfter _ _ _ _
                  rw [← hp, ← hq]
                  exact hsm hcc
    -- 2. cmpCnfExprFuel (k + 1) xs v
    · intro xs v hxs hv hN
      cases xs with
      | nil => exact v.val_pos g
      | cons hd rest =>
        rcases hd with ⟨o, e⟩
        cases o with
        | none =>
          have hlt := cnfVal_lt_opow_succ F hxs (α := e.repr) le_rfl
          have he1 : e.repr + 1 < v.val F :=
            v.val_add_principal g
              ((nonote_repr_lt_coreBound e).trans_le (v.val_ge_coreBound g))
              (strong.trans_le (v.val_ge_coreBound g))
          exact hlt.trans (((isNormal_opow one_lt_omega0).strictMono he1).trans_eq (v.val_eps g))
        | some a =>
          dsimp only [cmpCnfExprFuel]
          have ha := ihE a v (cnfSorted_head_wf hxs) hv (by
            simp only [cnfWt] at hN; omega)
          cases hae : cmpExprFuel k a v with
          | lt =>
            rw [hae] at ha
            have hlt := cnfVal_lt_opow_succ F hxs (α := optExp F (some a) e) le_rfl
            have hexp : a.val F + e.repr + 1 < v.val F :=
              v.val_add_principal g
                (v.val_add_principal g ha
                  ((nonote_repr_lt_coreBound e).trans_le (v.val_ge_coreBound g)))
                (strong.trans_le (v.val_ge_coreBound g))
            exact hlt.trans (((isNormal_opow one_lt_omega0).strictMono hexp).trans_eq (v.val_eps g))
          | gt =>
            rw [hae] at ha
            rw [cnfVal_cons]
            have h1 : v.val F < (ω : K) ^ (a.val F + e.repr) := by
              rw [← v.val_eps g]
              exact (isNormal_opow one_lt_omega0).strictMono (ha.trans_le le_self_add)
            exact h1.trans_le le_self_add
          | eq =>
            rw [hae] at ha
            split_ifs with hepos
            · have hepos' : (0 : K) < e.repr := hepos
              change v.val F < (ω : K) ^ (a.val F + e.repr) + cnfVal F rest
              have h1 : v.val F < (ω : K) ^ (a.val F + e.repr) := by
                rw [← v.val_eps g, ha]
                exact (isNormal_opow one_lt_omega0).strictMono (lt_add_of_pos_right _ hepos')
              exact h1.trans_le le_self_add
            · have her : e.repr = 0 := nonote_eq_zero_of_not_pos hepos
              cases rest with
              | nil =>
                change (ω : K) ^ (a.val F + e.repr) + 0 = v.val F
                rw [ha, her, add_zero, add_zero, v.val_eps g]
              | cons hd' t' =>
                rcases hd' with ⟨o', e'⟩
                change v.val F < (ω : K) ^ (a.val F + e.repr) + cnfVal F ((o', e') :: t')
                rw [ha, her, add_zero, v.val_eps g]
                exact lt_add_of_pos_right _ (cnfVal_pos_cons F o' e' t')
    -- 3. cmpCnfFuel (k + 1) xs ys
    · intro xs ys hxs hys hN
      cases xs with
      | nil =>
        cases ys with
        | nil => rfl
        | cons hd₂ t₂ =>
          rcases hd₂ with ⟨o₂, e₂⟩
          exact cnfVal_pos_cons F o₂ e₂ t₂
      | cons hd₁ t₁ =>
        rcases hd₁ with ⟨o₁, e₁⟩
        cases ys with
        | nil => exact cnfVal_pos_cons F o₁ e₁ t₁
        | cons hd₂ t₂ =>
          rcases hd₂ with ⟨o₂, e₂⟩
          dsimp only [cmpCnfFuel]
          have hhead : Ordering.Compares (cmpHead (cmpExprFuel k) o₁ e₁ o₂ e₂)
              (optExp F o₁ e₁) (optExp F o₂ e₂) := by
            unfold cmpHead
            cases o₁ with
            | none =>
              cases o₂ with
              | none => exact cmpNONote_spec e₁ e₂
              | some a₂ =>
                exact ((nonote_repr_lt_coreBound e₁).trans_le (a₂.val_ge_coreBound g)).trans_le
                  le_self_add
            | some a₁ =>
              cases o₂ with
              | none =>
                exact ((nonote_repr_lt_coreBound e₂).trans_le (a₁.val_ge_coreBound g)).trans_le
                  le_self_add
              | some a₂ =>
                dsimp only []
                have ha := ihE a₁ a₂ (cnfSorted_head_wf hxs) (cnfSorted_head_wf hys) (by
                  simp only [cnfWt] at hN; omega)
                cases hae : cmpExprFuel k a₁ a₂ with
                | lt =>
                  rw [hae] at ha
                  exact (optExp_lt_iff_of_eps g a₁ a₂ e₁ e₂).1 ha
                | gt =>
                  rw [hae] at ha
                  exact (optExp_lt_iff_of_eps g a₂ a₁ e₂ e₁).1 ha
                | eq =>
                  rw [hae] at ha
                  dsimp only []
                  have he := cmpNONote_spec e₁ e₂
                  cases hee : cmpNONote e₁ e₂ with
                  | lt => rw [hee] at he; exact ((optExp_lt_iff_of_eps g a₁ a₂ e₁ e₂).2 ha).1.mpr he
                  | eq => rw [hee] at he; exact ((optExp_lt_iff_of_eps g a₁ a₂ e₁ e₂).2 ha).2.mpr he
                  | gt => rw [hee] at he; exact ((optExp_lt_iff_of_eps g a₂ a₁ e₂ e₁).2 ha.symm).1.mpr he
          cases hho : cmpHead (cmpExprFuel k) o₁ e₁ o₂ e₂ with
          | lt =>
            rw [hho] at hhead
            dsimp only []
            have h1 := cnfVal_lt_opow_succ F hxs (α := optExp F o₁ e₁) le_rfl
            have h2 : (ω : K) ^ (optExp F o₁ e₁ + 1) ≤ (ω : K) ^ (optExp F o₂ e₂) :=
              (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hhead)
            rw [cnfVal_cons F o₂ e₂ t₂]
            exact (h1.trans_le h2).trans_le le_self_add
          | gt =>
            rw [hho] at hhead
            dsimp only []
            have h1 := cnfVal_lt_opow_succ F hys (α := optExp F o₂ e₂) le_rfl
            have h2 : (ω : K) ^ (optExp F o₂ e₂ + 1) ≤ (ω : K) ^ (optExp F o₁ e₁) :=
              (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hhead)
            rw [cnfVal_cons F o₁ e₁ t₁]
            exact (h1.trans_le h2).trans_le le_self_add
          | eq =>
            rw [hho] at hhead
            dsimp only []
            have ht := ihC t₁ t₂ (cnfSorted_tail hxs) (cnfSorted_tail hys) (by
              cases o₁ <;> cases o₂ <;> simp only [cnfWt] at hN <;> omega)
            cases hte : cmpCnfFuel k t₁ t₂ with
            | lt =>
              rw [hte] at ht
              rw [cnfVal_cons, cnfVal_cons, hhead]
              exact (add_lt_add_iff_left _).mpr ht
            | eq =>
              rw [hte] at ht
              rw [cnfVal_cons, cnfVal_cons, hhead, ht]
              rfl
            | gt =>
              rw [hte] at ht
              rw [cnfVal_cons, cnfVal_cons, hhead]
              exact (add_lt_add_iff_left _).mpr ht

theorem cmpExpr_spec (g : Jumps T F) {u v : Expr} (hu : u.WF F) (hv : v.WF F) :
    Ordering.Compares (cmpExpr u v) (u.val F) (v.val F) :=
  (cmpFuel_correct g (u.wt + v.wt + 1)).1 u v hu hv (Nat.lt_succ_self _)

theorem cmpOptExp_spec (g : Jumps T F) {o₁ o₂ : Option Expr} {e₁ e₂ : NONote}
    (h₁ : optWF F o₁) (h₂ : optWF F o₂) :
    Ordering.Compares (cmpOptExp o₁ e₁ o₂ e₂) (optExp F o₁ e₁) (optExp F o₂ e₂) := by
  unfold cmpOptExp cmpHead
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact cmpNONote_spec e₁ e₂
    | some a₂ =>
      exact ((nonote_repr_lt_coreBound e₁).trans_le (a₂.val_ge_coreBound g)).trans_le le_self_add
  | some a₁ =>
    cases o₂ with
    | none =>
      exact ((nonote_repr_lt_coreBound e₂).trans_le (a₁.val_ge_coreBound g)).trans_le le_self_add
    | some a₂ =>
      dsimp only []
      have ha := cmpExpr_spec g h₁ h₂
      cases hae : cmpExpr a₁ a₂ with
      | lt => rw [hae] at ha; exact (optExp_lt_iff_of_eps g a₁ a₂ e₁ e₂).1 ha
      | gt => rw [hae] at ha; exact (optExp_lt_iff_of_eps g a₂ a₁ e₂ e₁).1 ha
      | eq =>
        rw [hae] at ha
        dsimp only []
        have he := cmpNONote_spec e₁ e₂
        cases hee : cmpNONote e₁ e₂ with
        | lt => rw [hee] at he; exact ((optExp_lt_iff_of_eps g a₁ a₂ e₁ e₂).2 ha).1.mpr he
        | eq => rw [hee] at he; exact ((optExp_lt_iff_of_eps g a₁ a₂ e₁ e₂).2 ha).2.mpr he
        | gt => rw [hee] at he; exact ((optExp_lt_iff_of_eps g a₂ a₁ e₂ e₁).2 ha.symm).1.mpr he

/-! ## Part 3: Soundness of `cnfAdd`, `cnfMulPow`, `scriptToCnf`, and `Mixed.toExpr` -/

theorem cnfSorted_cons {F : K → K} {o : Option Expr} {e : NONote} {t : Cnf}
    (ho : optWF F o)
    (ht : cnfSorted F t)
    (hle : ∀ o' e' t', t = (o', e') :: t' → optExp F o' e' ≤ optExp F o e) :
    cnfSorted F ((o, e) :: t) := by
  refine ⟨?_, ?_⟩
  · cases o with
    | none => exact ht.1
    | some u => exact ⟨ho, ht.1⟩
  · cases t with
    | nil => trivial
    | cons hd t' =>
      rcases hd with ⟨o', e'⟩
      exact ⟨hle o' e' t' rfl, ht.2⟩

theorem cnfAddOnto_spec (g : Jumps T F) {o₂ : Option Expr} {e₂ : NONote} {ys xs : Cnf}
    (hys : cnfSorted F ys) (hxs : cnfSorted F xs)
    (hyhead : match ys with | [] => False | (o', e') :: _ => o' = o₂ ∧ e' = e₂) :
    cnfSorted F (cnfAddOnto o₂ e₂ ys xs) ∧
    cnfVal F (cnfAddOnto o₂ e₂ ys xs) = cnfVal F xs + cnfVal F ys ∧
    (∀ o' e' t', cnfAddOnto o₂ e₂ ys xs = (o', e') :: t' →
      match xs with
      | [] => optExp F o' e' = optExp F o₂ e₂
      | (ox, ex) :: _ => optExp F o' e' ≤ max (optExp F ox ex) (optExp F o₂ e₂)) := by
  cases ys with
  | nil => cases hyhead
  | cons hdy ty =>
    rcases hdy with ⟨oy, ey⟩
    rcases hyhead with ⟨rfl, rfl⟩
    have ho₂ := cnfSorted_head_opt_wf hys
    induction xs with
    | nil =>
      refine ⟨hys, (zero_add _).symm, fun o' e' t' h => ?_⟩
      cases h
      rfl
    | cons hdx t₁ ih =>
      rcases hdx with ⟨o₁, e₁⟩
      have ho₁ := cnfSorted_head_opt_wf hxs
      have hcmp := cmpOptExp_spec g (e₁ := e₁) (e₂ := ey) ho₁ ho₂
      unfold cnfAddOnto
      cases hce : cmpOptExp o₁ e₁ oy ey with
      | lt =>
        rw [hce] at hcmp
        have hlt : cnfVal F ((o₁, e₁) :: t₁) < (ω : K) ^ (optExp F oy ey) :=
          (cnfVal_lt_opow_succ F hxs (α := optExp F o₁ e₁) le_rfl).trans_le
            ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hcmp))
        have habs : cnfVal F ((o₁, e₁) :: t₁) + cnfVal F ((oy, ey) :: ty) =
            cnfVal F ((oy, ey) :: ty) := by
          rw [cnfVal_cons F oy ey ty, ← add_assoc, (isPrincipal_add_omega0_opow _).add_eq_right hlt]
        refine ⟨hys, habs.symm, fun o' e' t' h => ?_⟩
        cases h
        exact le_max_right _ _
      | eq =>
        rw [hce] at hcmp
        have hge : optExp F oy ey ≤ optExp F o₁ e₁ := hcmp.ge
        obtain ⟨hs', hval', hhead'⟩ := ih (cnfSorted_tail hxs)
        refine ⟨cnfSorted_cons ho₁ hs' (fun o' e' t' hres => ?_), ?_, fun o' e' t' h => ?_⟩
        · have hh := hhead' o' e' t' hres
          cases t₁ with
          | nil => exact hh.le.trans hge
          | cons hdt tx =>
            rcases hdt with ⟨ox, ex⟩
            exact hh.trans (max_le (cnfSorted_head_le hxs) hge)
        · rw [cnfVal_cons, hval', cnfVal_cons F o₁ e₁ t₁, add_assoc]
        · cases h
          exact le_max_left _ _
      | gt =>
        rw [hce] at hcmp
        have hge : optExp F oy ey ≤ optExp F o₁ e₁ := hcmp.le
        obtain ⟨hs', hval', hhead'⟩ := ih (cnfSorted_tail hxs)
        refine ⟨cnfSorted_cons ho₁ hs' (fun o' e' t' hres => ?_), ?_, fun o' e' t' h => ?_⟩
        · have hh := hhead' o' e' t' hres
          cases t₁ with
          | nil => exact hh.le.trans hge
          | cons hdt tx =>
            rcases hdt with ⟨ox, ex⟩
            exact hh.trans (max_le (cnfSorted_head_le hxs) hge)
        · rw [cnfVal_cons, hval', cnfVal_cons F o₁ e₁ t₁, add_assoc]
        · cases h
          exact le_max_left _ _

theorem cnfAdd_spec (g : Jumps T F) {xs ys : Cnf} (hxs : cnfSorted F xs) (hys : cnfSorted F ys) :
    cnfSorted F (cnfAdd xs ys) ∧ cnfVal F (cnfAdd xs ys) = cnfVal F xs + cnfVal F ys := by
  cases ys with
  | nil => exact ⟨hxs, (add_zero _).symm⟩
  | cons hd₂ t₂ =>
    rcases hd₂ with ⟨o₂, e₂⟩
    have h := cnfAddOnto_spec g hys hxs ⟨rfl, rfl⟩
    exact ⟨h.1, h.2.1⟩

/-- Helper: for any `n : ℕ` and `0 < β`, `(n + 1 : K) * ω ^ β = ω ^ β`. -/
theorem nat_succ_mul_opow_omega {β : K} (hβ : 0 < β) (n : ℕ) :
    ((n + 1 : ℕ) : K) * (ω : K) ^ β = (ω : K) ^ β := by
  have hpos : (1 : K) ≤ β := Order.one_le_iff_pos.mpr hβ
  have hmul : ((n + 1 : ℕ) : K) * (ω : K) = (ω : K) :=
    natCast_mul_omega0 (Nat.succ_pos n)
  have hsplit : (ω : K) ^ β = (ω : K) * (ω : K) ^ (β - 1) := by
    rw [← opow_one_add, Ordinal.add_sub_cancel_of_le hpos]
  calc ((n + 1 : ℕ) : K) * (ω : K) ^ β
      = ((n + 1 : ℕ) : K) * ((ω : K) * (ω : K) ^ (β - 1)) := by rw [hsplit]
    _ = (((n + 1 : ℕ) : K) * (ω : K)) * (ω : K) ^ (β - 1) := (mul_assoc _ _ _).symm
    _ = (ω : K) * (ω : K) ^ (β - 1) := by rw [hmul]
    _ = (ω : K) ^ β := hsplit.symm

theorem cnfVal_le_mul_len (F : K → K) :
    ∀ {xs : Cnf} {α : K}, cnfSorted F xs →
      (match xs with | [] => True | (o, e) :: _ => optExp F o e ≤ α) →
      ∃ n : ℕ, cnfVal F xs ≤ (ω : K) ^ α * (n : K) := by
  intro xs
  induction xs with
  | nil =>
    intro α _ _
    exact ⟨0, by simp [cnfVal]⟩
  | cons hd t ih =>
    rcases hd with ⟨o, e⟩
    intro α hs hle
    obtain ⟨n, hn⟩ := ih (cnfSorted_tail hs) (by
      cases t with
      | nil => trivial
      | cons hd' t' =>
        rcases hd' with ⟨o', e'⟩
        exact (cnfSorted_head_le hs).trans hle)
    refine ⟨n + 1, ?_⟩
    rw [cnfVal_cons]
    have h1 : (ω : K) ^ optExp F o e ≤ (ω : K) ^ α :=
      (isNormal_opow one_lt_omega0).monotone hle
    calc (ω : K) ^ optExp F o e + cnfVal F t
        ≤ (ω : K) ^ α + (ω : K) ^ α * (n : K) := add_le_add h1 hn
      _ = (ω : K) ^ α * (1 + (n : K)) := by rw [mul_add, mul_one]
      _ = (ω : K) ^ α * ((n + 1 : ℕ) : K) := by
        have hcomm : (1 : K) + (n : K) = ((n + 1 : ℕ) : K) := by
          exact_mod_cast Nat.add_comm 1 n
        rw [hcomm]

theorem cnfMulPow_spec {xs : Cnf} (hxs : cnfSorted F xs) (f : NONote) :
    cnfSorted F (cnfMulPow xs f) ∧ cnfVal F (cnfMulPow xs f) = cnfVal F xs * (ω : K) ^ f.repr := by
  cases xs with
  | nil => exact ⟨⟨trivial, trivial⟩, (zero_mul _).symm⟩
  | cons hd t =>
    rcases hd with ⟨o, e⟩
    have ho := cnfSorted_head_opt_wf hxs
    unfold cnfMulPow
    split_ifs with hfpos
    · have hfpos' : (0 : K) < f.repr := hfpos
      refine ⟨cnfSorted_cons ho ⟨trivial, trivial⟩ (fun _ _ _ h => by cases h), ?_⟩
      rw [cnfVal_cons, cnfVal, add_zero]
      have hexp : optExp F o (e + f) = optExp F o e + f.repr := by
        cases o <;> simp only [optExp, NONote.repr_add, add_assoc]
      rw [hexp, opow_add]
      obtain ⟨n, hn⟩ := cnfVal_le_mul_len F hxs (α := optExp F o e) le_rfl
      have hge : (ω : K) ^ (optExp F o e) ≤ cnfVal F ((o, e) :: t) := by
        rw [cnfVal_cons]
        exact le_self_add
      have hle' : cnfVal F ((o, e) :: t) ≤ (ω : K) ^ (optExp F o e) * ((n + 1 : ℕ) : K) :=
        hn.trans (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) _)
      apply le_antisymm
      · exact mul_le_mul_left hge _
      · calc cnfVal F ((o, e) :: t) * (ω : K) ^ f.repr
            ≤ ((ω : K) ^ optExp F o e * ((n + 1 : ℕ) : K)) * (ω : K) ^ f.repr :=
              mul_le_mul_left hle' _
          _ = (ω : K) ^ optExp F o e * (((n + 1 : ℕ) : K) * (ω : K) ^ f.repr) := mul_assoc _ _ _
          _ = (ω : K) ^ optExp F o e * (ω : K) ^ f.repr := by
              rw [nat_succ_mul_opow_omega hfpos' n]
    · have hfr : f.repr = 0 := nonote_eq_zero_of_not_pos hfpos
      rw [hfr, opow_zero, mul_one]
      exact ⟨hxs, rfl⟩

theorem scriptToCnf_spec (g : Jumps T F) (d : ℕ) (kids : Fin d → Expr)
    (hk : ∀ i, (kids i).WF F) (s : Script) :
    cnfSorted F (scriptToCnf d kids s) ∧
    cnfVal F (scriptToCnf d kids s) =
      eval (rates d (fun i => if h : i < d then (kids ⟨i, h⟩).val F else 0)) s := by
  induction s with
  | nil => exact ⟨⟨trivial, trivial⟩, rfl⟩
  | say p =>
    unfold scriptToCnf eval rates
    split_ifs with hp
    · refine ⟨cnfSorted_cons (hk ⟨p, hp⟩) ⟨trivial, trivial⟩ (fun _ _ _ h => by cases h), ?_⟩
      rw [cnfVal_cons, cnfVal, add_zero]
      simp only [optExp, dif_pos hp]
      have h0 : (0 : NONote).repr = 0 := rfl
      rw [h0, add_zero, (kids ⟨p, hp⟩).val_eps g]
    · refine ⟨cnfSorted_cons trivial ⟨trivial, trivial⟩ (fun _ _ _ h => by cases h), ?_⟩
      rw [cnfVal_cons, cnfVal, add_zero]
      simp only [optExp]
      have h0 : (0 : NONote).repr = 0 := rfl
      rw [h0, opow_zero]
  | seq s t ihs iht =>
    obtain ⟨hs, hvs⟩ := ihs
    obtain ⟨ht, hvt⟩ := iht
    obtain ⟨hsa, hva⟩ := cnfAdd_spec g hs ht
    exact ⟨hsa, hva.trans (by rw [hvs, hvt]; rfl)⟩
  | loop s t ihs _ =>
    obtain ⟨hs, hvs⟩ := ihs
    obtain ⟨hsm, hvm⟩ := cnfMulPow_spec hs (cnf t)
    refine ⟨hsm, ?_⟩
    rw [scriptToCnf, hvm, hvs, cnf_exact, eval, up, rep_ord]

/-- Compiler soundness: `v.toExpr n` is well-formed and evaluates to `v.rank (stage F n)`. -/
theorem Mixed.toExpr_spec (g : Jumps T F) (v : Mixed) :
    ∀ n : ℕ, (v.toExpr n).WF F ∧ (v.toExpr n).val F = v.rank (stage F n) := by
  induction v with
  | seed =>
    intro n
    exact ⟨trivial, rfl⟩
  | raise t ih =>
    intro n
    obtain ⟨hwf, hval⟩ := ih (n + 1)
    refine ⟨hwf, ?_⟩
    rw [Mixed.toExpr, hval, Mixed.rank_raise, stage_succ]
  | move p q d kids w ihp ihq ihk =>
    intro n
    obtain ⟨hwp, hvp⟩ := ihp n
    obtain ⟨hwq, hvq⟩ := ihq n
    have hwk : ∀ i, ((kids i).toExpr n).WF F := fun i => (ihk i n).1
    have hvk : ∀ i, ((kids i).toExpr n).val F = (kids i).rank (stage F n) := fun i => (ihk i n).2
    obtain ⟨hwc, hvc⟩ := scriptToCnf_spec g d (fun i => (kids i).toExpr n) hwk (read d w)
    refine ⟨⟨hwp, hwq, hwc.1, hwc.2⟩, ?_⟩
    have jn := support g n
    have hq1 : (1 : K) ≤ q.rank (stage F n) :=
      strong.le.trans ((Mixed.rooted q).1 jn)
    have hkpos : ∀ i < d,
        (0 : K) < Four.val (stage F n) (Diagram.fill (.atom 0) (fun j => (kids j).shape) i) := by
      intro i hi
      rw [Diagram.fill, dif_pos hi]
      exact (zero_lt_one.trans strong).trans_le ((Mixed.rooted (kids ⟨i, hi⟩)).1 jn)
    have hrank :
        (Mixed.move p q d kids w).rank (stage F n) =
          sectionAfter (stage F n) (p.rank (stage F n)) (q.rank (stage F n))
            (amount (Four.val (stage F n) ∘ Diagram.fill (.atom 0) (fun i => (kids i).shape)) d w) := by
      rw [Mixed.rank, Mixed.shape, Four.val, if_neg (by decide : (2 : Fin 4) ≠ 3),
        Four.plug_val, weighted_val hkpos]
      change sectionAfter (stage F n) (p.rank (stage F n)) (max 1 (q.rank (stage F n))) _ = _
      rw [max_eq_right hq1]
    have hrate :
        rates d (fun i => if h : i < d then ((kids ⟨i, h⟩).toExpr n).val F else 0) =
          rates d (Four.val (stage F n) ∘ Diagram.fill (.atom 0) (fun i => (kids i).shape)) := by
      funext i
      unfold rates
      split_ifs with hi
      · simp only [Function.comp_apply, Diagram.fill, dif_pos hi]
        exact hvk ⟨i, hi⟩
      · rfl
    change sectionAfter (stage F n) ((p.toExpr n).val F) ((q.toExpr n).val F)
        (cnfVal F (scriptToCnf d (fun i => (kids i).toExpr n) (read d w))) = _
    rw [hvp, hvq, hvc, hrate, hrank]
    rfl

/-! ## Part 4: Main theorems on `Mixed.cmp` -/

namespace Mixed

/-- **Main theorem:** `Mixed.cmp` decides exact rank comparison (`<`, `=`, `>`)
for all `Mixed` diagrams across every supported base `g : Jumps T F`. -/
theorem cmp_spec (g : Jumps T F) (u v : Mixed) :
    Ordering.Compares (u.cmp v) (u.rank F) (v.rank F) := by
  obtain ⟨huw, huv⟩ := u.toExpr_spec g 0
  obtain ⟨hvw, hvv⟩ := v.toExpr_spec g 0
  have h := cmpExpr_spec g huw hvw
  rw [huv, hvv] at h
  exact h

theorem cmp_lt_iff (g : Jumps T F) (u v : Mixed) :
    u.cmp v = .lt ↔ u.rank F < v.rank F := by
  have h := cmp_spec g u v
  cases hc : u.cmp v <;> rw [hc] at h <;> dsimp [Ordering.Compares] at h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) (by rw [h]; exact lt_irrefl _)
  · exact iff_of_false (by decide) (lt_asymm h)

theorem cmp_eq_iff (g : Jumps T F) (u v : Mixed) :
    u.cmp v = .eq ↔ u.rank F = v.rank F := by
  have h := cmp_spec g u v
  cases hc : u.cmp v <;> rw [hc] at h <;> dsimp [Ordering.Compares] at h
  · exact iff_of_false (by decide) (ne_of_lt h)
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) (ne_of_gt h)

theorem cmp_gt_iff (g : Jumps T F) (u v : Mixed) :
    u.cmp v = .gt ↔ v.rank F < u.rank F := by
  have h := cmp_spec g u v
  cases hc : u.cmp v <;> rw [hc] at h <;> dsimp [Ordering.Compares] at h
  · exact iff_of_false (by decide) (lt_asymm h)
  · exact iff_of_false (by decide) (by rw [h]; exact lt_irrefl _)
  · exact iff_of_true rfl h

theorem exactLt_iff (g : Jumps T F) (u v : Mixed) :
    u.exactLt v = true ↔ u.rank F < v.rank F := by
  simp only [exactLt, beq_iff_eq, cmp_lt_iff g]

theorem exactEq_iff (g : Jumps T F) (u v : Mixed) :
    u.exactEq v = true ↔ u.rank F = v.rank F := by
  simp only [exactEq, beq_iff_eq, cmp_eq_iff g]

/-- **Base-invariance:** strict rank order on `Mixed` diagrams is completely
independent of the choice of supported base `(T, F)`. -/
theorem rank_lt_base_invariant (g₁ : Jumps T F) (g₂ : Jumps S G) (u v : Mixed) :
    u.rank F < v.rank F ↔ u.rank G < v.rank G :=
  (cmp_lt_iff g₁ u v).symm.trans (cmp_lt_iff g₂ u v)

/-- **Base-invariance:** rank equality on `Mixed` diagrams is completely
independent of the choice of supported base `(T, F)`. -/
theorem rank_eq_base_invariant (g₁ : Jumps T F) (g₂ : Jumps S G) (u v : Mixed) :
    u.rank F = v.rank F ↔ u.rank G = v.rank G :=
  (cmp_eq_iff g₁ u v).symm.trans (cmp_eq_iff g₂ u v)

/-- **Literal Qi tape comparison:** `Mixed.cmp` decides exact `<`, `=`, `>` on
the actual `HasRankRaw` ranks of legal compiled Qi tapes. -/
theorem raw_cmp_spec (g : Jumps T F) {u v : Mixed} (hu : u.legal) (hv : v.legal)
    {α β : K} (hα : HasRankRaw (u.tape T) α) (hβ : HasRankRaw (v.tape T) β) :
    Ordering.Compares (u.cmp v) α β := by
  rw [hasRankRaw_unique hα (literal g u hu).2, hasRankRaw_unique hβ (literal g v hv).2]
  exact cmp_spec g u v

/-- **Unconditional well-foundedness:** the executable strict order
`Mixed.exactLt` is well-founded (witnessed via `epsilon_jump`). -/
theorem exactLt_wf : WellFounded (fun u v : Mixed => u.exactLt v = true) := by
  have hsub : Subrelation (fun u v : Mixed => u.exactLt v = true)
      (InvImage (· < ·) (fun u : Mixed => u.rank (fun x => ε_ x))) := fun h =>
    (exactLt_iff epsilon_jump _ _).mp h
  exact hsub.wf (InvImage.wf _ wellFounded_lt)

/-- Compatibility with the structural WQO covering `Mixed.Cover`. -/
theorem Cover.cmp_ne_gt {u v : Mixed} (h : Cover u v) : u.cmp v ≠ .gt := by
  intro hgt
  have hlt := (cmp_gt_iff epsilon_jump u v).mp hgt
  exact (h.mono epsilon_jump).not_gt hlt

/-! ## Part 5: Concrete executable equal-grade witnesses -/

/-- Two grade-1 diagrams: `g1a` has word `[]` (`c = 0`), `g1b` has word `[0]` (`c = 1`). -/
def g1a : Mixed := .move .seed .seed 0 Fin.elim0 []
def g1b : Mixed := .move .seed .seed 0 Fin.elim0 [0]

/-- Two distinct grade-1 diagrams with **equal** rank:
`g1eq1 = sectionAfter F g1a seed 0`, `g1eq2 = sectionAfter F seed g1eq1 0`.
Since `seed < g1a`, `Diag seed F g1eq1 = g1eq1`, so `sectionAfter F seed g1eq1 0 = g1eq1`. -/
def g1eq1 : Mixed := .move g1a .seed 0 Fin.elim0 []
def g1eq2 : Mixed := .move .seed g1eq1 0 Fin.elim0 []

/-- Three distinct grade-2 diagrams with different outer stages (`0` vs `1`):
`g2raise = raise g1a` (stage 1, grade 2) vs
`g2eq = move seed g2raise 0 Fin.elim0 []` (stage 0, grade 2, **equal** rank!) vs
`g2gt = move seed g2raise 0 Fin.elim0 [0]` (stage 0, grade 2, **strictly larger** rank!). -/
def g2raise : Mixed := .raise g1a
def g2eq : Mixed := .move .seed g2raise 0 Fin.elim0 []
def g2gt : Mixed := .move .seed g2raise 0 Fin.elim0 [0]

theorem example_g1_grades : g1a.grade = 1 ∧ g1b.grade = 1 := by decide
theorem example_g1_lt : g1a.cmp g1b = .lt := by decide
theorem example_g1_eq_grades : g1eq1.grade = 1 ∧ g1eq2.grade = 1 := by decide
theorem example_g1_eq : g1eq1.cmp g1eq2 = .eq := by decide
theorem example_g2_grades : g2raise.grade = 2 ∧ g2eq.grade = 2 ∧ g2gt.grade = 2 := by decide
theorem example_g2_eq : g2raise.cmp g2eq = .eq := by decide
theorem example_g2_lt : g2raise.cmp g2gt = .lt := by decide

/-- Consequence on actual ordinal ranks: distinct equal-grade diagrams `g1eq1` and `g1eq2`
have identical rank for every supported base `F`. -/
theorem example_g1_eq_rank (g : Jumps T F) : g1eq1.rank F = g1eq2.rank F :=
  (cmp_eq_iff g g1eq1 g1eq2).mp example_g1_eq

/-- Distinct equal-grade diagrams with different outer stages (`0` vs `1`) can be
equal (`g2raise = g2eq`) or strictly ordered (`g2raise < g2gt`) uniformly over all `F`. -/
theorem example_g2_ranks (g : Jumps T F) :
    g2raise.rank F = g2eq.rank F ∧ g2raise.rank F < g2gt.rank F :=
  ⟨(cmp_eq_iff g g2raise g2eq).mp example_g2_eq,
   (cmp_lt_iff g g2raise g2gt).mp example_g2_lt⟩

end Mixed

end

#print axioms Mixed.cmp_spec
#print axioms Mixed.cmp_lt_iff
#print axioms Mixed.cmp_eq_iff
#print axioms Mixed.cmp_gt_iff
#print axioms Mixed.rank_lt_base_invariant
#print axioms Mixed.rank_eq_base_invariant
#print axioms Mixed.raw_cmp_spec
#print axioms Mixed.exactLt_wf
#print axioms Mixed.Cover.cmp_ne_gt
#print axioms Mixed.example_g1_eq_rank
#print axioms Mixed.example_g2_ranks

end LogicUnity.CrossRepo.PointerCover.Stack

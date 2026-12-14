import LogicUnity.CrossRepo.FiniteArityVeblenCode

/-! Arithmetic on the finitary Veblen notation: Cantor addition `plus`, `ω^·` (`power`),
`1 + c' = c` (`pred1`), the normalized binary value `φ_o(b)` (`phiAt`), and the index
`ι_o(x)` of the least `φ_o`-value above `x` (`iotaAt`). Each has a value theorem.

`iotaAt` reads the coordinate list of an atom against `[o]` with the comparison lemmas
(S1)/(S3) of `FiniteArityVeblen`: a one-coordinate atom `φ_b(y)` with `b < o` defers to
`y`; with `b > o` it is a fixed point of `φ_o`; an atom with two or more coordinates is
compared with `o` itself (it lies below every `φ_o`-value when it is below `o`, equals
`φ_o(0)` when it is `o` and `o` is not normal as `φ_o(0)`, and is a fixed point when it
exceeds `o`). -/
namespace LogicUnity.CrossRepo.FiniteArityVeblenCode

open Ordinal Order Proofs.Dec8 LogicUnity.Lanes.AstraA LogicUnity.CrossRepo.FiniteArityVeblen
open scoped Ordinal

/-! ### Cantor addition -/

def Code.head : Code → Code
  | .zero => .zero
  | .atom l x => .atom l x
  | .node e _ _ => e

def Code.coeff : Code → ℕ
  | .zero => 1
  | .atom .. => 1
  | .node _ n _ => n

def Code.tail : Code → Code
  | .zero => .zero
  | .atom .. => .zero
  | .node _ _ r => r

def Code.weight : Code → ℕ
  | .zero => 0
  | .atom .. => 1
  | .node e _ r => e.weight + r.weight + 1

theorem tail_weight_lt {t : Code} (ne : t ≠ .zero) : t.tail.weight < t.weight := by
  cases t <;> simp_all [Code.tail, Code.weight]

structure View (t : Code) : Prop where
  head_ok : t.head.Good
  tail_ok : t.tail.Good
  coeff_pos : 0 < t.coeff
  tail_lt : eval t.tail < ω ^ eval t.head
  shape : eval t = ω ^ eval t.head * t.coeff + eval t.tail

theorem view {t : Code} (ok : t.Good) (ne : t ≠ .zero) : View t := by
  cases t with
  | zero => exact (ne rfl).elim
  | atom l x =>
    refine ⟨ok, good_zero, Nat.one_pos, ?_, ?_⟩
    · rw [Code.tail, eval_zero]; exact opow_pos _ omega0_pos
    · simp only [Code.head, Code.coeff, Code.tail, eval_zero, Nat.cast_one, mul_one, add_zero]
      exact (eps_atom (pre_of_good ok)).symm
  | node e n r =>
    obtain ⟨ge, gr, n0, lo, -⟩ := good_node.1 ok
    exact ⟨ge, gr, n0, lo, eval_node e n r⟩

theorem View.pow_le {t : Code} (v : View t) : ω ^ eval t.head ≤ eval t :=
  v.shape ▸ omega_term_ge_head _ v.coeff_pos _

theorem View.lt_pow {t : Code} (v : View t) {e : O} (h : eval t.head < e) : eval t < ω ^ e := by
  rw [v.shape]
  exact (omega_term_lt_next_head _ _ v.tail_lt).trans_le
    ((Ordinal.isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt h))

def makeNode (e : Code) (n : ℕ) (r : Code) : Code :=
  if e.isAtom && decide (n = 1 ∧ r = .zero) then e else .node e n r

theorem makeNode_spec {e r : Code} {n : ℕ} (he : e.Good) (hr : r.Good) (n0 : 0 < n)
    (bound : eval r < ω ^ eval e) :
    (makeNode e n r).Good ∧ eval (makeNode e n r) = ω ^ eval e * n + eval r := by
  unfold makeNode
  split
  next yes =>
    simp only [Bool.and_eq_true, isAtom_iff, decide_eq_true_eq] at yes
    obtain ⟨ae, rfl, rfl⟩ := yes
    cases e with
    | atom l x =>
      refine ⟨he, ?_⟩
      rw [eval_zero, Nat.cast_one, mul_one, add_zero]
      exact (eps_atom (pre_of_good he)).symm
    | _ => exact False.elim ae
  next no =>
    refine ⟨good_node.2 ⟨he, hr, n0, bound, fun yes => no ?_⟩, eval_node e n r⟩
    simp only [Bool.and_eq_true, isAtom_iff, decide_eq_true_eq]
    exact yes

def plus (x y : Code) : Code :=
  if _ : x = .zero then y else
    if y = .zero then x else if less x.head y.head then y else
      if x.head = y.head then makeNode y.head (x.coeff + y.coeff) y.tail
      else makeNode x.head x.coeff (plus x.tail y)
termination_by x.weight
decreasing_by exact tail_weight_lt (by assumption)

theorem plus_spec (x y : Code) (hx : x.Good) (hy : y.Good) :
    (plus x y).Good ∧ eval (plus x y) = eval x + eval y := by
  rw [plus]
  split
  next x0 =>
    subst x
    exact ⟨hy, by rw [eval_zero, zero_add]⟩
  next x0 =>
    split
    next y0 =>
      subst y
      exact ⟨hx, by rw [eval_zero, add_zero]⟩
    next y0 =>
      have X := view hx x0
      have Y := view hy y0
      split
      next lt =>
        have so := X.lt_pow ((less_spec X.head_ok Y.head_ok).1 lt)
        exact ⟨hy, ((isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _).add_eq_right_of_le
          so Y.pow_le).symm⟩
      next no =>
        split
        next same =>
          have r := makeNode_spec (n := x.coeff + y.coeff) Y.head_ok Y.tail_ok
            (by have := X.coeff_pos; omega) Y.tail_lt
          refine ⟨r.1, ?_⟩
          have h : eval x.head = eval y.head := congrArg eval same
          have absorb : eval x.tail + eval y = eval y :=
            (isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _).add_eq_right_of_le
              (h ▸ X.tail_lt) Y.pow_le
          rw [r.2, X.shape, add_assoc, absorb, Y.shape, h, ← add_assoc, Nat.cast_add, mul_add]
        next ne =>
          have yx : eval y.head < eval x.head := by
            by_contra! notLt
            rcases notLt.eq_or_lt with e | lt
            · exact ne ((eq_spec X.head_ok Y.head_ok).1 e)
            · exact no ((less_spec X.head_ok Y.head_ok).2 lt)
          have small := Y.lt_pow yx
          obtain ⟨vr, er⟩ := plus_spec x.tail y X.tail_ok hy
          have below : eval (plus x.tail y) < ω ^ eval x.head := by
            rw [er]
            exact (isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _) X.tail_lt small
          obtain ⟨v, e⟩ := makeNode_spec X.head_ok vr X.coeff_pos below
          refine ⟨v, ?_⟩
          rw [e, er, X.shape, add_assoc]
termination_by x.weight
decreasing_by exact tail_weight_lt (by assumption)

/-! ### Small constants -/

def one : Code := .node .zero 1 .zero
def two : Code := .node .zero 2 .zero

theorem one_spec : one.Good ∧ eval one = 1 := by
  refine ⟨good_node.2 ⟨good_zero, good_zero, Nat.one_pos, ?_, by simp [Code.IsAtom]⟩, ?_⟩
  · rw [eval_zero]; exact opow_pos _ omega0_pos
  · simp [one, eval_node, eval_zero]

theorem two_spec : two.Good ∧ eval two = 2 := by
  refine ⟨good_node.2 ⟨good_zero, good_zero, by omega, ?_, by simp [Code.IsAtom]⟩, ?_⟩
  · rw [eval_zero]; exact opow_pos _ omega0_pos
  · simp [two, eval_node, eval_zero]

theorem one_ne_zero' : one ≠ .zero := by simp [one]
theorem two_ne_zero' : two ≠ .zero := by simp [two]

theorem succ_spec {y : Code} (hy : y.Good) :
    (plus y one).Good ∧ eval (plus y one) = eval y + 1 := by
  have := plus_spec y one hy one_spec.1
  rwa [one_spec.2] at this

theorem eval_pos_good {t : Code} (h : t.Good) (nz : t ≠ .zero) : 0 < eval t :=
  eval_pos_of_pre (pre_of_good h) nz

/-! ### `1 + c' = c` -/

def pred1 : Code → Code
  | .node .zero n _ => if n ≤ 1 then .zero else .node .zero (n-1) .zero
  | c => c

theorem pred1_spec {c : Code} (h : c.Good) (hc : c ≠ .zero) :
    (pred1 c).Good ∧ 1 + eval (pred1 c) = eval c ∧ (pred1 c = .zero ↔ eval c = 1) := by
  have big : ∀ v : O, ω ≤ v → 1 + v = v := fun v hv => one_add_of_omega0_le hv
  have epsBig : ∀ v : O, 0 < v → (ω : O) ^ v = v → ω ≤ v := fun v pos fix =>
    (omega0_lt_epsilon 0).le.trans (epsilon_zero_le_of_omega0_opow_le fix.le)
  cases c with
  | zero => exact (hc rfl).elim
  | atom l x =>
    have fix := eps_atom (pre_of_good h)
    have hw := epsBig _ (eval_pos_good h hc) fix
    refine ⟨h, big _ hw, ?_⟩
    simp only [pred1, reduceCtorEq, false_iff]
    intro e; rw [e] at hw; exact absurd hw (not_le.2 one_lt_omega0)
  | node e n r =>
    obtain ⟨he, hr, hn, hlt, hno⟩ := good_node.1 h
    by_cases e0 : e = .zero
    · subst e0
      have r0 : r = .zero := by
        have : eval r < 1 := by simpa [eval_zero] using hlt
        exact (eval_eq_zero_iff (pre_of_good hr)).1 (Order.lt_one_iff.mp this)
      subst r0
      have val : eval (.node .zero n .zero) = (n : O) := by simp [eval_node, eval_zero]
      by_cases n1 : n ≤ 1
      · have : n = 1 := by omega
        subst this
        simp only [pred1, le_refl, if_true]
        refine ⟨good_zero, ?_, ?_⟩ <;> simp [eval_node, eval_zero]
      · have good : (Code.node .zero (n-1) .zero).Good :=
          good_node.2 ⟨good_zero, good_zero, by omega, by simp [eval_zero], by simp [Code.IsAtom]⟩
        refine ⟨by simp only [pred1, if_neg n1]; exact good, ?_, ?_⟩
        · simp only [pred1, if_neg n1]
          rw [val]
          have v2 : eval (.node .zero (n-1) .zero) = ((n-1 : ℕ) : O) := by simp [eval_node, eval_zero]
          rw [v2, ← Nat.cast_one, ← Nat.cast_add]
          congr 1; omega
        · simp only [pred1, if_neg n1, reduceCtorEq, false_iff, val]
          intro e; exact n1 (by exact_mod_cast e.le)
    · have pe : 0 < eval e := eval_pos_good he e0
      have hw : ω ≤ eval (.node e n r) := by
        rw [eval_node]
        calc ω = ω ^ (1 : O) := (opow_one _).symm
          _ ≤ ω ^ eval e := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 pe)
          _ ≤ ω ^ eval e * n := le_mul_left _ (by exact_mod_cast hn)
          _ ≤ _ := le_self_add
      have p : pred1 (.node e n r) = .node e n r := by
        cases e with
        | zero => exact (e0 rfl).elim
        | _ => rfl
      rw [p]
      refine ⟨h, big _ hw, ?_⟩
      simp only [reduceCtorEq, false_iff]
      intro e; rw [e] at hw; exact absurd hw (not_le.2 one_lt_omega0)

/-! ### The binary Veblen value `φ_o(b)`, normalized -/

theorem eval_single (o b : Code) : eval (.atom [o] b) = veblen (eval o) (eval b) := by
  rw [eval_atom]
  rfl

def phiAt (o b : Code) : Code :=
  if valid (.atom [o] b) then .atom [o] b else if less b o then o else b

theorem phiAt_spec {o b : Code} (ho : o.Good) (o0 : o ≠ .zero) (hb : b.Good) :
    (phiAt o b).Good ∧ eval (phiAt o b) = veblen (eval o) (eval b) := by
  unfold phiAt
  have pre : (Code.atom [o] b).Pre := ⟨fun c hc => by simp at hc; exact hc ▸ ho, hb, o0⟩
  split
  next v =>
    exact ⟨(valid_iff _).1 v, eval_single o b⟩
  next nv =>
    have notGood : ¬ (Code.atom [o] b).Good := fun g => nv ((valid_iff _).2 g)
    have le_o : eval o ≤ veblen (eval o) (eval b) := left_le_veblen _ _
    have le_b : eval b ≤ veblen (eval o) (eval b) := right_le_veblen _ _
    have notNF : ¬ (eval o < veblen (eval o) (eval b) ∧ eval b < veblen (eval o) (eval b)) := by
      rintro ⟨h1, h2⟩
      apply notGood
      refine good_atom.2 ⟨pre.1, hb, o0, fun c hc => ?_, by rw [eval_single]; exact h2⟩
      simp at hc; subst hc; rw [eval_single]; exact h1
    split
    next lt =>
      have blt := (less_spec hb ho).1 lt
      refine ⟨ho, ?_⟩
      by_contra ne
      exact notNF ⟨lt_of_le_of_ne le_o ne, blt.trans_le le_o⟩
    next nlt =>
      have ob : eval o ≤ eval b := not_lt.1 (fun h => nlt ((less_spec hb ho).2 h))
      refine ⟨hb, ?_⟩
      by_contra ne
      apply notNF
      refine ⟨?_, lt_of_le_of_ne le_b ne⟩
      exact ob.trans_lt (lt_of_le_of_ne le_b ne)

/-! ### `ι_o(x)`: least `β` with `x < φ_o(β)` -/

def iotaAt (o : Code) : Code → Code
  | .zero => .zero
  | .node e _ _ => iotaAt o e
  | .atom M y =>
    match M with
    | [] => .zero
    | [b] => if b = o then plus y one else if less b o then iotaAt o y else plus (.atom [b] y) one
    | b :: c :: M => if less (.atom (b :: c :: M) y) o then .zero
      else if Code.atom (b :: c :: M) y = o then one
      else plus (.atom (b :: c :: M) y) one
termination_by x => sizeOf x
decreasing_by all_goals (simp_wf <;> omega)

theorem veblen_eps {o : O} (ho : 0 < o) (β : O) : (ω : O) ^ veblen o β = veblen o β := by
  rw [← veblen_zero_apply]
  exact veblen_veblen_of_lt ho β

/-- (S3) against a single coordinate, for atoms with at least two coordinates. -/
theorem lt_veblen_long {a : O} (ha : 0 < a) {P : List O} (hP : P ≠ []) (y o β : O) :
    V F (a :: P) y < veblen o β ↔ V F (a :: P) y < o ∨ V F (a :: P) y < β ∨
      ((o = V F (a :: P) y ∨ β = V F (a :: P) y) ∧
        ¬(if o = V F (a :: P) y then β = 0 else β = V F (a :: P) y)) := by
  set x := V F (a :: P) y with hx
  have xpos : 0 < x := V_pos F_normal F_pos _ _
  obtain ⟨k, hk⟩ : ∃ k, P.length = k + 1 := ⟨P.length - 1, by
    cases P with
    | nil => exact (hP rfl).elim
    | cons _ _ => simp⟩
  have pad : veblen o β = V F (0 :: (List.replicate k 0 ++ [o])) β := by
    rw [← List.cons_append, ← List.replicate_succ, V_pad F_normal F_pos]
    rfl
  have len : P.length = (List.replicate k 0 ++ [o]).length := by simp [hk]
  rw [pad, lt_of_lexGt F_normal F_pos ha len y β, ← hx, E_zeros xpos.ne']
  have z1 : (∃ d ∈ List.replicate k 0 ++ [o], x < d) ↔ x < o := by
    constructor
    · rintro ⟨d, hd, lt⟩
      rcases List.mem_append.mp hd with hd | hd
      · rw [(List.mem_replicate.mp hd).2] at lt; exact (not_lt_zero lt).elim
      · simp at hd; exact hd ▸ lt
    · intro h; exact ⟨o, by simp, h⟩
  have z2 : (∃ d ∈ List.replicate k 0 ++ [o], d = x) ↔ o = x := by
    constructor
    · rintro ⟨d, hd, eq⟩
      rcases List.mem_append.mp hd with hd | hd
      · rw [(List.mem_replicate.mp hd).2] at eq; exact (xpos.ne' eq.symm).elim
      · simp at hd; exact hd ▸ eq
    · intro h; exact ⟨o, by simp, h⟩
  rw [z1, z2]
  simp only [E, List.not_mem_nil, false_implies, implies_true, true_and]

theorem iotaAt_spec {o : Code} (ho : o.Good) (o0 : o ≠ .zero) : ∀ (x : Code), x.Good →
    (iotaAt o x).Good ∧ ∀ β : O, (eval x < veblen (eval o) β ↔ eval (iotaAt o x) ≤ β)
  | .zero, _ => by
    refine ⟨by rw [iotaAt]; exact good_zero, fun β => ?_⟩
    rw [iotaAt, eval_zero]
    exact iff_of_true (veblen_pos) zero_le
  | .node e n r, h => by
    obtain ⟨ge, gr, n0, lo, -⟩ := good_node.1 h
    obtain ⟨g, s⟩ := iotaAt_spec ho o0 e ge
    rw [iotaAt]
    refine ⟨g, fun β => ?_⟩
    rw [← s β, eval_node]
    have opos : 0 < eval o := eval_pos_good ho o0
    have fix := veblen_eps opos β
    constructor
    · intro lt
      exact lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans (omega_term_ge_head _ n0 _)) lt
    · intro lt
      have pe : (ω : O) ^ eval e < veblen (eval o) β := by
        rw [← fix]; exact (isNormal_opow one_lt_omega0).strictMono lt
      have closed : IsPrincipal (· + ·) (veblen (eval o) β) := fix ▸ isPrincipal_add_omega0_opow _
      have mul : ∀ k : ℕ, (ω : O) ^ eval e * k < veblen (eval o) β := by
        intro k
        induction k with
        | zero => simp [veblen_pos]
        | succ k ih =>
          rw [Nat.cast_succ, mul_add, mul_one]
          exact closed ih pe
      exact closed (mul n) (lo.trans pe)
  | .atom M y, h => by
    obtain ⟨gM, gy, hM, nM, ny⟩ := good_atom.1 h
    have opos : 0 < eval o := eval_pos_good ho o0
    cases M with
    | nil => exact hM.elim
    | cons b M' =>
      have gb := gM b (by simp)
      have bpos : 0 < eval b := eval_pos_good gb hM
      cases M' with
      | nil =>
        have hx : eval (.atom [b] y) = veblen (eval b) (eval y) := eval_single b y
        rw [iotaAt]
        split_ifs with hbo hlt
        · -- `x = φ_o(y)`
          subst hbo
          obtain ⟨g, v⟩ := succ_spec gy
          refine ⟨g, fun β => ?_⟩
          rw [hx, v, veblen_lt_veblen_iff_right, Order.add_one_le_iff]
        · -- `b < o`: defer to `y`
          obtain ⟨g, s⟩ := iotaAt_spec ho o0 y gy
          refine ⟨g, fun β => ?_⟩
          have blt := (less_spec gb ho).1 hlt
          have S1 := lt_of_lexLt F_normal F_pos blt (P := []) (Q := []) rfl (eval y) β
          rw [← s β, hx]
          change V F [eval b] (eval y) < V F [eval o] β ↔ _
          rw [S1]
          simp only [List.not_mem_nil, false_implies, implies_true, true_and]
          exact Iff.rfl
        · -- `b > o`: a fixed point of `φ_o`
          have ob : eval o < eval b := by
            rcases lt_trichotomy (eval o) (eval b) with h1 | h1 | h1
            · exact h1
            · exact (hbo ((eq_spec gb ho).1 h1.symm)).elim
            · exact (hlt ((less_spec gb ho).2 h1)).elim
          obtain ⟨g, v⟩ := succ_spec h
          refine ⟨g, fun β => ?_⟩
          have S3 := lt_of_lexGt F_normal F_pos ob (P := []) (Q := []) rfl (eval y) β
          rw [v, Order.add_one_le_iff, hx]
          change V F [eval b] (eval y) < V F [eval o] β ↔ _
          rw [S3]
          simp only [List.not_mem_nil, false_and, exists_false, false_or, E]
          constructor
          · rintro (h1 | ⟨h1, h2⟩)
            · exact h1
            · exact (h2 h1).elim
          · intro h1; exact Or.inl h1
      | cons c M'' =>
        have hx : eval (.atom (b :: c :: M'') y) =
            V F (eval b :: (c :: M'').map eval) (eval y) := by rw [eval_atom]; rfl
        have L := lt_veblen_long bpos (P := (c :: M'').map eval) (by simp) (eval y) (eval o)
        rw [← hx] at L
        rw [iotaAt]
        split_ifs with hlt heq
        · refine ⟨good_zero, fun β => ?_⟩
          rw [eval_zero]
          exact iff_of_true ((L β).2 (Or.inl ((less_spec h ho).1 hlt))) zero_le
        · subst heq
          refine ⟨one_spec.1, fun β => ?_⟩
          rw [one_spec.2, L β, Order.one_le_iff_pos, pos_iff_ne_zero]
          simp only [lt_irrefl, true_or, true_and, if_true, false_or]
          constructor
          · rintro (h1 | h1)
            · exact (zero_le.trans_lt h1).ne'
            · exact h1
          · intro h1; exact Or.inr h1
        · have ox : eval o < eval (.atom (b :: c :: M'') y) := by
            rcases lt_trichotomy (eval o) (eval (.atom (b :: c :: M'') y)) with h1 | h1 | h1
            · exact h1
            · exact (heq ((eq_spec h ho).1 h1.symm)).elim
            · exact (hlt ((less_spec h ho).2 h1)).elim
          obtain ⟨g, v⟩ := succ_spec h
          refine ⟨g, fun β => ?_⟩
          rw [v, Order.add_one_le_iff, L β]
          have ne : eval o ≠ eval (.atom (b :: c :: M'') y) := ox.ne
          simp only [not_lt.2 ox.le, false_or, ne, if_false]
          constructor
          · rintro (h1 | ⟨h1, h2⟩)
            · exact h1
            · exact (h2 h1).elim
          · intro h1; exact Or.inl h1
termination_by x => sizeOf x
decreasing_by all_goals (simp_wf <;> omega)

theorem iotaAt_least {o x : Code} (ho : o.Good) (o0 : o ≠ .zero) (hx : x.Good) :
    IsLeast {β | eval x < veblen (eval o) β} (eval (iotaAt o x)) :=
  ⟨((iotaAt_spec ho o0 x hx).2 _).2 le_rfl, fun _ h => ((iotaAt_spec ho o0 x hx).2 _).1 h⟩

end LogicUnity.CrossRepo.FiniteArityVeblenCode

#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.plus_spec
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.pred1_spec
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.phiAt_spec
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenCode.iotaAt_spec

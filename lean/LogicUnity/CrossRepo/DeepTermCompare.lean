import LogicUnity.CrossRepo.DeepItemsRank
import LogicUnity.CrossRepo.EffectiveFiniteVeblen

/-! # A computable comparison on the ε-fragment of the DeepItems grammar (component 6)

`DeepItems.Term.eval` is noncomputable: values are built from operator hierarchies
(`Hier`, `Delta`, `it`, `deepStem`). This file gives, for one fragment of the grammar,
a computable normal form `nf : Term z → Code` into the finite-Veblen notation of
`EffectiveFiniteVeblen` (whose strict order `less` is executable and proved correct),
and proves that it computes the value: `cv (nf t) = t.eval.val`.

**The fragment `InF`.** Terms built from `nil`, `node` and `unit`, in which every
forest is built from `nil` and `node` only (no marker `mark`, no copy head `copy`, no
foreign block `omega`, no pair `om`/`kf`). Items may nest arbitrarily inside kids and
under units, so values reach every ε-nesting `ε_{ε_{…}}`; they lie below `ζ₀ = φ(2,0)`.

**The closed form.** For a node-only forest `l` of value `c`, the forest operator is
`Hier (action 0) c` (`forest_op`). With `ι(x)` the index of the least ε-number above `x`
(computed by `iota`), `Hier (action 0) c x` is
* `x + ω^x` when `c = 0`,
* `ε_{ι(x)}` when `c = 1`,
* `ε_{ι(x) + ω^{c'}}` when `c = 1 + c'` with `c' ≥ 1`.

The comparison `cmp` is `EffectiveFiniteVeblen.less` on normal forms. Theorem
`cmp_spec`: on the fragment, `cmp t u = compare t.eval.val u.eval.val`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.EffectiveFiniteVeblen (Code less plus power plus_spec power_spec
  semantic_lt_and_eq eval_pos)

abbrev O := Ordinal.{0}

/-- The value of a notation. -/
scoped notation "cv" => LogicUnity.CrossRepo.EffectiveFiniteVeblen.eval

/-! ## 1. Code-level operations -/

/-- The notation `1`. -/
def one : Code := .node .zero 1 .zero

theorem one_good : one.Good := by
  refine ⟨trivial,trivial,Nat.one_pos,?_,?_⟩
  · simp [EffectiveFiniteVeblen.eval]
  · simp [Code.IsAtom]

theorem one_val : cv one = 1 := by simp [one,EffectiveFiniteVeblen.eval]

/-- The index of the least ε-number strictly above the value. -/
def iota : Code → Code
  | .zero => .zero
  | .node e _ _ => iota e
  | .atom 0 i => plus i one
  | .atom (n+1) i => plus (.atom (n+1) i) one

/-- `ε_` of a notation, normalized: an atom of level ≥ 1 is already an ε-number. -/
def epsAt : Code → Code
  | .atom (n+1) i => .atom (n+1) i
  | i => .atom 0 i

/-- `c'` with `1 + c' = c`, for `c ≥ 1`. -/
def pred1 : Code → Code
  | .node .zero n _ => if n ≤ 1 then .zero else .node .zero (n-1) .zero
  | c => c

/-- The value of `Hier (action 0) c x`. -/
def hstep (c x : Code) : Code :=
  if c = .zero then plus x (power x)
  else if pred1 c = .zero then epsAt (iota x)
  else epsAt (plus (iota x) (power (pred1 c)))

/-! ## 2. Semantics of the code operations -/

theorem atom_zero_val (i : Code) : cv (.atom 0 i) = ε_ (cv i) := by
  change veblen (((0:ℕ):O)+1) _ = _
  simp

theorem atom_succ_eps (n : ℕ) (j : Code) :
    ε_ (cv (.atom (n+1) j)) = cv (.atom (n+1) j) := by
  change veblen 1 (veblen (((n+1:ℕ):O)+1) (cv j)) = veblen (((n+1:ℕ):O)+1) (cv j)
  apply veblen_veblen_of_lt
  have : (1:O) < ((n+1:ℕ):O)+1 := by
    rw [← Nat.cast_succ]; exact_mod_cast (by omega : 1 < n+1+1)
  exact this

theorem epsAt_spec {i : Code} (h : i.Good) : (epsAt i).Good ∧ cv (epsAt i) = ε_ (cv i) := by
  cases i with
  | zero => exact ⟨⟨trivial,trivial⟩,atom_zero_val _⟩
  | node e n r => exact ⟨⟨h,trivial⟩,atom_zero_val _⟩
  | atom n j =>
    cases n with
    | zero => exact ⟨⟨h,le_rfl⟩,atom_zero_val _⟩
    | succ n => exact ⟨h,(atom_succ_eps n j).symm⟩

/-- Fixed points of `ω^·` strictly above `y`. -/
def Above (y : O) : Set O := {θ | y < θ ∧ ω^θ = θ}

theorem eps_range {θ : O} (h : ω^θ = θ) : ∃ γ, ε_ γ = θ := by
  have : θ ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    rw [Order.lt_one_iff.mp hb, veblen_zero_apply, h]
  exact this

theorem least_above_eps (a : O) : IsLeast (Above (ε_ a)) (ε_ (a+1)) := by
  refine ⟨⟨(veblen_right_strictMono 1) (lt_add_one a),omega0_opow_epsilon _⟩,?_⟩
  rintro θ ⟨hlt,hfix⟩
  obtain ⟨γ,rfl⟩ := eps_range hfix
  have : a < γ := (veblen_right_strictMono 1).lt_iff_lt.mp hlt
  exact (veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt this)

theorem least_above_zero : IsLeast (Above 0) (ε_ 0) := by
  refine ⟨⟨epsilon_pos 0,omega0_opow_epsilon _⟩,?_⟩
  rintro θ ⟨_,hfix⟩
  exact epsilon_zero_le_of_omega0_opow_le hfix.le

/-- The ε-numbers above `ω^e·n + r` are those above `e`. -/
theorem above_node {e r : O} {n : ℕ} (hn : 0 < n) (hr : r < ω^e) :
    Above (ω^e*n+r) = Above e := by
  ext θ
  constructor
  · rintro ⟨hlt,hfix⟩
    refine ⟨?_,hfix⟩
    have h1 : e ≤ ω^e := right_le_opow e one_lt_omega0
    have h2 : ω^e ≤ ω^e*n := le_mul_left (ω^e) (by exact_mod_cast hn)
    exact (h1.trans (h2.trans le_self_add)).trans_lt hlt
  · rintro ⟨hlt,hfix⟩
    refine ⟨?_,hfix⟩
    have h1 : ω^e*n+r < ω^(e+1) := by
      rw [opow_add_one]
      calc ω^e*n+r < ω^e*n+ω^e := (add_lt_add_iff_left _).2 hr
        _ = ω^e*((n+1:ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
        _ < ω^e*ω := (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 (natCast_lt_omega0 _)
    have h2 : ω^(e+1) ≤ ω^θ := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hlt)
    rw [hfix] at h2
    exact h1.trans_le h2

theorem iota_spec : ∀ x : Code, x.Good →
    (iota x).Good ∧ IsLeast (Above (cv x)) (ε_ (cv (iota x)))
  | .zero, _ => ⟨trivial,least_above_zero⟩
  | .node e n r, h => by
    obtain ⟨he,_,hn,hr,_⟩ := h
    obtain ⟨g,l⟩ := iota_spec e he
    refine ⟨g,?_⟩
    change IsLeast (Above (ω^cv e*n+cv r)) _
    rw [above_node hn hr]
    exact l
  | .atom 0 i, h => by
    have hi : i.Good := h.1
    obtain ⟨g,v⟩ := plus_spec i one hi one_good
    refine ⟨g,?_⟩
    show IsLeast (Above (cv (.atom 0 i))) (ε_ (cv (plus i one)))
    rw [v,one_val,atom_zero_val]
    exact least_above_eps _
  | .atom (n+1) j, h => by
    obtain ⟨g,v⟩ := plus_spec (.atom (n+1) j) one h one_good
    refine ⟨g,?_⟩
    show IsLeast (Above (cv (.atom (n+1) j))) (ε_ (cv (plus (.atom (n+1) j) one)))
    rw [v,one_val]
    have e := atom_succ_eps n j
    have l := least_above_eps (cv (.atom (n+1) j))
    rwa [e] at l

theorem pred1_spec {c : Code} (h : c.Good) (hc : c ≠ .zero) :
    (pred1 c).Good ∧ 1 + cv (pred1 c) = cv c ∧ (pred1 c = .zero ↔ cv c = 1) := by
  have big : ∀ v : O, ω ≤ v → 1 + v = v := fun v hv => one_add_of_omega0_le hv
  cases c with
  | zero => exact (hc rfl).elim
  | atom n i =>
    have fix : (ω:O)^cv (.atom n i) = cv (.atom n i) :=
      FiniteVeblenReflection.family_power n _
    have hw : ω ≤ cv (.atom n i) :=
      (omega0_lt_epsilon 0).le.trans (epsilon_zero_le_of_omega0_opow_le fix.le)
    refine ⟨h,big _ hw,?_⟩
    simp only [pred1, reduceCtorEq, false_iff]
    intro e; rw [e] at hw; exact absurd hw (not_le.2 one_lt_omega0)
  | node e n r =>
    obtain ⟨he,hr,hn,hlt,_⟩ := h
    by_cases e0 : e = .zero
    · subst e0
      have r0 : r = .zero := by
        have : cv r < 1 := by simpa [EffectiveFiniteVeblen.eval] using hlt
        exact ((semantic_lt_and_eq r .zero hr trivial).2).mp (Order.lt_one_iff.mp this)
      subst r0
      have val : cv (.node .zero n .zero) = (n:O) := by simp [EffectiveFiniteVeblen.eval]
      by_cases n1 : n ≤ 1
      · have : n = 1 := by omega
        subst this
        simp only [pred1, le_refl, if_true]
        refine ⟨trivial, ?_, ?_⟩ <;> simp [EffectiveFiniteVeblen.eval]
      · have good : (Code.node .zero (n-1) .zero).Good :=
          ⟨trivial,trivial,by omega,by simp [EffectiveFiniteVeblen.eval],by simp [Code.IsAtom]⟩
        refine ⟨by simp only [pred1,if_neg n1]; exact good,?_,?_⟩
        · simp only [pred1,if_neg n1]
          rw [val]
          have v2 : cv (.node .zero (n-1) .zero) = ((n-1:ℕ):O) := by
            simp [EffectiveFiniteVeblen.eval]
          rw [v2,← Nat.cast_one,← Nat.cast_add]
          congr 1; omega
        · simp only [pred1,if_neg n1,reduceCtorEq,false_iff,val]
          intro e; exact n1 (by exact_mod_cast e.le)
    · have pe : 0 < cv e := eval_pos he e0
      have hw : ω ≤ cv (.node e n r) := by
        change ω ≤ ω^cv e*n+cv r
        calc ω = ω^(1:O) := (opow_one _).symm
          _ ≤ ω^cv e := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 pe)
          _ ≤ ω^cv e*n := le_mul_left _ (by exact_mod_cast hn)
          _ ≤ _ := le_self_add
      have p : pred1 (.node e n r) = .node e n r := by
        cases e with
        | zero => exact (e0 rfl).elim
        | _ => rfl
      rw [p]
      refine ⟨⟨he,hr,hn,hlt,‹_›⟩,big _ hw,?_⟩
      simp only [reduceCtorEq,false_iff]
      intro e; rw [e] at hw; exact absurd hw (not_le.2 one_lt_omega0)

/-! ## 3. The hierarchy over `action 0` in closed form -/

theorem a0_exp : ∀ x : O, x < action 0 x := fun x => lt_add_of_pos_right x (opow_pos _ omega0_pos)

theorem J1_exp : ∀ x : O, x < Hier (action 0) 1 x := lt_Hier a0_exp 1

/-- The least ε-number above `x` is `Hier (action 0) 1 x`. -/
theorem J1_least (x : O) : IsLeast (Above x) (Hier (action 0) 1 x) :=
  (calibrates 0).nextFixed x

theorem hier_closed_eps (c' ι : O) :
    Hier (Hier (action 0) 1) c' (ε_ ι) = ε_ (ι + ω^c') :=
  ladder_level1 c' ι

theorem hstep_spec {c x : Code} (hc : c.Good) (hx : x.Good) :
    (hstep c x).Good ∧ cv (hstep c x) = Hier (action 0) (cv c) (cv x) := by
  unfold hstep
  by_cases c0 : c = .zero
  · subst c0
    rw [if_pos rfl]
    obtain ⟨pg,pv⟩ := power_spec hx
    obtain ⟨g,v⟩ := plus_spec x (power x) hx pg
    refine ⟨g,?_⟩
    rw [v,pv]
    show _ = Hier (action 0) 0 (cv x)
    rw [Hier_zero]
    rfl
  rw [if_neg c0]
  obtain ⟨g1,e1,z1⟩ := pred1_spec hc c0
  obtain ⟨gi,li⟩ := iota_spec x hx
  have J : Hier (action 0) 1 (cv x) = ε_ (cv (iota x)) := (J1_least (cv x)).unique li
  rw [← e1, ← Hier_add a0_exp]
  by_cases p0 : pred1 c = .zero
  · rw [if_pos p0]
    obtain ⟨g,v⟩ := epsAt_spec gi
    refine ⟨g,?_⟩
    rw [v,p0]
    change _ = Hier (Hier (action 0) 1) 0 (cv x)
    rw [Hier_zero,J]
  · rw [if_neg p0]
    have pos : 0 < cv (pred1 c) := eval_pos g1 p0
    obtain ⟨pg,pv⟩ := power_spec g1
    obtain ⟨sg,sv⟩ := plus_spec (iota x) (power (pred1 c)) gi pg
    obtain ⟨g,v⟩ := epsAt_spec sg
    refine ⟨g,?_⟩
    rw [v,sv,pv,← Hier_absorb J1_exp _ (Order.one_le_iff_pos.2 pos),J,hier_closed_eps]

/-! ## 4. The fragment and its normal form -/

/-- The fragment: `nil`, `node`, `unit`; forests are node-only. -/
def InF : Term z → Bool
  | .nil => true
  | .node i k => InF i && InF k
  | .unit i l => InF i && InF l
  | _ => false

/-- The normal form of a fragment term (`zero` outside the fragment). -/
def nf : Term z → Code
  | .nil => .zero
  | .node i k => plus (nf i) (power (nf k))
  | .unit i l => hstep (nf l) (nf i)
  | _ => .zero

/-- **Value theorem.** On the fragment, the normal form is a valid notation whose value
is the term's value; a forest's operator is the hierarchy over `action 0` at its value. -/
theorem nf_spec : ∀ {z} (t : Term z), InF t = true →
    (nf t).Good ∧ cv (nf t) = t.eval.val ∧
      (z = .forest → t.eval.op = Hier (action 0) t.eval.val) := by
  intro z t
  induction t with
  | nil =>
    intro _
    refine ⟨trivial,rfl,fun _ => ?_⟩
    change action 0 = Hier (action 0) 0
    rw [Hier_zero]
  | node i k hi hk =>
    intro h
    simp only [InF,Bool.and_eq_true] at h
    obtain ⟨gi,vi,oi⟩ := hi h.1
    obtain ⟨gk,vk,_⟩ := hk h.2
    obtain ⟨pg,pv⟩ := power_spec gk
    obtain ⟨g,v⟩ := plus_spec (nf i) (power (nf k)) gi pg
    refine ⟨g,?_,fun hz => ?_⟩
    · change cv (plus (nf i) (power (nf k))) = i.eval.val + ω^k.eval.val
      rw [v,pv,vi,vk]
    · change Hier i.eval.op (ω^k.eval.val) = Hier (action 0) (i.eval.val + ω^k.eval.val)
      rw [oi hz]
      funext x
      exact Hier_add a0_exp _ _ _
  | unit i l hi hl =>
    intro h
    simp only [InF,Bool.and_eq_true] at h
    obtain ⟨gi,vi,_⟩ := hi h.1
    obtain ⟨gl,vl,ol⟩ := hl h.2
    obtain ⟨g,v⟩ := hstep_spec gl gi
    refine ⟨g,?_,fun hz => absurd hz (by decide)⟩
    change cv (hstep (nf l) (nf i)) = l.eval.op i.eval.val
    rw [v,ol rfl,vl,vi]
  | mark => intro h; simp [InF] at h
  | copy => intro h; simp [InF] at h
  | omega => intro h; simp [InF] at h
  | om => intro h; simp [InF] at h
  | kf => intro h; simp [InF] at h

theorem nf_good {t : Term z} (h : InF t = true) : (nf t).Good := (nf_spec t h).1
theorem nf_val {t : Term z} (h : InF t = true) : cv (nf t) = t.eval.val := (nf_spec t h).2.1

/-! ## 5. The comparison -/

/-- Three-way comparison of notations. -/
def cmpCode (a b : Code) : Ordering :=
  if less a b then .lt else if a = b then .eq else .gt

/-- **The computable comparison** of two fragment terms. -/
def cmp (t u : Term z) : Ordering := cmpCode (nf t) (nf u)

/-- Comparison on all terms of a zone, `none` outside the fragment. -/
def cmp? (t u : Term z) : Option Ordering :=
  if InF t && InF u then some (cmp t u) else none

theorem cmpCode_spec {a b : Code} (ha : a.Good) (hb : b.Good) :
    cmpCode a b = compare (cv a) (cv b) := by
  have s := semantic_lt_and_eq a b ha hb
  have s' := semantic_lt_and_eq b a hb ha
  unfold cmpCode
  by_cases l : less a b = true
  · rw [if_pos l, (compare_lt_iff_lt).2 (s.1.mp l)]
  · rw [if_neg l]
    have nl : ¬ cv a < cv b := fun h => l (s.1.mpr h)
    by_cases e : a = b
    · subst e; rw [if_pos rfl, compare_eq_iff_eq.2 rfl]
    · rw [if_neg e]
      have ne : cv a ≠ cv b := fun h => e (s.2.mp h)
      exact ((compare_gt_iff_gt).2 (lt_of_le_of_ne (not_lt.1 nl) ne.symm)).symm

/-- **Correctness.** On the fragment, `cmp` is the comparison of values. -/
theorem cmp_spec {t u : Term z} (ht : InF t = true) (hu : InF u = true) :
    cmp t u = compare t.eval.val u.eval.val := by
  unfold cmp
  rw [cmpCode_spec (nf_good ht) (nf_good hu),nf_val ht,nf_val hu]

theorem cmp?_spec (t u : Term z) :
    cmp? t u = if InF t && InF u then some (compare t.eval.val u.eval.val) else none := by
  unfold cmp?
  by_cases h : (InF t && InF u) = true
  · rw [if_pos h,if_pos h]
    simp only [Bool.and_eq_true] at h
    rw [cmp_spec h.1 h.2]
  · rw [if_neg h,if_neg h]

/-- Rank comparison of the literal patterns of fragment roots: the computable `cmp`
decides how the exact ranks of `t.rows` and `u.rows` compare. -/
theorem cmp_rank {t u : Roots} (ht : InF t = true) (hu : InF u = true) {α β : O}
    (ha : LogicUnity.TrackA.Raw.HasRankRaw t.rows α)
    (hb : LogicUnity.TrackA.Raw.HasRankRaw u.rows β) :
    cmp t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha,(Term.rank_iff u β).1 hb]
  exact cmp_spec ht hu

end LogicUnity.CrossRepo.DeepTermCompare

#print axioms LogicUnity.CrossRepo.DeepTermCompare.iota_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare.hstep_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare.nf_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare.cmp_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare.cmp_rank

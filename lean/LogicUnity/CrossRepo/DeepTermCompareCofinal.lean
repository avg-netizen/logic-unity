import LogicUnity.CrossRepo.DeepTermCompare
import LogicUnity.CrossRepo.RawCallOrder

/-! # Notation-level cofinality on the ε-fragment (component 6, template of A-R992 §2)

For the fragment `InF` of `DeepTermCompare` this file supplies the three ingredients of
the lower-bounds template (`I1-LOWER-BOUNDS-draft.md` §2):

* (R1) the notation: `EffectiveFiniteVeblen.Code` restricted to valid codes, with the
  executable order `less` (`CodeLT`);
* (R2) the map: `nf : Roots → Code`, computable;
* (R3) cofinality: `cofinal` — every valid code below `nf x` is dominated by `nf y` for
  a fragment root `y` reached from `x.rows` by a nonempty chain of literal calls
  (`rawStep`). The chain is the one exposed by `Move.raw`, `Lim.raw` and the leaf rule.

`acc_code_of_acc_rows` then turns accessibility of `x.rows` in the literal call relation
into accessibility of `nf x` in the code order (the transfer of
`RankLowerBounds.acc_notation_of_acc_calls`, along transitive call chains).

`wo_L0_of_tower_ranked`: if the tower patterns `(root (tw n)).rows` are ranked (call
trees accessible), the code order is well-founded on all codes whose atoms have level 0,
i.e. on the standard ε-notation for the ordinals below ζ₀ = φ(2,0). This is the ζ₀
analogue of `RankLowerBounds.wo_onote_of_forests_ranked` (ε₀).

Caveat (as in `RankLowerBounds`): `less` is proved correct through ordinal values, so the
conclusions are also provable directly in Lean. The content is the route: call-tree
accessibility, computable maps, and a cofinality lemma whose statement mentions only
syntax, codes and `less`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body Cursor Placed)
open LogicUnity.CrossRepo.EffectiveFiniteVeblen (Code less semantic_lt_and_eq)
open LogicUnity.Lanes.AstraA3 (emptyRegs)

/-! ## 1. Closure of the fragment under the term steps -/

theorem rep_inF {h : Term z → Term z} (hh : ∀ j, InF j = true → InF (h j) = true) :
    ∀ (n : ℕ) {i : Term z}, InF i = true → InF (Term.rep h n i) = true := by
  intro n
  induction n with
  | zero => intro i hi; exact hi
  | succ n ih => intro i hi; rw [Term.rep_succ]; exact hh _ (ih hi)

theorem move_inF {s : Items} {t u : Term z} (h : Term.Move s t u) (ht : InF t = true) :
    InF u = true := by
  induction h with
  | node h ih =>
    simp only [InF,Bool.and_eq_true] at ht ⊢; exact ⟨ht.1,ih ht.2⟩
  | unit h ih =>
    simp only [InF,Bool.and_eq_true] at ht ⊢; exact ⟨ht.1,ih ht.2⟩
  | unit0 =>
    simp only [InF,Bool.and_eq_true] at ht ⊢; exact ⟨ht.1,ht.1⟩
  | mark | mark0 | copy | deep | om | kf => simp [InF] at ht

theorem lim_inF {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) (ht : InF t = true) :
    ∀ m, InF (f m) = true := by
  induction h with
  | node h ih =>
    intro m; simp only [InF,Bool.and_eq_true] at ht ⊢; exact ⟨ht.1,ih ht.2 m⟩
  | unit h ih =>
    intro m; simp only [InF,Bool.and_eq_true] at ht ⊢; exact ⟨ht.1,ih ht.2 m⟩
  | nodeLeaf i k =>
    intro m
    simp only [InF,Bool.and_eq_true] at ht
    exact rep_inF (fun j hj => by simp only [InF,Bool.and_eq_true]; exact ⟨hj,ht.2.1⟩) _ ht.1
  | unitLeaf i l =>
    intro m
    simp only [InF,Bool.and_eq_true] at ht
    exact rep_inF (fun j hj => by simp only [InF,Bool.and_eq_true]; exact ⟨hj,ht.2.1⟩) _ ht.1
  | mark | markLeaf | deep | copyLeaf | omega => simp [InF] at ht

/-! ## 2. Term steps are literal call chains -/

/-- `y.rows` is reached from `x.rows` by a nonempty chain of literal calls. -/
def TermCall (x y : Roots) : Prop := Relation.TransGen (StepR rawStep) y.rows x.rows

/-- The root cursor. -/
def c0 : Cursor := ⟨[],emptyRegs⟩

theorem rows_eq (t : Roots) : t.rows = c0.read t := by
  simp [Term.rows,Cursor.read,Cursor.extra,Cursor.start,Cursor.front,base,c0]

theorem c0_placed : Placed .roots .nil c0 := by
  refine ⟨?_,by simp,by simp,by simp,by simp⟩
  have h3 := c0.start_ge
  change 0 < c0.start ∧ 0 < c0.start ∧ 0 < c0.start ∧ 0 < c0.start
  omega

theorem c0_stable : Stable c0.front := by
  change Stable (base ++ [])
  exact stable_of_local (by decide)

theorem moves_chain : ∀ {n : ℕ} {p q : Pat}, moves n p = some q →
    Relation.ReflTransGen (StepR rawStep) q p
  | 0, p, q, h => by obtain rfl := Option.some.inj h; exact .refl
  | n+1, p, q, h => by
    simp only [moves] at h
    split at h
    · rename_i hk
      cases hM : M p with
      | none => rw [hM] at h; simp at h
      | some p' =>
        rw [hM] at h
        have step : StepR rawStep p' p := ⟨0,by simp [rawStep,hk,hM]⟩
        exact (moves_chain h).tail step
    · simp at h

theorem moves_chain_pos {n : ℕ} {p q : Pat} (hn : 0 < n) (h : moves n p = some q) :
    Relation.TransGen (StepR rawStep) q p := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  simp only [moves] at h
  split at h
  · rename_i hk
    cases hM : M p with
    | none => rw [hM] at h; simp at h
    | some p' =>
      rw [hM] at h
      have step : StepR rawStep p' p := ⟨0,by simp [rawStep,hk,hM]⟩
      exact Relation.TransGen.tail' (moves_chain h) step
  · simp at h

theorem leaf_call (i : Roots) : TermCall (.node i .nil) i := by
  unfold TermCall
  rw [rows_eq,rows_eq,Cursor.read_leaf]
  refine .single ⟨0,?_⟩
  have hc : Raw.case (base ++ c0.extra i.word ++ [nodeRow 0 (c0.addr i.word)]) = .successor := by
    rw [case_node,if_pos rfl]
  change rawStep (base ++ c0.extra i.word ++ [nodeRow 0 (c0.addr i.word)]) 0 = _
  simp only [rawStep,hc,if_pos]
  rw [List.dropLast_concat]
  rfl

theorem move_call {x u : Roots} (h : Term.Move .nil x u) : TermCall x u := by
  obtain ⟨n,hn,hM⟩ := h.raw c0_placed c0_stable
  unfold TermCall
  rw [rows_eq,rows_eq]
  exact moves_chain_pos hn hM

theorem lim_call {x : Roots} {f : ℕ → Roots} (h : Term.Lim x f) (m : ℕ) :
    TermCall x (f (m+1)) := by
  obtain ⟨n,Q,hM,hk,hE⟩ := h.raw c0 c0_placed c0_stable
  unfold TermCall
  rw [rows_eq,rows_eq]
  have step : StepR rawStep (c0.read (f (m+1))) Q := ⟨m,by simp [rawStep,hk,hE]⟩
  exact Relation.TransGen.head' step (moves_chain hM)

/-! ## 3. Cofinality (R3) -/

theorem roots_plain : Term.Plain .roots := by
  simp [Term.Plain, LogicUnity.Lanes.AstraA3.Term.Plain]

/-- **Notation-level cofinality.** Every valid code below `nf x` is dominated by `nf y`
for some fragment root `y` called from `x`. -/
theorem cofinal (x : Roots) (hx : InF x = true) (a : Code) (ha : a.Good)
    (lt : less a (nf x) = true) :
    ∃ y : Roots, InF y = true ∧ TermCall x y ∧ cv a ≤ cv (nf y) := by
  have alt : cv a < x.eval.val := by
    rw [← nf_val hx]; exact ((semantic_lt_and_eq a _ ha (nf_good hx)).1).mp lt
  rcases Term.classify .nil x with rfl | ⟨i,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
  · exact absurd alt (by simp [Term.eval])
  · have hi : InF i = true := by simp only [InF,Bool.and_eq_true] at hx; exact hx.1
    refine ⟨i,hi,leaf_call i,?_⟩
    rw [nf_val hi]
    rw [Term.node_leaf_val] at alt
    exact Order.lt_add_one_iff.mp alt
  · have hu := move_inF hm hx
    refine ⟨u,hu,move_call hm,?_⟩
    rw [nf_val hu,← (hm.agree.1 roots_plain)]
    exact alt.le
  · have conv := hl.converges.1 roots_plain
    rw [← conv.2] at alt
    obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.mp alt
    have hf := lim_inF hl hx (m+1)
    exact ⟨f (m+1),hf,lim_call hl m,by rw [nf_val hf]; exact hm.le⟩

/-! ## 4. Transfer: ranked rows give an accessible notation -/

/-- The executable order on valid codes. -/
def CodeLT (a b : Code) : Prop := a.Good ∧ b.Good ∧ less a b = true

theorem acc_of_le {a b : Code} (ha : a.Good) (hb : b.Good) (le : cv a ≤ cv b)
    (h : Acc CodeLT b) : Acc CodeLT a := by
  rcases le.lt_or_eq with lt | eq
  · exact h.inv ⟨ha,hb,((semantic_lt_and_eq a b ha hb).1).mpr lt⟩
  · rwa [((semantic_lt_and_eq a b ha hb).2).mp eq]

/-- **Transfer (R1–R3 assembled).** If the literal call tree of `x.rows` is well-founded,
the code order below `nf x` is well-founded. -/
theorem acc_code_of_acc_rows (x : Roots) (hx : InF x = true)
    (h : Acc (StepR rawStep) x.rows) : Acc CodeLT (nf x) := by
  have H := h.transGen
  suffices ∀ p, Acc (Relation.TransGen (StepR rawStep)) p →
      ∀ x : Roots, InF x = true → x.rows = p → Acc CodeLT (nf x) from this _ H x hx rfl
  intro p hp
  induction hp with
  | intro p _ ih =>
    intro x hx e
    refine .intro _ ?_
    rintro a ⟨ha,_,lt⟩
    obtain ⟨y,hy,call,le⟩ := cofinal x hx a ha lt
    exact acc_of_le ha (nf_good hy) le (ih y.rows (e ▸ call) y hy rfl)

/-! ## 5. The tower and well-foundedness of the ε-notation below ζ₀ -/

/-- Codes whose atoms all have level 0: Cantor normal form over `ε_`. -/
def L0 : Code → Prop
  | .zero => True
  | .node e _ r => L0 e ∧ L0 r
  | .atom n i => n = 0 ∧ L0 i

/-- `tw 0 = nil`, `tw (n+1) = unit nil (node nil (tw n))`: values `0, ε₀, ε_{ε₀}, …`. -/
def tw : ℕ → Items
  | 0 => .nil
  | n+1 => .unit .nil (.node .nil (tw n))

/-- Two root nodes over an Items list (as in `DeepPairs.root`). -/
def root (i : Items) : Roots := .node .nil (.node .nil i)

theorem tw_inF : ∀ n, InF (tw n) = true
  | 0 => rfl
  | n+1 => by simp only [tw,InF,Bool.true_and]; exact tw_inF n

theorem root_inF {i : Items} (h : InF i = true) : InF (root i) = true := by
  simp only [root,InF,Bool.true_and]; exact h

noncomputable def v (n : ℕ) : O := (tw n).eval.val

theorem v_zero : v 0 = 0 := rfl

theorem v_succ (n : ℕ) : v (n+1) = Hier (action 0) (ω^v n) 0 := rfl

theorem e0_eq : Hier (action 0) 1 0 = ε_ 0 := (J1_least 0).unique least_above_zero

theorem v_one : v 1 = ε_ 0 := by
  rw [v_succ,v_zero,opow_zero,e0_eq]

/-- On an ε-number `w`, one more tower level is `ε_w`. -/
theorem hier_eps_index {w : O} (hw : ω^w = w) : Hier (action 0) (ω^w) 0 = ε_ w := by
  have big : ω ≤ w := (omega0_lt_epsilon 0).le.trans (epsilon_zero_le_of_omega0_opow_le hw.le)
  have one : 1 + w = w := one_add_of_omega0_le big
  have pos : 1 ≤ w := (Order.one_le_iff_pos.2 omega0_pos).trans big
  rw [hw]
  conv_lhs => rw [← one]
  rw [← Hier_add a0_exp,← Hier_absorb J1_exp w pos 0,e0_eq,hier_closed_eps,zero_add,hw]

theorem v_eps : ∀ n, 1 ≤ n → ω^v n = v n ∧ v (n+1) = ε_ (v n)
  | 0, h => absurd h (by decide)
  | n+1, _ => by
    have e : ω^v (n+1) = v (n+1) := by
      cases n with
      | zero => rw [v_one]; exact omega0_opow_epsilon 0
      | succ n => rw [(v_eps (n+1) (by omega)).2]; exact omega0_opow_epsilon _
    exact ⟨e,by rw [v_succ (n+1),hier_eps_index e]⟩

theorem v_le_succ (n : ℕ) : v n ≤ v (n+1) := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · rw [v_zero]; exact zero_le
  · rw [(v_eps n pos).2]; exact right_le_veblen 1 _

theorem v_mono : Monotone v := monotone_nat_of_le_succ v_le_succ

/-- Height of a code: nesting depth of atoms. -/
def height : Code → ℕ
  | .zero => 0
  | .node e _ r => max (height e) (height r)
  | .atom _ i => height i + 1

/-- Every level-0 code lies below a tower value. -/
theorem lt_tower : ∀ a : Code, a.Good → L0 a → cv a < v (height a + 1)
  | .zero, _, _ => by
    change (0:O) < v 1
    rw [v_one]; exact epsilon_pos 0
  | .node e n r, h, l => by
    obtain ⟨he,hr,hn,hlt,_⟩ := h
    have k1 : 1 ≤ height (.node e n r) + 1 := by omega
    obtain ⟨fix,_⟩ := v_eps _ k1
    have ie := (lt_tower e he l.1).trans_le
      (v_mono (by simp only [height]; omega : height e + 1 ≤ height (.node e n r) + 1))
    change ω^cv e*n+cv r < _
    calc ω^cv e*n+cv r < ω^cv e*n+ω^cv e := (add_lt_add_iff_left _).2 hlt
      _ = ω^cv e*((n+1:ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
      _ < ω^cv e*ω := (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 _)
      _ = ω^(cv e+1) := (opow_add_one _ _).symm
      _ ≤ ω^v (height (.node e n r) + 1) :=
          opow_le_opow_right omega0_pos (Order.add_one_le_of_lt ie)
      _ = _ := fix
  | .atom 0 i, h, l => by
    have hi : i.Good := h.1
    have ih := lt_tower i hi l.2
    obtain ⟨_,s⟩ := v_eps (height i + 1) (by omega)
    rw [atom_zero_val]
    change _ < v (height i + 1 + 1)
    rw [s]
    exact (veblen_right_strictMono 1) ih
  | .atom (n+1) _, _, l => absurd l.1 (by omega)

theorem root_val (i : Items) : (root i).eval.val = ω^ω^(i.eval.val) := by
  change (0:O) + ω^((0:O) + ω^(i.eval.val)) = _
  simp

/-- **WO of the ε-notation below ζ₀ from ranked tower patterns.** If the literal call trees
of the patterns `(root (tw n)).rows` are well-founded, the executable code order is
well-founded on every valid level-0 code. -/
theorem wo_L0_of_tower_ranked (h : ∀ n, Acc (StepR rawStep) (root (tw n)).rows)
    (a : Code) (ha : a.Good) (l : L0 a) : Acc CodeLT a := by
  let k := height a + 1
  have hx := root_inF (tw_inF k)
  have acc := acc_code_of_acc_rows _ hx (h k)
  apply acc_of_le ha (nf_good hx) _ acc
  rw [nf_val hx,root_val]
  have fix := (v_eps k (by omega)).1
  change cv a ≤ ω^ω^(v k)
  rw [fix,fix]
  exact (lt_tower a ha l).le

/-- The tower patterns are ranked (`Term.rank`), so the route closes unconditionally. -/
theorem wo_L0 (a : Code) (ha : a.Good) (l : L0 a) : Acc CodeLT a :=
  wo_L0_of_tower_ranked (fun _ => raw_calls_accessible (Term.rank _)) a ha l

end LogicUnity.CrossRepo.DeepTermCompare

#print axioms LogicUnity.CrossRepo.DeepTermCompare.cofinal
#print axioms LogicUnity.CrossRepo.DeepTermCompare.acc_code_of_acc_rows
#print axioms LogicUnity.CrossRepo.DeepTermCompare.wo_L0_of_tower_ranked
#print axioms LogicUnity.CrossRepo.DeepTermCompare.wo_L0

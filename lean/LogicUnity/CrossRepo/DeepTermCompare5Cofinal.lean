import LogicUnity.CrossRepo.DeepTermCompare5
import LogicUnity.CrossRepo.DeepTermCompare4Transfer

/-! # `InF5` is closed under calls; computable cofinality and the transfer at S

* `move_inF5`, `lim_inF5`: the fragment is closed under the term moves and limits. The
  only constraint a call can violate is the order of copy depths; a move lowers the depth
  of the last copy body (`copy (bare d) nil ↦ node (bare d) s`) or turns it into a
  node-only body, and a limit repeats it at the same depth.
* `cofinal5`: every normal form below `nf5c x` is dominated by `nf5c y` for a fragment root
  `y` called from `x` (the `cofinal3` template, now over a fragment reaching S).
* `acc_code_of_acc_rows5`, `wo_S_of_bare_ranked5`: ranked `root (bareUnit d)` for all `d`
  gives a well-founded code order on the whole notation below S, with every called root in
  the computable fragment. -/
namespace LogicUnity.CrossRepo.DeepTermCompare5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (TermCall leaf_call move_call lim_call roots_plain root
  root_val)
open LogicUnity.CrossRepo.DeepTermCompare3 (CodeLT3 acc_of_le3)
open LogicUnity.CrossRepo.DeepTermCompare4 (CS bareB bareUnit sup_bareUnit le_root_val)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code less less_spec)

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-! ## 1. Bookkeeping -/

/-- The copy depth of a body. -/
def cbd (t : Term z) : Option ℕ := (nf5 t).cb.map Prod.fst

theorem cbd_node (i : Term z) (k : Term z.under) : cbd (Term.node i k) = cbd i := by
  simp [cbd, nf5, Option.map_map, Function.comp_def]

theorem ok_node (i : Term z) (k : Term z.under) :
    (nf5 (Term.node i k)).ok = ((nf5 i).ok && (nf5 k).ok) := rfl

theorem ok_unit (i : Items) (l : Forest) :
    (nf5 (Term.unit i l)).ok = ((nf5 i).ok && (nf5 l).ok) := rfl

theorem ok_mark (l : Forest) (b : Body) :
    (nf5 (Term.mark l b)).ok = true ↔ (nf5 l).ok = true ∧ (nf5 b).ok = true ∧
      ∀ p, (nf5 b).cb = some p → ((nf5 l).fs.markC p).isSome = true := by
  simp only [nf5]
  split
  next hc => simp [hc]
  next p hc =>
    simp only [Bool.and_eq_true, hc, Option.some.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun _ e => e ▸ h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3 p rfl⟩

theorem fs_mark {l : Forest} {b : Body} {p : ℕ × Code} (hc : (nf5 b).cb = some p) :
    (nf5 (Term.mark l b)).fs = ((nf5 l).fs.markC p).getD dummy := by
  simp only [nf5]
  split
  next hc' => rw [hc] at hc'; cases hc'
  next p' hc' => rw [hc] at hc'; cases hc'; rfl

theorem ok_copy {b : Body} {k : Term .kids} (h : (nf5 (Term.copy b k)).ok = true) :
    k = .nil := by
  cases k with
  | nil => rfl
  | _ => simp [nf5] at h

theorem markC_cs {fs fs' : FS} {p : ℕ × Code} (h : fs.markC p = some fs') :
    ∃ st : CS, fs' = .cs st ∧ st.e = p.1 := by
  cases fs with
  | e3 f emp =>
    cases emp with
    | false => simp [FS.markC] at h
    | true =>
      simp only [FS.markC, Option.some.injEq] at h
      exact ⟨_, h.symm, rfl⟩
  | cs st =>
    simp only [FS.markC, Option.map_eq_some_iff] at h
    obtain ⟨st', h', rfl⟩ := h
    refine ⟨st', rfl, ?_⟩
    unfold CS.add at h'
    split at h'
    next he => cases h'; exact he.symm
    next =>
      split at h'
      next => cases h'; rfl
      next => simp at h'
  | tl st b => simp [FS.markC] at h

theorem markC_le {fs : FS} {p q : ℕ × Code} (h : (fs.markC p).isSome = true) (hq : q.1 ≤ p.1) :
    (fs.markC q).isSome = true := by
  cases fs with
  | e3 f emp => cases emp <;> simp_all [FS.markC]
  | cs st =>
    simp only [FS.markC, Option.isSome_map] at h ⊢
    unfold CS.add at h ⊢
    have hp : p.1 ≤ st.e := by
      split at h
      next he => omega
      next => split at h <;> (simp_all; try omega)
    by_cases e : q.1 = st.e
    · simp [e]
    · have : q.1 < st.e := by omega
      simp [e, this]
  | tl st b => simp [FS.markC] at h

theorem markC_self {st : CS} {p : ℕ × Code} (h : st.e = p.1) : ((FS.cs st).markC p).isSome = true := by
  simp [FS.markC, CS.add, h]

/-- A bare chain of depth `d` has copy depth `d - 1` (or none at `0`). -/
theorem cbd_bd {t : Term z} {d' d : ℕ} (h1 : cbd t = some d') (h2 : (nf5 t).bd = some d) :
    d' + 1 = d := by
  cases t with
  | nil => simp [cbd, nf5] at h1
  | node i k => simp [nf5] at h2
  | copy b k =>
    cases k with
    | nil =>
      simp only [cbd, nf5, Option.map_map] at h1 h2
      cases e : (nf5 b).bd with
      | none => rw [e] at h1; simp at h1
      | some n =>
        rw [e] at h1 h2
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at h1 h2
        omega
    | _ => simp [nf5] at h2
  | mark l b =>
    simp only [nf5] at h2
    split at h2 <;> simp at h2
  | _ => simp [nf5] at h2

/-! ## 2. Closure under moves and limits -/

theorem move_inF5 {s : Items} {t u : Term z} (h : Term.Move s t u) (hs : (nf5 s).ok = true)
    (ht : (nf5 t).ok = true) : (nf5 u).ok = true ∧
      (z = .body → ∀ d', cbd u = some d' → ∃ d, cbd t = some d ∧ d' ≤ d) := by
  induction h with
  | @node s z i k k' h ih =>
    rw [ok_node, Bool.and_eq_true] at ht
    refine ⟨by rw [ok_node, Bool.and_eq_true]; exact ⟨ht.1, (ih rfl ht.2).1⟩, fun _ d' hd => ?_⟩
    rw [cbd_node] at hd ⊢
    exact ⟨d', hd, le_rfl⟩
  | @unit s i l l' h ih =>
    rw [ok_unit, Bool.and_eq_true] at ht
    exact ⟨by rw [ok_unit, Bool.and_eq_true]; exact ⟨ht.1, (ih ht.1 ht.2).1⟩,
      fun hz => absurd hz (by decide)⟩
  | @mark s l b b' h ih =>
    rw [ok_mark] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    obtain ⟨ok', R⟩ := ih hs h2
    refine ⟨(ok_mark l b').2 ⟨h1, ok', fun p' hp' => ?_⟩, fun hz => absurd hz (by decide)⟩
    obtain ⟨d, hd, le⟩ := R rfl p'.1 (by simp [cbd, hp'])
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact markC_le (h3 p hp) le
  | @unit0 s i =>
    rw [ok_unit, Bool.and_eq_true] at ht
    exact ⟨by rw [ok_node, Bool.and_eq_true]; exact ⟨ht.1, ht.1⟩, fun hz => absurd hz (by decide)⟩
  | @mark0 s l =>
    rw [ok_mark] at ht
    exact ⟨by rw [ok_node, Bool.and_eq_true]; exact ⟨ht.1, hs⟩, fun hz => absurd hz (by decide)⟩
  | @copy s b =>
    have hb : (nf5 b).ok = true ∧ (nf5 b).bd.isSome = true := by
      simpa [nf5] using ht
    refine ⟨by rw [ok_node, Bool.and_eq_true]; exact ⟨hb.1, hs⟩, fun _ d' hd => ?_⟩
    rw [cbd_node] at hd
    obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 hb.2
    refine ⟨d, by simp [cbd, nf5, e], ?_⟩
    have := cbd_bd hd e
    omega
  | @deep s b k k' h ih =>
    have := ok_copy ht
    subst this
    exact absurd rfl h.nonempty.1
  | om => simp [nf5] at ht
  | kf => simp [nf5] at ht

theorem rep_ok {h : Term z → Term z} (hh : ∀ j, (nf5 j).ok = true → (nf5 (h j)).ok = true) :
    ∀ (n : ℕ) {i : Term z}, (nf5 i).ok = true → (nf5 (Term.rep h n i)).ok = true := by
  intro n
  induction n with
  | zero => intro i hi; exact hi
  | succ n ih => intro i hi; rw [Term.rep_succ]; exact hh _ (ih hi)

theorem rep_node_cbd (k : Term z.under) :
    ∀ (n : ℕ) (i : Term z), cbd (Term.rep (fun j => Term.node j k) n i) = cbd i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; rw [Term.rep_succ, cbd_node, ih]

/-- A run of markers with the same body after a forest that accepts the first. -/
theorem rep_mark_ok {l : Forest} {b : Body} (hl : (nf5 l).ok = true) (hb : (nf5 b).ok = true)
    (h1 : ∀ p, (nf5 b).cb = some p → ((nf5 l).fs.markC p).isSome = true) :
    ∀ n : ℕ, (nf5 (Term.rep (fun j => Term.mark j b) (n + 1) l)).ok = true ∧
      ∀ p, (nf5 b).cb = some p →
        ∃ st : CS, (nf5 (Term.rep (fun j => Term.mark j b) (n + 1) l)).fs = .cs st ∧ st.e = p.1 := by
  have cs_of : ∀ {l' : Forest}, (∀ p, (nf5 b).cb = some p → ((nf5 l').fs.markC p).isSome = true) →
      ∀ p, (nf5 b).cb = some p → ∃ st : CS, (nf5 (Term.mark l' b)).fs = .cs st ∧ st.e = p.1 := by
    intro l' h p hp
    obtain ⟨fs', e⟩ := Option.isSome_iff_exists.1 (h p hp)
    obtain ⟨st, rfl, he⟩ := markC_cs e
    exact ⟨st, by rw [fs_mark hp, e]; rfl, he⟩
  intro n
  induction n with
  | zero =>
    rw [Term.rep_succ, Term.rep_zero]
    exact ⟨(ok_mark l b).2 ⟨hl, hb, h1⟩, cs_of h1⟩
  | succ n ih =>
    rw [Term.rep_succ]
    obtain ⟨ok', st'⟩ := ih
    have h' : ∀ p, (nf5 b).cb = some p →
        ((nf5 (Term.rep (fun j => Term.mark j b) (n + 1) l)).fs.markC p).isSome = true := by
      intro p hp
      obtain ⟨st, e, he⟩ := st' p hp
      rw [e]; exact markC_self he
    exact ⟨(ok_mark _ b).2 ⟨ok', hb, h'⟩, cs_of h'⟩

theorem lim_inF5 {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) (ht : (nf5 t).ok = true) :
    ∀ m, (nf5 (f m)).ok = true ∧ (z = .body → cbd (f m) = cbd t) := by
  induction h with
  | @node z i k f h ih =>
    intro m
    rw [ok_node, Bool.and_eq_true] at ht
    refine ⟨by rw [ok_node, Bool.and_eq_true]; exact ⟨ht.1, (ih ht.2 m).1⟩, fun _ => ?_⟩
    rw [cbd_node, cbd_node]
  | @unit i l f h ih =>
    intro m
    rw [ok_unit, Bool.and_eq_true] at ht
    exact ⟨by rw [ok_unit, Bool.and_eq_true]; exact ⟨ht.1, (ih ht.2 m).1⟩,
      fun hz => absurd hz (by decide)⟩
  | @mark l b f h ih =>
    intro m
    rw [ok_mark] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    obtain ⟨ok', R⟩ := ih h2 m
    refine ⟨(ok_mark l (f m)).2 ⟨h1, ok', fun p' hp' => ?_⟩, fun hz => absurd hz (by decide)⟩
    have hd : cbd b = some p'.1 := by rw [← R rfl]; simp [cbd, hp']
    obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 hd
    exact markC_le (h3 p hp) e.ge
  | nodeLeaf i k =>
    intro m
    rw [ok_node, Bool.and_eq_true, ok_node, Bool.and_eq_true] at ht
    refine ⟨rep_ok (fun j hj => by rw [ok_node, Bool.and_eq_true]; exact ⟨hj, ht.2.1⟩) _ ht.1,
      fun _ => ?_⟩
    rw [rep_node_cbd, cbd_node]
  | unitLeaf i l =>
    intro m
    rw [ok_unit, Bool.and_eq_true, ok_node, Bool.and_eq_true] at ht
    exact ⟨rep_ok (fun j hj => by rw [ok_unit, Bool.and_eq_true]; exact ⟨hj, ht.2.1⟩) _ ht.1,
      fun hz => absurd hz (by decide)⟩
  | markLeaf l b =>
    intro m
    rw [ok_mark] at ht
    obtain ⟨hl, hnb, h3⟩ := ht
    rw [ok_node, Bool.and_eq_true] at hnb
    have h1 : ∀ p, (nf5 b).cb = some p → ((nf5 l).fs.markC p).isSome = true := by
      intro p hp
      have hc : cbd (Term.node b .nil : Body) = some p.1 := by rw [cbd_node]; simp [cbd, hp]
      obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hc
      exact markC_le (h3 q hq) e.ge
    have p2 : 2 ^ m = (2 ^ m - 1) + 1 := by have := Nat.one_le_two_pow (n := m); omega
    refine ⟨?_, fun hz => absurd hz (by decide)⟩
    show (nf5 (Term.rep _ (2 ^ m) l)).ok = true
    rw [p2]
    exact (rep_mark_ok hl hnb.1 h1 _).1
  | deep h ih =>
    have := ok_copy ht
    subst this
    cases h
  | copyLeaf b k => simp [nf5] at ht
  | omega => simp [nf5] at ht

/-! ## 3. Cofinality through normal forms (R3) -/

/-- **Notation-level cofinality** on `InF5`. -/
theorem cofinal5 (x : Roots) (hx : InF5 x = true) (a : Code) (ha : a.Good)
    (lt : less a (nf5c x) = true) :
    ∃ y : Roots, InF5 y = true ∧ TermCall x y ∧ cv a ≤ cv (nf5c y) := by
  have alt : cv a < x.eval.val := by
    rw [← nf5c_val hx]; exact (less_spec ha (nf5c_good hx)).1 lt
  rcases Term.classify .nil x with rfl | ⟨i, rfl⟩ | ⟨u, hm⟩ | ⟨f, hl⟩
  · exact absurd alt (by simp [Term.eval])
  · have hi : InF5 i = true := by
      simp only [InF5, ok_node, Bool.and_eq_true] at hx; exact hx.1
    refine ⟨i, hi, leaf_call i, ?_⟩
    rw [nf5c_val hi]
    rw [Term.node_leaf_val] at alt
    exact Order.lt_add_one_iff.mp alt
  · have hu : InF5 u = true := (move_inF5 hm rfl hx).1
    refine ⟨u, hu, move_call hm, ?_⟩
    rw [nf5c_val hu, ← (hm.agree.1 roots_plain)]
    exact alt.le
  · have conv := hl.converges.1 roots_plain
    rw [← conv.2] at alt
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp alt
    have hf : InF5 (f (m + 1)) = true := (lim_inF5 hl hx (m + 1)).1
    exact ⟨f (m + 1), hf, lim_call hl m, by rw [nf5c_val hf]; exact hm.le⟩

/-- The same step stated with the executable order only: the witness passes the decidable
test `less (nf5c y) a = false`. -/
theorem cofinal5_code (x : Roots) (hx : InF5 x = true) (a : Code) (ha : a.Good)
    (lt : less a (nf5c x) = true) :
    ∃ y : Roots, InF5 y = true ∧ TermCall x y ∧ less (nf5c y) a = false := by
  obtain ⟨y, hy, c, le⟩ := cofinal5 x hx a ha lt
  refine ⟨y, hy, c, ?_⟩
  cases e : less (nf5c y) a with
  | false => rfl
  | true => exact absurd ((less_spec (nf5c_good hy) ha).1 e) (not_lt.2 le)

/-! ## 4. Transfer -/

/-- **Transfer.** If the literal call tree of `x.rows` is well-founded, the code order below
`nf5c x` is well-founded; every root met is in the computable fragment. -/
theorem acc_code_of_acc_rows5 (x : Roots) (hx : InF5 x = true)
    (h : Acc (StepR rawStep) x.rows) : Acc CodeLT3 (nf5c x) := by
  have H := h.transGen
  suffices ∀ p, Acc (Relation.TransGen (StepR rawStep)) p →
      ∀ x : Roots, InF5 x = true → x.rows = p → Acc CodeLT3 (nf5c x) from this _ H x hx rfl
  intro p hp
  induction hp with
  | intro p _ ih =>
    intro x hx e
    refine .intro _ ?_
    rintro a ⟨ha, _, lt⟩
    obtain ⟨y, hy, call, le⟩ := cofinal5 x hx a ha lt
    exact acc_of_le3 ha (nf5c_good hy) le (ih y.rows (e ▸ call) y hy rfl)

theorem bareB_nf5 : ∀ n, (nf5 (bareB n)).ok = true ∧ (nf5 (bareB n)).bd = some n
  | 0 => ⟨rfl, rfl⟩
  | n+1 => by
    obtain ⟨h1, h2⟩ := bareB_nf5 n
    simp [bareB, nf5, h1, h2]

theorem bareUnit_inF5 (d : ℕ) : InF5 (bareUnit d) = true := by
  obtain ⟨h1, h2⟩ := bareB_nf5 (d+1)
  simp only [InF5, bareUnit, ok_unit, Bool.and_eq_true]
  refine ⟨rfl, (ok_mark _ _).2 ⟨rfl, h1, fun p _ => by cases e : (nf5 (Term.nil : Forest)).fs <;>
    simp_all [nf5, FS.markC]⟩⟩

theorem root_inF5 {i : Items} (h : InF5 i = true) : InF5 (root i) = true := by
  simp only [InF5, root, ok_node, Bool.and_eq_true]
  exact ⟨rfl, rfl, h⟩

/-- **WO of the notation for S from ranked copy-head patterns, through the computable
fragment.** -/
theorem wo_S_of_bare_ranked5 (h : ∀ d, Acc (StepR rawStep) (root (bareUnit d)).rows)
    (a : Code) (ha : a.Good) : Acc CodeLT3 a := by
  have lt := LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_lt_svo a ha
  rw [← sup_bareUnit] at lt
  obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.mp lt
  have hx := root_inF5 (bareUnit_inF5 d)
  have acc := acc_code_of_acc_rows5 _ hx (h d)
  apply acc_of_le3 ha (nf5c_good hx) _ acc
  rw [nf5c_val hx]
  exact (hd.trans_le (le_root_val _)).le

end LogicUnity.CrossRepo.DeepTermCompare5

#print axioms LogicUnity.CrossRepo.DeepTermCompare5.move_inF5
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.lim_inF5
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.cofinal5
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.cofinal5_code
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.acc_code_of_acc_rows5
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.wo_S_of_bare_ranked5

import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fin.VecNotation

/-!
# Order with finitely many sets: coloured words

A linear order with finitely many sets of its elements is a colouring by a finite set C (the colour of x: which of the sets contain x).
A complete pattern "x₀ < … < x_{n-1}, with x_i in these sets and not in the others" is a word over C. `words C`: the calculus of these
patterns, in all linear orders with a colouring.

* `words_occ`: **which words occur is decidable, for every order and every colouring** (Higman's lemma; the program is not given by the
  proof uniformly, it depends on the world through finitely many words).
* `words_least`: in a well-order there are least copies.
* `words_recover`: the maps that carry copies to copies are the increasing maps that keep the colours.
* `words_compare`: **a program that compares names computes the sets**: if the order begins with 0, 1, 2, …, then the set of the n < ω
  with a given colour is computable, provided that there are only two colours. So part 3 fails for every non-computable set.
-/

namespace LogicUnity.CrossRepo.MainBench
open Set

set_option autoImplicit false

universe a b

/-- A linear order with a colouring. -/
structure CW (C : Type) where
  O : Type b
  [ord : LinearOrder O]
  col : O → C

attribute [instance] CW.ord

/-- The calculus of words. -/
def words (C : Type) [Primcodable C] : Level.{b+1, b} where
  Pat := List C
  size := List.length
  size_comp := Computable.list_length
  World := CW.{b} C
  Pt w := w.O
  Copy p w c := StrictMono c ∧ ∀ i, w.col (c i) = p.get i
  Emb w w' g := StrictMono g ∧ ∀ x, w'.col (g x) = w.col x

section Basis
variable {C : Type} [Finite C]

/-- **Finite bases** (from Higman's lemma). -/
theorem basis {U : Set (List C)} (hU : ∀ u ∈ U, ∀ w, u.Sublist w → w ∈ U) : ∃ B : List (List C), ∀ w, w ∈ U ↔ ∃ u ∈ B, u.Sublist w := by
  let M : Set (List C) := {u | u ∈ U ∧ ∀ v ∈ U, v.Sublist u → v = u}
  have hM : M.Finite := by
    have p := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (α := C) (· = ·) (s := Set.univ) (Set.finite_univ.partiallyWellOrderedOn)
    refine IsAntichain.finite_of_partiallyWellOrderedOn (r := List.SublistForall₂ (· = ·)) (fun u hu v hv ne h => ne ?_) (p.mono fun _ _ _ _ => mem_univ _)
    obtain ⟨l, h1, h2⟩ := List.sublistForall₂_iff.mp h
    rw [List.forall₂_eq_eq_eq] at h1
    exact hv.2 u hu.1 (h1 ▸ h2)
  have low (n : ℕ) : ∀ w ∈ U, w.length = n → ∃ u ∈ M, u.Sublist w := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw e
      by_cases k : ∀ v ∈ U, v.Sublist w → v = w
      · exact ⟨w, ⟨hw, k⟩, List.Sublist.refl _⟩
      · push Not at k
        obtain ⟨v, hv, s, ne⟩ := k
        obtain ⟨u, hu, t⟩ := ih v.length (e ▸ lt_of_le_of_ne s.length_le fun e => ne (s.eq_of_length e)) v hv rfl
        exact ⟨u, hu, t.trans s⟩
  refine ⟨hM.toFinset.toList, fun w => ⟨fun hw => ?_, fun ⟨u, hu, s⟩ => ?_⟩⟩
  · obtain ⟨u, hu, s⟩ := low _ w hw rfl
    exact ⟨u, by simpa using hu, s⟩
  · exact hU u (by simpa using hu : u ∈ M).1 w s

variable [Primcodable C]

omit [Finite C] in
/-- A program for "u is a subword". -/
theorem sub_prim [DecidableEq C] (u : List C) : PrimrecPred fun w : List C => u.Sublist w := by
  let st (s : List C) (a : C) : List C := if s.head? = some a then s.tail else s
  have h1 : Primrec fun w : List C => w.foldl st u := by
    have : Primrec₂ fun (_ : List C) (q : List C × C) => st q.1 q.2 :=
      (Primrec.ite (Primrec.eq.comp (Primrec.list_head?.comp (Primrec.fst.comp Primrec.snd)) (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_tail.comp (Primrec.fst.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd))
    exact Primrec.list_foldl .id (.const u) this
  have h2 (w : List C) : ∀ u : List C, w.foldl st u = [] ↔ u.Sublist w := by
    induction w with
    | nil => intro u; simp
    | cons a w ih =>
      intro u
      rw [List.foldl_cons, ih]
      cases u with
      | nil => simp [st]
      | cons b u =>
        by_cases e : b = a
        · subst e; simp [st]
        · have : st (b :: u) a = b :: u := by simp [st, e]
          rw [this]
          exact ⟨fun h => h.cons a, fun h => (List.sublist_cons_iff.mp h).resolve_right fun ⟨r, k, _⟩ => e (List.cons.inj k).1⟩
  exact (Primrec.eq.comp h1 (.const [])).of_eq fun w => h2 w u

/-- Upward closed sets of words are decidable. -/
theorem up_comp {U : Set (List C)} (hU : ∀ u ∈ U, ∀ w, u.Sublist w → w ∈ U) : PrimrecPred fun w => w ∈ U := by
  classical
  obtain ⟨B, hB⟩ := basis hU
  have : PrimrecPred fun w : List C => ∃ u ∈ B, u.Sublist w := by
    clear hB
    induction B with
    | nil => exact (PrimrecPred.of_eq (p := fun _ : List C => False) ⟨inferInstance, .const _⟩ fun w => by simp)
    | cons u B ih => exact ((sub_prim u).or ih).of_eq fun w => by simp
  exact this.of_eq fun w => (hB w).symm

omit [Finite C] in
theorem occ_sub {w : (words C).World} {p q : List C} (h : p.Sublist q) (k : (words C).Occurs q w) : (words C).Occurs p w := by
  obtain ⟨c, hc, e⟩ := k
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  exact ⟨c ∘ f, hc.comp f.strictMono, fun i => (e _).trans (hf i).symm⟩

/-- **Part 1 holds for all orders and all colourings.** -/
theorem words_occ (w : (words C).World) : (words C).Occ w := by
  have := (up_comp (U := {p | ¬ (words C).Occurs p w}) fun u hu v s k => hu (occ_sub s k)).not
  exact (this.of_eq fun p => not_not).computablePred

end Basis

section Parts
variable {C : Type} [Primcodable C]

/-- **Part 2 in well-orders**: greedy copies. -/
theorem words_least (w : (words C).World) [wf : WellFoundedLT w.O] : (words C).Least w := by
  -- by the length, with an additional element
  have key (n : ℕ) : ∀ p : Fin n → C, (∃ c : Fin n → w.O, StrictMono c ∧ ∀ i, w.col (c i) = p i) →
      ∃ c : Fin n → w.O, (StrictMono c ∧ ∀ i, w.col (c i) = p i) ∧ ∀ d : Fin n → w.O, (StrictMono d ∧ ∀ i, w.col (d i) = p i) → c ≤ d := by
    induction n with
    | zero => exact fun p ⟨c, h⟩ => ⟨c, h, fun d _ i => i.elim0⟩
    | succ n ih =>
      rintro p ⟨d, hd, kd⟩
      have res (d : Fin (n+1) → w.O) (h : StrictMono d ∧ ∀ i, w.col (d i) = p i) : StrictMono (Fin.init d : Fin n → w.O) ∧ ∀ i, w.col ((Fin.init d : Fin n → w.O) i) = Fin.init p i :=
        ⟨fun a b l => h.1 (Fin.castSucc_lt_castSucc_iff.mpr l), fun i => h.2 _⟩
      obtain ⟨c, hc, mc⟩ := ih (Fin.init p) ⟨_, res d ⟨hd, kd⟩⟩
      let T : Set w.O := {x | (∀ i, c i < x) ∧ w.col x = p (Fin.last n)}
      have inT (d : Fin (n+1) → w.O) (h : StrictMono d ∧ ∀ i, w.col (d i) = p i) : d (Fin.last n) ∈ T :=
        ⟨fun i => (mc _ (res d h) i).trans_lt (h.1 (Fin.castSucc_lt_last i)), h.2 _⟩
      have hT : T.Nonempty := ⟨_, inT d ⟨hd, kd⟩⟩
      have ht := wf.wf.min_mem T hT
      refine ⟨Fin.snoc c (wf.wf.min T hT), ⟨fun a b => ?_, fun i => ?_⟩, fun d h i => ?_⟩
      · refine Fin.lastCases (fun l => absurd l (Fin.le_last b).not_gt) (fun a => ?_) a
        refine Fin.lastCases (fun _ => ?_) (fun b l => ?_) b
        · rw [Fin.snoc_last, Fin.snoc_castSucc]; exact ht.1 a
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hc.1 (Fin.castSucc_lt_castSucc_iff.mp l)
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; exact ht.2
        · rw [Fin.snoc_castSucc]; exact hc.2 i
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; exact not_lt.mp (wf.wf.not_lt_min T (inT d h))
        · rw [Fin.snoc_castSucc]; exact mc _ (res d h) i
  intro p h
  exact key _ p.get h

omit [Primcodable C] in
theorem gap_fin {O : Type b} [LinearOrder O] (col : O → C) {n : ℕ} {p : Fin n → C} {d : Fin n → O} (h1 : StrictMono d) (h2 : ∀ i, col (d i) = p i)
    (h : ∀ d' : Fin n → O, StrictMono d' → (∀ i, col (d' i) = p i) → d ≤ d') (i : Fin n) {x : O}
    (hx : x < d i) (lo : ∀ j < i, d j < x) : col x ≠ p i := fun e => by
  have := h (Function.update d i x) (fun j k l => ?_) (fun j => ?_) i
  · rw [Function.update_self] at this; exact absurd hx (not_lt.mpr this)
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_of_ne (ne_of_gt l)]; exact hx.trans (h1 l)
    · by_cases hk : k = i
      · subst hk; rw [Function.update_self, Function.update_of_ne hj]; exact lo j l
      · rw [Function.update_of_ne hj, Function.update_of_ne hk]; exact h1 l
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact e
    · rw [Function.update_of_ne hj]; exact h2 j

/-- Between the points of a least copy the colours asked for do not occur. -/
theorem least_gap {w : CW.{b} C} {p : List C} {d : Fin p.length → w.O} (h : (words C).LeastCopy p w d) (i : Fin p.length) {x : w.O}
    (hx : x < d i) (lo : ∀ j < i, d j < x) : w.col x ≠ p.get i :=
  gap_fin w.col h.1.1 h.1.2 (fun d' k1 k2 => h.2 d' ⟨k1, k2⟩) i hx lo

/-- **Part 5.** -/
theorem words_recover (w w' : (words C).World) : (words C).Recover w w' := by
  intro g
  constructor
  · intro h
    refine ⟨fun x y l => ?_, fun x => ?_⟩
    · have := (h [w.col x, w.col y] (![x, y]) ⟨?_, ?_⟩).1 (show (0 : Fin 2) < 1 by decide)
      · exact this
      · intro i j k
        have hi : i.val = 0 := by have := i.2; have := j.2; have : i.val < j.val := k; simp only [List.length_cons, List.length_nil] at *; omega
        have hj : j.val = 1 := by have := j.2; have : i.val < j.val := k; simp only [List.length_cons, List.length_nil] at *; omega
        obtain rfl : i = (0 : Fin 2) := Fin.ext hi
        obtain rfl : j = (1 : Fin 2) := Fin.ext hj
        exact l
      · intro i
        revert i
        exact Fin.cases rfl (Fin.cases rfl fun i => i.elim0)
    · exact (h [w.col x] (fun _ => x) ⟨fun i j k => absurd k (by have := i.2; have := j.2; intro (k : i.val < j.val); simp only [List.length_cons, List.length_nil] at *; omega),
        Fin.cases rfl fun i => i.elim0⟩).2 (0 : Fin 1)
  · rintro ⟨h1, h2⟩ p c ⟨k1, k2⟩
    exact ⟨h1.comp k1, fun i => (h2 _).trans (k2 i)⟩

end Parts

/-! ### Comparison computes the sets -/

/-- **A program for part 3 computes the colouring** of the first ω elements, for two colours. -/
theorem words_compare (w : (words Bool).World) {g : ℕ → w.O} (hg : StrictMono g) (init : ∀ n x, x < g n → ∃ m, x = g m)
    (h : (words Bool).Compare w) : ComputablePred fun n => w.col (g n) = true := by
  classical
  obtain ⟨t, ht, k⟩ := h
  -- finite and cofinite sets are computable
  have fin (b : Bool) (N : ℕ) (hN : ∀ n ≥ N, w.col (g n) = b) : ComputablePred fun n => w.col (g n) = true := by
    let l : List Bool := (List.range N).map fun n => w.col (g n)
    refine computablePred_of (f := fun n => l.getD n b) ((Primrec.list_getD b).comp (.const l) .id).to_comp fun n => ?_
    by_cases hn : n < N
    · simp [l, hn]
    · simp [l, hn, hN n (not_lt.mp hn)]
  by_cases inf : ∀ (b : Bool) (N : ℕ), ∃ n ≥ N, w.col (g n) = b
  swap
  · push Not at inf
    obtain ⟨b, N, h⟩ := inf
    exact fin (!b) N fun n hn => by have := h n hn; revert this; cases w.col (g n) <;> cases b <;> simp
  let cnt (b : Bool) (n : ℕ) : ℕ := ((List.range n).filter fun m => w.col (g m) = b).length
  have cs (b n) : cnt b (n+1) = cnt b n + if w.col (g n) = b then 1 else 0 := by
    simp only [cnt, List.range_succ, List.filter_append, List.length_append]
    by_cases e : w.col (g n) = b <;> simp [e]
  -- copies of b^{j}: the first j elements with colour b
  let nx (b : Bool) (N : ℕ) : ℕ := Nat.find (inf b N)
  let en (b : Bool) : ℕ → ℕ := fun j => j.rec (nx b 0) fun _ m => nx b (m+1)
  have nxc (b N) : w.col (g (nx b N)) = b := (Nat.find_spec (inf b N)).2
  have nxl (b N) : N ≤ nx b N := (Nat.find_spec (inf b N)).1
  have enc (b j) : w.col (g (en b j)) = b := by cases j <;> exact nxc _ _
  have ens (b) : StrictMono (en b) := strictMono_nat_of_lt_succ fun j => nxl b _
  have enl (b : Bool) (j : ℕ) : cnt b (en b j) = j := by
    have gap (b : Bool) (N d : ℕ) (h : N + d ≤ nx b N) : cnt b (N + d) = cnt b N := by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, cs, ih (by omega), if_neg, add_zero]
        exact fun e => Nat.find_min (inf b N) (show N + d < nx b N by omega) ⟨by omega, e⟩
    have gap' (b N) : cnt b (nx b N) = cnt b N := by
      have := gap b N (nx b N - N) (by have := nxl b N; omega)
      rwa [Nat.add_sub_cancel' (nxl b N)] at this
    induction j with
    | zero => exact (gap' b 0).trans rfl
    | succ j ih =>
      change cnt b (nx b (en b j + 1)) = _
      rw [gap', cs, ih, if_pos (enc b j)]
  have mono (b : Bool) : Monotone (cnt b) := monotone_nat_of_le_succ fun n => by rw [cs]; omega
  -- the least copy of b^{j+1}
  have rp (b : Bool) (j : ℕ) (i : Fin (List.replicate (j+1) b).length) : (List.replicate (j+1) b).get i = b := by simp
  have cp (b : Bool) (j : ℕ) : (words Bool).Copy (List.replicate (j+1) b) w fun i => g (en b i.val) :=
    ⟨fun i i' l => hg (ens b l), fun i => (enc b i).trans (rp b j i).symm⟩
  have lc (b : Bool) (j : ℕ) (c) (hc : (words Bool).LeastCopy (List.replicate (j+1) b) w c) : ∀ i, c i = g (en b i.val) := by
    have low (d) (hd : (words Bool).Copy (List.replicate (j+1) b) w d) : ∀ (n : ℕ) (hn : n < (List.replicate (j+1) b).length), g (en b n) ≤ d ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn
        by_contra l
        obtain ⟨m, e⟩ := init _ _ (not_le.mp l)
        have hm : m < nx b 0 := hg.lt_iff_lt.mp (e ▸ not_le.mp l)
        exact Nat.find_min (inf b 0) hm ⟨m.zero_le, by rw [← e]; exact (hd.2 _).trans (rp b j _)⟩
      | succ n ih =>
        intro hn
        by_contra l
        obtain ⟨m, e⟩ := init _ _ (not_le.mp l)
        have hm : m < nx b (en b n + 1) := hg.lt_iff_lt.mp (e ▸ not_le.mp l)
        have l2 := (ih (by omega)).trans_lt (hd.1 (show (⟨n, by omega⟩ : Fin (List.replicate (j+1) b).length) < ⟨n+1, hn⟩ from Nat.lt_succ_self n))
        have l3 := hg.lt_iff_lt.mp (lt_of_lt_of_eq l2 e)
        exact Nat.find_min (inf b _) hm ⟨l3, by rw [← e]; exact (hd.2 _).trans (rp b j _)⟩
    exact fun i => le_antisymm (hc.2 _ (cp b j) i) (low c hc.1 i.1 i.2)
  -- the question asked at n
  let nm (b : Bool) (j : ℕ) : List Bool × ℕ := (List.replicate (j+1) b, j)
  have ans (a d : ℕ) : t (nm true a, nm false d) = true ↔ en true a ≤ en false d := by
    obtain ⟨c, c', hc, hc', e⟩ := k _ _ ⟨_, cp true a⟩ ⟨_, cp false d⟩
    have := e ⟨a, show a < (List.replicate (a+1) true).length by simp⟩ ⟨d, show d < (List.replicate (d+1) false).length by simp⟩
    rw [lc _ _ _ hc, lc _ _ _ hc'] at this
    exact this.trans hg.le_iff_le
  have step (n : ℕ) : t (nm true (cnt true n), nm false (cnt false n)) = true ↔ w.col (g n) = true := by
    rw [ans]
    -- n is the next element of its colour
    have at' (b : Bool) (e : w.col (g n) = b) : en b (cnt b n) = n := by
      rcases lt_trichotomy (en b (cnt b n)) n with l | l | l
      · have h1 := mono b (show en b (cnt b n) + 1 ≤ n from l)
        rw [cs, enl, if_pos (enc _ _)] at h1; omega
      · exact l
      · have h1 := mono b (show n + 1 ≤ en b (cnt b n) from l)
        rw [cs, enl, if_pos e] at h1; omega
    have af (b : Bool) : n ≤ en b (cnt b n) := by
      refine not_lt.mp fun l => ?_
      have h1 := mono b (show en b (cnt b n) + 1 ≤ n from l)
      rw [cs, enl, if_pos (enc _ _)] at h1; omega
    cases e : w.col (g n) with
    | true => rw [at' true e]; exact ⟨fun _ => rfl, fun _ => af false⟩
    | false =>
      refine ⟨fun l => ?_, fun h => by simp at h⟩
      rw [at' false e] at l
      have := enc true (cnt true n)
      rw [le_antisymm l (af true), e] at this
      exact this
  -- the program
  let F : ℕ → ℕ × ℕ := fun n => n.rec (0, 0) fun _ q => bif t (nm true q.1, nm false q.2) then (q.1+1, q.2) else (q.1, q.2+1)
  have hF (n) : F n = (cnt true n, cnt false n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (bif t (nm true (F n).1, nm false (F n).2) then ((F n).1+1, (F n).2) else ((F n).1, (F n).2+1)) = _
      rw [ih, cs, cs]
      have := step n
      cases e : w.col (g n) <;> rw [e] at this <;> simp at this <;> simp [this]
  have cn : Computable fun q : ℕ × ℕ => t (nm true q.1, nm false q.2) := by
    have rep (b : Bool) : Primrec fun j : ℕ => nm b j := by
      refine Primrec.pair ?_ .id
      exact (Primrec.list_map (Primrec.list_range.comp .succ) (Primrec.const b).to₂).of_eq fun j => by simp
    exact ht.comp (((rep true).comp .fst).pair ((rep false).comp .snd)).to_comp
  have cF : Computable F := by
    have q1 : Computable fun x : ℕ × (ℕ × (ℕ × ℕ)) => x.2.2.1 := Computable.fst.comp (Computable.snd.comp .snd)
    have q2 : Computable fun x : ℕ × (ℕ × (ℕ × ℕ)) => x.2.2.2 := Computable.snd.comp (Computable.snd.comp .snd)
    have h : Computable₂ fun (_ : ℕ) (x : ℕ × (ℕ × ℕ)) => bif t (nm true x.2.1, nm false x.2.2) then (x.2.1+1, x.2.2) else (x.2.1, x.2.2+1) :=
      Computable.cond (cn.comp (Computable.snd.comp .snd)) ((Computable.succ.comp q1).pair q2) (q1.pair (Computable.succ.comp q2))
    exact Computable.nat_rec .id (.const (0, 0)) h
  exact computablePred_of (cn.comp cF) fun n => by rw [hF]; exact step n

end LogicUnity.CrossRepo.MainBench
#print axioms LogicUnity.CrossRepo.MainBench.words_occ
#print axioms LogicUnity.CrossRepo.MainBench.words_least
#print axioms LogicUnity.CrossRepo.MainBench.words_recover
#print axioms LogicUnity.CrossRepo.MainBench.words_compare

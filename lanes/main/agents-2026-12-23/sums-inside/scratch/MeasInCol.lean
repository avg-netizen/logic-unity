import MeasInRec
import LogicUnity.CrossRepo.RoadCrossRootMainMeasColName

/-!
# Sums over coloured indecomposable elements

`SW C`: an ordered sum with a colouring of its elements by C. `sums C`: the level whose patterns are a word w over C with lists of places; the points of a copy are
indecomposable elements d 0 < d 1 < … with the colours of w, followed by the sums of the d i along the lists. (For one colouring by true, false each decomposed
pattern has this form: `deco_main`.)

* `sums_occ`, `sums_least_iff`: occurrence and least copies are those of the words over the coloured order `W` of the indecomposable elements.
* `isum_lx`: sums are compared by the lists of their summands, after the absorbed summands are removed (`nrm`), lexicographically (`lx`).
* `sums_tests`, `sums_compare`: **the names of sums can be compared by a program iff the names of words over the coloured order of the indecomposable elements
  can**, so (`sums_rule`) iff there is a computable rule for names. Addition costs nothing and gives nothing.
-/

namespace LogicUnity.CrossRepo.MainMeasIn
open Set
open LogicUnity.CrossRepo.MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v b w

/-! ### Lists of numbers -/

/-- Lexicographic order. -/
def lx (l l' : List ℕ) : Prop := ∃ i < l'.length, l.take i = l'.take i ∧ (l.length ≤ i ∨ l.getD i 0 < l'.getD i 0)

theorem lx_nil (l : List ℕ) : ¬ lx l [] := fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
theorem lx_nil_cons (y : ℕ) (l : List ℕ) : lx [] (y :: l) := ⟨0, by simp, by simp, .inl (by simp)⟩
theorem lx_cons (x y : ℕ) (l l' : List ℕ) : lx (x :: l) (y :: l') ↔ x < y ∨ x = y ∧ lx l l' := by
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    cases i with
    | zero => exact .inl (by simpa using h3)
    | succ i =>
      simp only [List.take_succ_cons, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff, Nat.succ_lt_succ_iff, List.getD_cons_succ] at h1 h2 h3
      exact .inr ⟨h2.1, i, h1, h2.2, h3⟩
  · rintro (h | ⟨rfl, i, h1, h2, h3⟩)
    · exact ⟨0, by simp, by simp, .inr (by simpa using h)⟩
    · exact ⟨i+1, by simpa using h1, by simpa using h2, by simpa using h3⟩

theorem lx_primrec : PrimrecRel lx := by
  have g : Primrec fun q : ℕ × (List ℕ × List ℕ) => q.2.1.getD q.1 0 := (Primrec.list_getD 0).comp (Primrec.fst.comp .snd) .fst
  have g' : Primrec fun q : ℕ × (List ℕ × List ℕ) => q.2.2.getD q.1 0 := (Primrec.list_getD 0).comp (Primrec.snd.comp .snd) .fst
  have h : PrimrecRel fun (i : ℕ) (q : List ℕ × List ℕ) => q.1.take i = q.2.take i ∧ (q.1.length ≤ i ∨ q.1.getD i 0 < q.2.getD i 0) :=
    (Primrec.eq.comp (Primrec.list_take.comp .fst (Primrec.fst.comp .snd)) (Primrec.list_take.comp .fst (Primrec.snd.comp .snd))).and
      ((Primrec.nat_le.comp (Primrec.list_length.comp (Primrec.fst.comp .snd)) .fst).or (Primrec.nat_lt.comp g g'))
  have k : PrimrecPred fun q : List ℕ × List ℕ => ∃ i < q.2.length, q.1.take i = q.2.take i ∧ (q.1.length ≤ i ∨ q.1.getD i 0 < q.2.getD i 0) :=
    (PrimrecPred.comp (p := fun a : List ℕ × (List ℕ × List ℕ) => ∃ i ∈ a.1, a.2.1.take i = a.2.2.take i ∧ (a.2.1.length ≤ i ∨ a.2.1.getD i 0 < a.2.2.getD i 0))
      h.exists_mem_list ((Primrec.list_range.comp (Primrec.list_length.comp .snd)).pair .id)).of_eq fun q => by simp only [List.mem_range]; exact Iff.rfl
  exact k

/-- Remove the summands that are absorbed. -/
def nrm (l : List ℕ) : List ℕ := l.foldr (fun x t => if x < t.headD 0 then t else x :: t) []

theorem nrm_primrec : Primrec nrm := by
  have hd : Primrec fun t : List ℕ => t.headD 0 := (Primrec.option_getD.comp .list_head? (.const 0)).of_eq fun t => by cases t <;> rfl
  have s : Primrec fun p : ℕ × List ℕ => if p.1 < p.2.headD 0 then p.2 else p.1 :: p.2 :=
    Primrec.ite (Primrec.nat_lt.comp .fst (hd.comp .snd)) .snd (Primrec.list_cons.comp .fst .snd)
  exact Primrec.list_foldr (α := List ℕ) (f := id) (g := fun _ => []) (h := fun _ p => if p.1 < p.2.headD 0 then p.2 else p.1 :: p.2) .id (.const _) (s.comp .snd).to₂

section Order
variable {A : Type w} {O : Type b} [LinearOrder O] (S : Sums O) {φ : A → O} {r : A → ℕ} {P : A → Prop}

theorem exists_nrm (h1 : ∀ x, P x → S.Ind (φ x)) (h : ∀ x y, P x → P y → (φ x < φ y ↔ r x < r y)) :
    ∀ l : List A, (∀ x ∈ l, P x) → ∃ m : List A, (∀ x ∈ m, P x) ∧ Down φ m ∧ S.isum (m.map φ) = S.isum (l.map φ) ∧ m.map r = nrm (l.map r)
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, rfl, rfl⟩
  | x :: l, hl => by
    obtain ⟨m, k1, k2, k3, k4⟩ := exists_nrm h1 h l fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x List.mem_cons_self
    have e : nrm ((x :: l).map r) = if r x < (m.map r).headD 0 then m.map r else r x :: m.map r := by
      rw [k4]; rfl
    cases m with
    | nil =>
      refine ⟨[x], fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, List.pairwise_singleton _ _, ?_, by rw [e]; rfl⟩
      rw [List.map_cons, List.map_cons, S.isum_cons, S.isum_cons, k3]
    | cons y m =>
      have py := k1 y List.mem_cons_self
      by_cases lt : φ x < φ y
      · refine ⟨y :: m, k1, k2, ?_, by rw [e, if_pos]; exact (h x y hx py).mp lt⟩
        rw [List.map_cons (f := φ) (a := x), S.isum_cons, ← k3, List.map_cons, S.isum_cons, ← S.assoc, S.absorb _ _ (h1 y py) lt]
      · refine ⟨x :: y :: m, fun z hz => ?_, List.pairwise_cons.mpr ⟨fun z hz => ?_, k2⟩, ?_, by rw [e, if_neg]; rfl; exact fun k => lt ((h x y hx py).mpr k)⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          exacts [hx, k1 z hz]
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact not_lt.mp lt
          · exact ((List.pairwise_cons.mp k2).1 z hz).trans (not_lt.mp lt)
        · rw [List.map_cons, List.map_cons (a := x), S.isum_cons, S.isum_cons, k3]

theorem down_lx (h1 : ∀ x, P x → S.Ind (φ x)) (h : ∀ x y, P x → P y → (φ x < φ y ↔ r x < r y)) :
    ∀ l l' : List A, (∀ x ∈ l, P x) → (∀ x ∈ l', P x) → Down φ l → Down φ l' → (S.isum (l.map φ) < S.isum (l'.map φ) ↔ lx (l.map r) (l'.map r))
  | l, [], _, _, _, _ => iff_of_false (not_lt.mpr (S.zle _)) (lx_nil _)
  | [], y :: l', _, k, _, _ => iff_of_true (S.isum_pos (h1 y (k y List.mem_cons_self)) _) (lx_nil_cons _ _)
  | x :: l, y :: l', k, k', d, d' => by
    have px := k x List.mem_cons_self
    have py := k' y List.mem_cons_self
    rw [List.map_cons (f := r), List.map_cons (f := r), lx_cons, ← h x y px py]
    rcases lt_trichotomy (φ x) (φ y) with lt | e | lt
    · exact iff_of_true (S.big (h1 y py) lt (List.pairwise_cons.mp d).1) (.inl lt)
    · have e' : r x = r y := le_antisymm (not_lt.mp fun q => ((h y x py px).mpr q).ne' e) (not_lt.mp fun q => ((h x y px py).mpr q).ne e)
      rw [List.map_cons, List.map_cons, S.isum_cons, S.isum_cons, e, S.right_lt_iff, down_lx h1 h l l' (fun q hq => k q (List.mem_cons_of_mem _ hq))
        (fun q hq => k' q (List.mem_cons_of_mem _ hq)) (List.pairwise_cons.mp d).2 (List.pairwise_cons.mp d').2]
      exact ⟨fun q => .inr ⟨e', q⟩, fun q => q.elim (fun q => absurd q (lt_irrefl _)) fun q => q.2⟩
    · refine iff_of_false (S.big (h1 x px) lt (List.pairwise_cons.mp d').1).asymm ?_
      rintro (q | ⟨q, -⟩)
      · exact lt_asymm lt q
      · exact absurd ((h y x py px).mp lt) (by omega)

/-- **Sums are compared by lists of numbers** that are ordered as the summands. -/
theorem isum_lx (h1 : ∀ x, P x → S.Ind (φ x)) (h : ∀ x y, P x → P y → (φ x < φ y ↔ r x < r y)) {l l' : List A} (hl : ∀ x ∈ l, P x) (hl' : ∀ x ∈ l', P x) :
    S.isum (l.map φ) < S.isum (l'.map φ) ↔ lx (nrm (l.map r)) (nrm (l'.map r)) := by
  obtain ⟨m, a1, a2, a3, a4⟩ := exists_nrm S h1 h l hl
  obtain ⟨m', b1, b2, b3, b4⟩ := exists_nrm S h1 h l' hl'
  rw [← a3, ← b3, ← a4, ← b4]
  exact down_lx S h1 h m m' a1 b1 a2 b2
end Order

/-! ### The level -/

/-- An ordered sum with colours. -/
structure SW (C : Type) where
  O : Type b
  [ord : LinearOrder O]
  S : Sums O
  col : O → C
attribute [instance] SW.ord

/-- The coloured order of the indecomposable elements. -/
def SW.W {C : Type} (w : SW.{b} C) : CW.{b} C := { O := {p : w.O // w.S.Ind p}, col := fun p => w.col p.1 }

/-- Patterns: a word and lists of places. -/
abbrev WP (C : Type) := List C × List (List ℕ)

/-- The places whose sum is the point number i. -/
def plc {C : Type} (p : WP C) (i : ℕ) : List ℕ := if i < p.1.length then [i] else (p.2.getD (i - p.1.length) []).filter (· < p.1.length)

theorem plc_lt {C : Type} (p : WP C) (i : ℕ) : ∀ k ∈ plc p i, k < p.1.length := by
  intro k hk
  rw [plc] at hk
  split_ifs at hk with h
  · rw [List.mem_singleton.mp hk]; exact h
  · simpa using (List.mem_filter.mp hk).2

section
variable {C : Type} (w : SW.{b} C)

/-- The element at place k. -/
def dv {n : ℕ} (d : Fin n → w.W.O) (k : ℕ) : w.O := if h : k < n then (d ⟨k, h⟩).1 else w.S.z
theorem dv_lt {n : ℕ} (d : Fin n → w.W.O) {k : ℕ} (h : k < n) : dv w d k = (d ⟨k, h⟩).1 := dif_pos h
/-- The point number i. -/
def wval (p : WP C) (d : Fin p.1.length → w.W.O) (i : ℕ) : w.O := w.S.isum ((plc p i).map (dv w d))

theorem wval_lt (p : WP C) (d : Fin p.1.length → w.W.O) (i : Fin p.1.length) : wval w p d i.1 = (d i).1 := by
  rw [wval, plc, if_pos i.2, List.map_singleton, w.S.isum_one, dv, dif_pos i.2]

theorem wval_mono (p : WP C) {d d' : Fin p.1.length → w.W.O} (h : d ≤ d') (i : ℕ) : wval w p d i ≤ wval w p d' i :=
  w.S.isum_mono fun k hk => by
    have := plc_lt p i k hk
    rw [dv, dv, dif_pos this, dif_pos this]; exact h _
end

/-- **Sums over coloured indecomposable elements.** -/
def sums (C : Type) [Primcodable C] : Level.{b+1, b} where
  Pat := WP C
  size p := p.1.length + p.2.length
  size_comp := (Primrec.nat_add.comp (Primrec.list_length.comp .fst) (Primrec.list_length.comp .snd)).to_comp
  World := SW.{b} C
  Pt w := w.O
  Copy p w x := ∃ d, (words C).Copy p.1 w.W d ∧ x = fun i => wval w p d i.1
  Emb w w' g := StrictMono g ∧ (∀ x y, g (w.S.add x y) = w'.S.add (g x) (g y)) ∧ ∀ x, (w'.S.Ind (g x) ↔ w.S.Ind x) ∧ w'.col (g x) = w.col x

section Level
variable {C : Type} [Primcodable C] (w : SW.{b} C)

theorem sums_occ (p : WP C) : (sums C).Occurs p w ↔ (words C).Occurs p.1 w.W :=
  ⟨fun ⟨_, d, h, _⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨_, d, h, rfl⟩⟩

theorem sums_least_iff (p : WP C) (x) : (sums C).LeastCopy p w x ↔ ∃ d, (words C).LeastCopy p.1 w.W d ∧ x = fun i => wval w p d i.1 := by
  constructor
  · rintro ⟨⟨d, h, rfl⟩, k⟩
    refine ⟨d, ⟨h, fun d' h' i => ?_⟩, rfl⟩
    have := k _ ⟨d', h', rfl⟩ ⟨i.1, Nat.lt_add_right _ i.2⟩
    change wval w p d i.1 ≤ wval w p d' i.1 at this
    rw [wval_lt, wval_lt] at this; exact this
  · rintro ⟨d, ⟨h, k⟩, rfl⟩
    exact ⟨⟨d, h, rfl⟩, by rintro _ ⟨d', h', rfl⟩ i; exact wval_mono w p (k d' h') i.1⟩

theorem sums_occ_iff : (sums C).Occ w ↔ (words C).Occ w.W := by
  constructor
  · intro h
    exact (ComputablePred.computable_iff.mp h).elim fun f ⟨hf, e⟩ => ComputablePred.computable_iff.mpr
      ⟨fun p => f (p, []), hf.comp (Computable.id.pair (.const [])), funext fun p => propext ((sums_occ w (p, [])).symm.trans (iff_of_eq (congrFun e (p, []))))⟩
  · intro h
    exact (ComputablePred.computable_iff.mp h).elim fun f ⟨hf, e⟩ => ComputablePred.computable_iff.mpr
      ⟨fun p => f p.1, hf.comp .fst, funext fun p => propext ((sums_occ w p).trans (iff_of_eq (congrFun e p.1)))⟩

theorem sums_least : (sums C).Least w ↔ (words C).Least w.W := by
  constructor
  · intro h p hp
    obtain ⟨x, hx⟩ := h (p, []) ((sums_occ w (p, [])).mpr hp)
    obtain ⟨d, hd, -⟩ := (sums_least_iff w _ _).mp hx
    exact ⟨d, hd⟩
  · intro h p hp
    obtain ⟨d, hd⟩ := h p.1 ((sums_occ w p).mp hp)
    exact ⟨_, (sums_least_iff w _ _).mpr ⟨d, hd, rfl⟩⟩
end Level

/-! ### The program -/

section Program
variable {C : Type} [Primcodable C]

theorem comp_map {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ] {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have h : Computable fun q : (α × List σ) × β => ((q.1.1, q.1.2 ++ [g q.1.1 q.2]) : α × List σ) :=
    (Computable.fst.comp .fst).pair (Computable.list_append.comp (Computable.snd.comp .fst)
      (Computable.list_cons.comp (hg.comp (Computable.fst.comp .fst) .snd) (.const [])))
  refine (Computable.snd.comp (comp_foldl hf (Computable.id.pair (.const ([] : List σ))) h)).of_eq fun a => ?_
  have key (l : List β) (s : List σ) : (l.foldl (fun (q : α × List σ) b => (q.1, q.2 ++ [g q.1 b])) (a, s)) = (a, s ++ l.map (g a)) := by
    induction l generalizing s with
    | nil => simp
    | cons x l ih => rw [List.foldl_cons, ih]; simp
  exact (congrArg Prod.snd (key (f a) [])).trans (List.nil_append _)

/-- The names of the letters of two words. -/
def nms (q : List C × List C) : List (List C × ℕ) := (List.range q.1.length).map (Prod.mk q.1) ++ (List.range q.2.length).map (Prod.mk q.2)
/-- The number of names in the list with a smaller value. -/
def rk (t : (List C × ℕ) × (List C × ℕ) → Bool) (q : List (List C × ℕ) × (List C × ℕ)) : ℕ := (q.1.map fun m => bif t (q.2, m) then 0 else 1).sum
/-- The numbers of the summands. -/
def sm (t : (List C × ℕ) × (List C × ℕ) → Bool) (q : (List C × List C) × (WP C × ℕ)) : List ℕ := (plc q.2.1 q.2.2).map fun k => rk t (nms q.1, (q.2.1.1, k))

/-- **The program for sums**, from a program t for words. -/
noncomputable def tS (t : (List C × ℕ) × (List C × ℕ) → Bool) (q : (WP C × ℕ) × (WP C × ℕ)) : Bool := by
  classical exact !decide (lx (nrm (sm t ((q.1.1.1, q.2.1.1), q.2))) (nrm (sm t ((q.1.1.1, q.2.1.1), q.1))))

theorem plc_primrec : Primrec fun q : WP C × ℕ => plc q.1 q.2 := by
  have len : Primrec fun q : WP C × ℕ => q.1.1.length := Primrec.list_length.comp (Primrec.fst.comp .fst)
  have fl : Primrec fun a : List ℕ × ℕ => a.1.filterMap fun k => if k < a.2 then some k else none :=
    Primrec.listFilterMap .fst (Primrec.ite (Primrec.nat_lt.comp .snd (Primrec.snd.comp .fst)) (Primrec.option_some.comp .snd) (.const none)).to₂
  have two : Primrec fun q : WP C × ℕ => (q.1.2.getD (q.2 - q.1.1.length) []).filterMap fun k => if k < q.1.1.length then some k else none :=
    fl.comp (((Primrec.list_getD []).comp (Primrec.snd.comp .fst) (Primrec.nat_sub.comp .snd len)).pair len)
  refine (Primrec.ite (Primrec.nat_lt.comp .snd len) (Primrec.list_cons.comp .snd (.const [])) two).of_eq fun q => ?_
  rw [plc]
  congr 1
  rw [← List.filterMap_eq_filter]
  exact congrArg (fun f => List.filterMap f _) (funext fun k => by simp [Option.guard])

theorem tS_comp {t : (List C × ℕ) × (List C × ℕ) → Bool} (ht : Computable t) : Computable (tS t) := by
  have n1 : Primrec (nms (C := C)) := by
    have r {f : List C × List C → List C} (hf : Primrec f) : Primrec fun q : List C × List C => (List.range (f q).length).map (Prod.mk (f q)) :=
      Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hf)) ((hf.comp .fst).pair .snd).to₂
    exact Primrec.list_append.comp (r .fst) (r .snd)
  have r1 : Computable (rk t) := by
    have s : Primrec fun l : List ℕ => l.sum := (Primrec.list_foldr (α := List ℕ) (f := id) (g := fun _ => 0) (h := fun _ p => p.1 + p.2) .id (.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂).of_eq fun l => rfl
    refine s.to_comp.comp (comp_map .fst ?_)
    exact (Computable.cond (ht.comp ((Computable.snd.comp .fst).pair .snd)) (.const 0) (.const 1)).to₂
  have s1 : Computable (sm t) := by
    refine comp_map (plc_primrec.to_comp.comp .snd) ?_
    exact (r1.comp ((n1.to_comp.comp (Computable.fst.comp .fst)).pair ((Computable.fst.comp (Computable.fst.comp (Computable.snd.comp .fst))).pair .snd))).to₂
  have ws : Computable fun q : (WP C × ℕ) × (WP C × ℕ) => (q.1.1.1, q.2.1.1) :=
    (Computable.fst.comp (Computable.fst.comp .fst)).pair (Computable.fst.comp (Computable.fst.comp .snd))
  have l1 := nrm_primrec.to_comp.comp (s1.comp (ws.pair .snd))
  have l2 := nrm_primrec.to_comp.comp (s1.comp (ws.pair .fst))
  obtain ⟨_, h⟩ := lx_primrec
  exact (Primrec.not.to_comp.comp (h.to_comp.comp (l1.pair l2))).of_eq fun q => by simp only [tS]; congr

/-- **The program is right** wherever t is right for words. -/
theorem sums_tests {t : (List C × ℕ) × (List C × ℕ) → Bool} (w : SW.{b} C) (h : (words C).Tests t w.W) : (sums C).Tests (tS t) w := by
  intro p q hp hq
  rw [sums_occ] at hp hq
  obtain ⟨c, d, c1, d1, k⟩ := h p.1 q.1 hp hq
  obtain ⟨c', c2, e1, e2, kc⟩ := h p.1 p.1 hp hp
  obtain rfl := Level.least_unique c1 e1
  obtain rfl := Level.least_unique c1 e2
  obtain ⟨d', d2, e1, e2, kd⟩ := h q.1 q.1 hq hq
  obtain rfl := Level.least_unique d1 e1
  obtain rfl := Level.least_unique d1 e2
  obtain ⟨d', c2, e1, e2, k'⟩ := h q.1 p.1 hq hp
  obtain rfl := Level.least_unique d1 e1
  obtain rfl := Level.least_unique c1 e2
  refine ⟨_, _, (sums_least_iff w p _).mpr ⟨c, c1, rfl⟩, (sums_least_iff w q _).mpr ⟨d, d1, rfl⟩, fun i j => ?_⟩
  -- letters of both words
  let P (x : Bool × ℕ) : Prop := x.2 < (bif x.1 then q.1 else p.1).length
  let φ (x : Bool × ℕ) : w.O := bif x.1 then dv w d x.2 else dv w c x.2
  let ν (x : Bool × ℕ) : List C × ℕ := (bif x.1 then q.1 else p.1, x.2)
  have ind (x) (hx : P x) : w.S.Ind (φ x) := by
    obtain ⟨_ | _, x⟩ := x
    · have hx : x < p.1.length := hx
      change w.S.Ind (dv w c x); rw [dv_lt w c hx]; exact (c _).2
    · have hx : x < q.1.length := hx
      change w.S.Ind (dv w d x); rw [dv_lt w d hx]; exact (d _).2
  have tt (x y) (hx : P x) (hy : P y) : t (ν x, ν y) = true ↔ φ x ≤ φ y := by
    obtain ⟨_ | _, x⟩ := x <;> obtain ⟨_ | _, y⟩ := y
    · have hx : x < p.1.length := hx
      have hy : y < p.1.length := hy
      change _ ↔ dv w c x ≤ dv w c y; rw [dv_lt w c hx, dv_lt w c hy]; exact kc ⟨x, hx⟩ ⟨y, hy⟩
    · have hx : x < p.1.length := hx
      have hy : y < q.1.length := hy
      change _ ↔ dv w c x ≤ dv w d y; rw [dv_lt w c hx, dv_lt w d hy]; exact k ⟨x, hx⟩ ⟨y, hy⟩
    · have hx : x < q.1.length := hx
      have hy : y < p.1.length := hy
      change _ ↔ dv w d x ≤ dv w c y; rw [dv_lt w d hx, dv_lt w c hy]; exact k' ⟨x, hx⟩ ⟨y, hy⟩
    · have hx : x < q.1.length := hx
      have hy : y < q.1.length := hy
      change _ ↔ dv w d x ≤ dv w d y; rw [dv_lt w d hx, dv_lt w d hy]; exact kd ⟨x, hx⟩ ⟨y, hy⟩
  let B : List (Bool × ℕ) := (List.range p.1.length).map (Prod.mk false) ++ (List.range q.1.length).map (Prod.mk true)
  have mB (x) : x ∈ B ↔ P x := by obtain ⟨_ | _, x⟩ := x <;> simp [B, P]
  have eB : nms (p.1, q.1) = B.map ν := by simp [nms, B, ν, Function.comp_def]
  let r (x : Bool × ℕ) : ℕ := rk t (nms (p.1, q.1), ν x)
  have ord (x y) (hx : P x) (hy : P y) : φ x < φ y ↔ r x < r y := by
    have le {L : List (Bool × ℕ)} (hL : ∀ z ∈ L, P z) {x y} (hx : P x) (hy : P y) (l : φ x ≤ φ y) :
        ((L.map ν).map fun m => bif t (ν x, m) then 0 else 1).sum ≤ ((L.map ν).map fun m => bif t (ν y, m) then 0 else 1).sum := by
      induction L with
      | nil => exact le_rfl
      | cons z L ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Nat.add_le_add ?_ (ih fun z hz => hL z (List.mem_cons_of_mem _ hz))
        have pz := hL z List.mem_cons_self
        cases e1 : t (ν y, ν z)
        · cases t (ν x, ν z) <;> simp
        · rw [(tt x z hx pz).mpr (l.trans ((tt y z hy pz).mp e1))]
    have lt {L : List (Bool × ℕ)} (hL : ∀ z ∈ L, P z) {x y} (hx : P x) (hy : P y) (l : φ x < φ y) (m : x ∈ L) :
        ((L.map ν).map fun m => bif t (ν x, m) then 0 else 1).sum < ((L.map ν).map fun m => bif t (ν y, m) then 0 else 1).sum := by
      obtain ⟨L1, L2, rfl⟩ := List.append_of_mem m
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have a1 := le (L := L1) (fun z hz => hL z (List.mem_append_left _ hz)) hx hy l.le
      have a2 := le (L := L2) (fun z hz => hL z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))) hx hy l.le
      have a3 : t (ν x, ν x) = true := (tt x x hx hx).mpr le_rfl
      have a4 : t (ν y, ν x) = false := Bool.eq_false_iff.mpr fun h => absurd ((tt y x hy hx).mp h) (not_le.mpr l)
      rw [a3, a4]; simp only [cond_true, cond_false]; omega
    have hB : ∀ z ∈ B, P z := fun z => (mB z).mp
    simp only [r, rk, eB]
    refine ⟨fun l => lt hB hx hy l ((mB x).mpr hx), fun l => not_le.mp fun l' => absurd (le hB hy hx l') (not_le.mpr l)⟩
  have key := isum_lx w.S ind ord (l := (plc q j.1).map (Prod.mk true)) (l' := (plc p i.1).map (Prod.mk false))
    (fun x hx => by obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx; exact plc_lt q _ n hn) (fun x hx => by obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx; exact plc_lt p _ n hn)
  simp only [List.map_map] at key
  have key' : wval w q d j.1 < wval w p c i.1 ↔ lx (nrm (sm t ((p.1, q.1), (q, j.1)))) (nrm (sm t ((p.1, q.1), (p, i.1)))) := key
  change _ ↔ wval w p c i.1 ≤ wval w q d j.1
  rw [← not_lt, key', tS, Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

/-- **Sums can be compared iff words can.** -/
theorem sums_compare (w : SW.{b} C) : (sums C).Compare w ↔ (words C).Compare w.W := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨fun q => t (((q.1.1, []), q.1.2), ((q.2.1, []), q.2.2)), ?_, fun p q hp hq => ?_⟩
    · have e {f : (List C × ℕ) × (List C × ℕ) → List C × ℕ} (hf : Computable f) : Computable fun q => (((((f q).1, []) : WP C), (f q).2) : WP C × ℕ) :=
        ((Computable.fst.comp hf).pair (.const [])).pair (Computable.snd.comp hf)
      exact ht.comp ((e .fst).pair (e .snd))
    · obtain ⟨x, y, hx, hy, k⟩ := h (p, []) (q, []) ((sums_occ w _).mpr hp) ((sums_occ w _).mpr hq)
      obtain ⟨c, hc, rfl⟩ := (sums_least_iff w _ _).mp hx
      obtain ⟨d, hd, rfl⟩ := (sums_least_iff w _ _).mp hy
      refine ⟨c, d, hc, hd, fun i j => (k ⟨i.1, Nat.lt_add_right _ i.2⟩ ⟨j.1, Nat.lt_add_right _ j.2⟩).trans ?_⟩
      change wval w (p, []) c i.1 ≤ wval w (q, []) d j.1 ↔ _
      rw [wval_lt w (p, []) c i, wval_lt w (q, []) d j]; exact Iff.rfl
  · rintro ⟨t, ht, h⟩
    exact ⟨tS t, tS_comp ht, sums_tests w h⟩

/-- **The condition**: names of sums can be compared iff the coloured order of the indecomposable elements has a computable rule for names. -/
theorem sums_rule (w : SW.{b} C) : (sums C).Compare w ↔
    ∃ (N : Type) (_ : Primcodable N) (step : N → C → Option N) (le : N × N → Bool) (ok : N → Prop) (v : N → WithBot w.W.O) (s₀ : N), IsRule w.W step le ok v s₀ :=
  (sums_compare w).trans (compare_iff_rule w.W)
end Program
end LogicUnity.CrossRepo.MainMeasIn
#print axioms LogicUnity.CrossRepo.MainMeasIn.sums_rule
#print axioms LogicUnity.CrossRepo.MainMeasIn.sums_tests
#print axioms LogicUnity.CrossRepo.MainMeasIn.sums_least
#print axioms LogicUnity.CrossRepo.MainMeasIn.sums_occ_iff

import LogicUnity.CrossRepo.RoadFootCertificates
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Foothills B: when is reachability decidable?

A system on `α`: from a live state `x` a run may go to `s x n`, for any `n`.
* `decidable_iff_bound`: for a computable system whose runs end, "`y` is reached from `x`" is decidable iff there is a
  computable bound for the first number that has to be chosen.
* `reach_iff_lt`: if the states are linearly ordered and the calls of `x` are cofinal below `x`, then "reached" is "smaller".
* `linear_of_nested`, `rank_bij`: if each call `s x (n+1)` reaches the call `s x n`, the states below `x` are linearly ordered
  by reachability, and the type of this order is the rank of `x`.
* `Stack`: words, of which a step may change the end only. Such systems are nested (`Stack.nested`), and reachability is
  decidable (`Stack.decidable`), with the bound `|y| + 1`.
* `worm_stack`: the worms are such a system.
-/

namespace LogicUnity.CrossRepo.RoadFootReach
open Relation

section
variable {α : Type*} (live : α → Bool) (s : α → ℕ → α)

def St (y x : α) : Prop := live x = true ∧ ∃ n, s x n = y
def Re : α → α → Prop := TransGen (St live s)
def Rq : α → α → Prop := ReflTransGen (St live s)
variable {live s}

theorem re_iff {x y : α} : Re live s y x ↔ live x = true ∧ ∃ n, s x n = y ∨ Re live s y (s x n) := by
  constructor
  · intro h
    rcases TransGen.tail'_iff.1 h with ⟨z, hz, hl, n, rfl⟩
    refine ⟨hl, n, ?_⟩
    rcases reflTransGen_iff_eq_or_transGen.1 hz with e | e
    · exact .inl e
    · exact .inr e
  · rintro ⟨hl, n, rfl | h⟩
    · exact .single ⟨hl, n, rfl⟩
    · exact h.tail ⟨hl, n, rfl⟩
theorem rq_iff {x y : α} : Rq live s y x ↔ y = x ∨ Re live s y x := by
  unfold Rq Re; rw [reflTransGen_iff_eq_or_transGen]; tauto

/-! ### Cofinal calls in a linear order -/
/-- If steps go down in a linear order and the calls of each `x` come above each smaller `y`, then "reached" is "smaller". -/
theorem reach_iff_lt [LinearOrder α] (wf : WellFounded (St live s)) (down : ∀ x n, live x = true → s x n < x)
    (cof : ∀ x y, y < x → live x = true ∧ ∃ n, y ≤ s x n) (x y : α) : Re live s y x ↔ y < x := by
  constructor
  · intro h
    induction h with
    | single h => obtain ⟨hl, n, rfl⟩ := h; exact down _ _ hl
    | tail _ h ih => obtain ⟨hl, n, rfl⟩ := h; exact ih.trans (down _ _ hl)
  · induction x using wf.induction with
    | _ x ih =>
      intro h
      obtain ⟨hl, n, hn⟩ := cof x y h
      rcases eq_or_lt_of_le hn with e | l
      · exact re_iff.2 ⟨hl, n, .inl e.symm⟩
      · exact re_iff.2 ⟨hl, n, .inr (ih _ ⟨hl, n, rfl⟩ l)⟩

/-! ### Nested calls -/
/-- If each call reaches the call before it, any two states reached from `x` are comparable. -/
theorem linear_of_nested (wf : WellFounded (St live s)) (nest : ∀ x n, live x = true → Rq live s (s x n) (s x (n + 1)))
    (x y z : α) (hy : Rq live s y x) (hz : Rq live s z x) : Rq live s y z ∨ Rq live s z y := by
  have mono : ∀ x, live x = true → ∀ n k, Rq live s (s x n) (s x (n + k)) := fun x hl n k => by
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.trans (nest x _ hl)
  induction x using wf.induction with
  | _ x ih =>
    rcases rq_iff.1 hy with rfl | hy'
    · exact .inr hz
    rcases rq_iff.1 hz with rfl | hz'
    · exact .inl hy
    obtain ⟨hl, n, hn⟩ := re_iff.1 hy'
    obtain ⟨-, m, hm⟩ := re_iff.1 hz'
    have a : Rq live s y (s x n) := rq_iff.2 (hn.imp_left Eq.symm)
    have b : Rq live s z (s x m) := rq_iff.2 (hm.imp_left Eq.symm)
    rcases le_total n m with q | q <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le q
    · exact ih _ ⟨hl, _, rfl⟩ (a.trans (mono x hl n k)) b
    · exact ih _ ⟨hl, _, rfl⟩ a (b.trans (mono x hl m k))

/-- For nested calls the ranks of the states below `x` are exactly the ordinals below the rank of `x`, each once: so the
states below `x`, ordered by reachability, have the rank of `x` as order type. -/
theorem rank_bij [I : IsWellFounded α (Re live s)] (nest : ∀ x n, live x = true → Rq live s (s x n) (s x (n + 1))) (x : α) :
    Set.BijOn (IsWellFounded.rank (Re live s)) {y | Re live s y x} (Set.Iio (IsWellFounded.rank (Re live s) x)) ∧
      ∀ y z, Re live s y x → Re live s z x → (Re live s y z ↔ IsWellFounded.rank (Re live s) y < IsWellFounded.rank (Re live s) z) := by
  have wf : WellFounded (Re live s) := I.wf
  have wf1 : WellFounded (St live s) := Subrelation.wf (fun h => TransGen.single h) wf
  have cmp : ∀ y z, Re live s y x → Re live s z x → y = z ∨ Re live s y z ∨ Re live s z y := by
    intro y z hy hz
    rcases linear_of_nested wf1 nest x y z hy.to_reflTransGen hz.to_reflTransGen with h | h <;> rcases rq_iff.1 h with e | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inl e.symm
    · exact .inr (.inr e)
  have iff : ∀ y z, Re live s y x → Re live s z x → (Re live s y z ↔ IsWellFounded.rank (Re live s) y < IsWellFounded.rank (Re live s) z) := by
    intro y z hy hz
    refine ⟨fun h => IsWellFounded.rank_lt_of_rel (r := Re live s) h, fun h => ?_⟩
    rcases cmp y z hy hz with rfl | c | c
    · exact absurd h (lt_irrefl _)
    · exact c
    · exact absurd h (IsWellFounded.rank_lt_of_rel (r := Re live s) c).not_gt
  refine ⟨⟨fun y hy => IsWellFounded.rank_lt_of_rel (r := Re live s) hy, fun y hy z hz e => ?_, ?_⟩, iff⟩
  · rcases cmp y z hy hz with h | h | h
    · exact h
    · exact absurd e (IsWellFounded.rank_lt_of_rel (r := Re live s) h).ne
    · exact absurd e (IsWellFounded.rank_lt_of_rel (r := Re live s) h).ne'
  · suffices ∀ x, ∀ o < IsWellFounded.rank (Re live s) x, ∃ y, Re live s y x ∧ IsWellFounded.rank (Re live s) y = o from fun o ho => this x o ho
    intro x
    induction x using wf.induction with
    | _ x ih =>
      intro o ho
      rw [IsWellFounded.rank_eq (Re live s), Ordinal.lt_iSup_iff] at ho
      obtain ⟨⟨y, hy⟩, h⟩ := ho
      rcases eq_or_lt_of_le (Order.lt_succ_iff.1 h) with e | l
      · exact ⟨y, hy, e.symm⟩
      · obtain ⟨z, hz, e⟩ := ih y hy o l
        exact ⟨z, TransGen.trans hz hy, e⟩
end

/-! ### Decidable exactly if the first choice is bounded -/
section
variable {β γ : Type*} [Primcodable β] [Primcodable γ]

/-- The lists `g b 0, …, g b (m-1)`, one after the other. -/
def gat (g : ℕ → List γ) (m : ℕ) : List γ := Nat.rec [] (fun i acc => acc ++ g i) m
omit [Primcodable γ] in
theorem mem_gat {g : ℕ → List γ} {m c} : c ∈ gat g m ↔ ∃ i < m, c ∈ g i := by
  induction m with
  | zero => simp [gat]
  | succ m ih =>
    change c ∈ gat g m ++ g m ↔ _
    rw [List.mem_append, ih]
    constructor
    · rintro (⟨i, h, k⟩ | k)
      · exact ⟨i, by omega, k⟩
      · exact ⟨m, by omega, k⟩
    · rintro ⟨i, h, k⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with q | rfl
      · exact .inl ⟨i, q, k⟩
      · exact .inr k
theorem gat_comp {g : β → ℕ → List γ} {m : β → ℕ} (hg : Computable₂ g) (hm : Computable m) :
    Computable fun b => gat (g b) (m b) := by
  refine Computable.nat_rec (f := m) (g := fun _ => ([] : List γ)) (h := fun b (p : ℕ × List γ) => p.2 ++ g b p.1)
    hm (.const []) ?_
  exact Computable.list_append.comp (Computable.snd.comp .snd) (hg.comp .fst (Computable.fst.comp .snd))

variable {α : Type*} [Primcodable α] [DecidableEq α] {live : α → Bool} {s : α → ℕ → α}

/-- The states that follow on those of the list `l`, with numbers up to `b z y`. -/
def nxt (live : α → Bool) (s : α → ℕ → α) (b : α → α → ℕ) (y : α) (l : List α) : List α :=
  gat (fun i => (l[i]?).elim [] fun z => bif live z then gat (fun n => [s z n]) (b z y + 1) else []) l.length
def lev (live : α → Bool) (s : α → ℕ → α) (b : α → α → ℕ) (y : α) (l : List α) (k : ℕ) : List α :=
  Nat.rec l (fun _ l => nxt live s b y l) k

omit [Primcodable α] [DecidableEq α] in
theorem mem_nxt {b y l w} : w ∈ nxt live s b y l ↔ ∃ z ∈ l, live z = true ∧ ∃ n ≤ b z y, s z n = w := by
  unfold nxt; rw [mem_gat]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.getElem?_eq_getElem hi] at h
    simp only [Option.elim] at h
    cases hl : live l[i]
    · simp [hl] at h
    · simp only [hl, cond_true, mem_gat, List.mem_singleton] at h
      obtain ⟨n, hn, e⟩ := h
      exact ⟨_, List.getElem_mem hi, hl, n, by omega, e.symm⟩
  · rintro ⟨z, hz, hl, n, hn, e⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem hi]
    simp only [Option.elim, hl, cond_true, mem_gat, List.mem_singleton]
    exact ⟨n, by omega, e.symm⟩

omit [DecidableEq α] in
theorem nxt_comp {b : α → α → ℕ} (hl : Computable live) (hs : Computable₂ s) (hb : Computable₂ b) :
    Computable₂ (nxt live s b) := by
  have inner : Computable₂ fun (p : α × α) (n : ℕ) => [s p.2 n] :=
    Computable.list_cons.comp (hs.comp (Computable.snd.comp .fst) .snd) (.const [])
  have f1 : Computable fun p : α × α => bif live p.2 then gat (fun n => [s p.2 n]) (b p.2 p.1 + 1) else [] :=
    Computable.cond (hl.comp .snd) (gat_comp inner (Computable.succ.comp (hb.comp .snd .fst))) (.const [])
  have f2 : Computable₂ fun (p : α × List α) (i : ℕ) =>
      (p.2[i]?).elim [] fun z => bif live z then gat (fun n => [s z n]) (b z p.1 + 1) else [] := by
    have g : Computable fun q : (α × List α) × ℕ => q.1.2[q.2]? :=
      Computable.list_getElem?.comp (Computable.snd.comp .fst) .snd
    have h : Computable₂ fun (q : (α × List α) × ℕ) (z : α) =>
        bif live z then gat (fun n => [s z n]) (b z q.1.1 + 1) else [] :=
      Computable.comp (f := fun p : α × α => bif live p.2 then gat (fun n => [s p.2 n]) (b p.2 p.1 + 1) else [])
        (g := fun q : ((α × List α) × ℕ) × α => (q.1.1.1, q.2)) f1
        ((Computable.fst.comp (Computable.fst.comp .fst)).pair .snd)
    exact (Computable.option_casesOn g (.const []) h).of_eq fun q => by dsimp only; cases q.1.2[q.2]? <;> rfl
  exact gat_comp f2 (Computable.list_length.comp .snd)

omit [DecidableEq α] in
theorem lev_comp {b : α → α → ℕ} (hl : Computable live) (hs : Computable₂ s) (hb : Computable₂ b) :
    Computable fun p : (α × α) × ℕ => lev live s b p.1.1 [p.1.2] p.2 := by
  have f3 := nxt_comp hl hs hb
  unfold lev
  generalize nxt live s b = N at f3 ⊢
  have h1 : Computable₂ fun (p : (α × α) × ℕ) (q : ℕ × List α) => N p.1.1 q.2 :=
    Computable₂.comp f3 (Computable.fst.comp (Computable.fst.comp .fst)) (Computable.snd.comp .snd)
  have h2 : Computable fun p : (α × α) × ℕ => [p.1.2] :=
    Computable.list_cons.comp (Computable.snd.comp .fst) (.const [])
  exact Computable.nat_rec .snd h2 h1

/-- **Reachability is decidable iff the first number to be chosen has a computable bound.** -/
theorem decidable_iff_bound (hl : Computable live) (hs : Computable₂ s) (wf : WellFounded (St live s)) :
    (∃ R : α → α → Bool, Computable₂ R ∧ ∀ y x, R y x = true ↔ Re live s y x) ↔
      ∃ b : α → α → ℕ, Computable₂ b ∧ ∀ x y, Re live s y x → ∃ n ≤ b x y, s x n = y ∨ Re live s y (s x n) := by
  constructor
  · rintro ⟨R, hR, h⟩
    -- look for the least number that works, if there is one
    let t : α × α → ℕ → Bool := fun p n => !(R p.2 p.1) || (decide (s p.1 n = p.2) || R p.2 (s p.1 n))
    have ht : Computable₂ t := by
      have a : Computable fun q : (α × α) × ℕ => s q.1.1 q.2 := hs.comp (Computable.fst.comp .fst) .snd
      have y : Computable fun q : (α × α) × ℕ => q.1.2 := Computable.snd.comp .fst
      exact Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (hR.comp y (Computable.fst.comp .fst)))
        (Primrec.or.to_comp.comp ((Primrec.eq (α := α)).decide.to_comp.comp a y) (hR.comp y a))
    have ex : ∀ p, ∃ n, t p n = true := by
      intro p
      by_cases q : R p.2 p.1 = true
      · obtain ⟨-, n, k⟩ := re_iff.1 ((h _ _).1 q)
        refine ⟨n, ?_⟩
        rcases k with k | k
        · simp [t, k]
        · simp [t, (h _ _).2 k]
      · exact ⟨0, by simp [t, q]⟩
    have pr : Partrec fun p => Nat.rfind fun n => (t p n : Part Bool) := Partrec.rfind ht.partrec₂
    refine ⟨fun x y => Nat.find (ex (x, y)), ?_, fun x y hxy => ?_⟩
    · refine Partrec.of_eq_tot pr fun p => ?_
      rw [Nat.mem_rfind]
      exact ⟨by simpa using Nat.find_spec (ex p), fun {m} hm => by simpa using Nat.find_min (ex p) hm⟩
    · refine ⟨_, le_rfl, ?_⟩
      show s x (Nat.find (ex (x, y))) = y ∨ Re live s y (s x (Nat.find (ex (x, y))))
      have k : t (x, y) (Nat.find (ex (x, y))) = true := Nat.find_spec (ex (x, y))
      generalize Nat.find (ex (x, y)) = m at k ⊢
      simp only [t, (h _ _).2 hxy, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at k
      exact k.imp_right (h _ _).1
  · rintro ⟨b, hb, h⟩
    have sound : ∀ y x k, ∀ w ∈ lev live s b y [x] k, Rq live s w x ∧ (0 < k → Re live s w x) := by
      intro y x k
      induction k with
      | zero => intro w hw; obtain rfl := List.mem_singleton.1 hw; exact ⟨.refl, by omega⟩
      | succ k ih =>
        intro w hw
        obtain ⟨z, hz, hlz, n, -, e⟩ := mem_nxt.1 hw
        have : Re live s w x := TransGen.head' ⟨hlz, n, e⟩ (ih z hz).1
        exact ⟨this.to_reflTransGen, fun _ => this⟩
    have split : ∀ y k l w, w ∈ lev live s b y l k ↔ ∃ z ∈ l, w ∈ lev live s b y [z] k := by
      intro y k
      induction k with
      | zero => intro l w; simp [lev]
      | succ k ih =>
        intro l w
        change w ∈ nxt live s b y (lev live s b y l k) ↔ ∃ z ∈ l, w ∈ nxt live s b y (lev live s b y [z] k)
        simp only [mem_nxt]
        constructor
        · rintro ⟨u, hu, r⟩; obtain ⟨z, hz, k⟩ := (ih l u).1 hu; exact ⟨z, hz, u, k, r⟩
        · rintro ⟨z, hz, u, k, r⟩; exact ⟨u, (ih l u).2 ⟨z, hz, k⟩, r⟩
    have shift : ∀ y k l, lev live s b y l (k + 1) = lev live s b y (nxt live s b y l) k := by
      intro y k l
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (nxt live s b y) ih
    have compl : ∀ y x, Re live s y x → ∃ k, y ∈ lev live s b y [x] (k + 1) := by
      intro y x
      induction x using wf.induction with
      | _ x ih =>
        intro r
        obtain ⟨n, hn, q⟩ := h x y r
        have hx := (re_iff.1 r).1
        have m : s x n ∈ nxt live s b y [x] := mem_nxt.2 ⟨x, by simp, hx, n, hn, rfl⟩
        rcases q with q | q
        · exact ⟨0, by rw [shift]; rw [q] at m; exact m⟩
        · obtain ⟨k, hk⟩ := ih _ ⟨hx, n, rfl⟩ q
          exact ⟨k + 1, by rw [shift]; exact (split _ _ _ _).2 ⟨_, m, hk⟩⟩
    have stop : ∀ y x, ∃ k, ∀ j, k ≤ j → lev live s b y [x] j = [] := by
      intro y x
      induction x using wf.induction with
      | _ x ih =>
        have key : ∀ l : List α, (∀ z ∈ l, St live s z x) → ∃ k, ∀ j, k ≤ j → lev live s b y l j = [] := by
          intro l hl
          have : ∃ k, ∀ z ∈ l, ∀ j, k ≤ j → lev live s b y [z] j = [] := by
            induction l with
            | nil => exact ⟨0, by simp⟩
            | cons a t iht =>
              obtain ⟨k, hk⟩ := iht fun z hz => hl z (by simp [hz])
              obtain ⟨m, hm⟩ := ih a (hl a (by simp))
              refine ⟨max k m, fun z hz j hj => ?_⟩
              rcases List.mem_cons.1 hz with rfl | hz
              · exact hm j (le_trans (le_max_right _ _) hj)
              · exact hk z hz j (le_trans (le_max_left _ _) hj)
          obtain ⟨k, hk⟩ := this
          refine ⟨k, fun j hj => List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_⟩
          obtain ⟨z, hz, q⟩ := (split _ _ _ _).1 hw
          rw [hk z hz j hj] at q; simp at q
        obtain ⟨k, hk⟩ := key (nxt live s b y [x]) fun z hz => by
          obtain ⟨w, hw, q1, n, -, q2⟩ := mem_nxt.1 hz
          obtain rfl := List.mem_singleton.1 hw
          exact ⟨q1, n, q2⟩
        refine ⟨k + 1, fun j hj => ?_⟩
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [shift]; exact hk i (by omega)
    -- both sides are enumerable
    have lc := lev_comp (live := live) (s := s) hl hs hb
    have ex : ∀ p : α × α, ∃ k, lev live s b p.1 [p.2] k = [] := fun p => by
      obtain ⟨k, hk⟩ := stop p.1 p.2; exact ⟨k, hk k le_rfl⟩
    have tc : Computable₂ fun (p : α × α) (k : ℕ) => decide (lev live s b p.1 [p.2] k = []) :=
      ((Primrec.eq (α := List α)).decide.to_comp.comp lc (.const []))
    have hK : Computable fun p : α × α => Nat.find (ex p) := by
      refine Partrec.of_eq_tot (Partrec.rfind tc.partrec₂) fun p => ?_
      rw [Nat.mem_rfind]
      exact ⟨by simpa using Nat.find_spec (ex p), fun {m} hm => by simpa using Nat.find_min (ex p) hm⟩
    let all : α × α → List α := fun p => gat (fun i => lev live s b p.1 [p.2] (i + 1)) (Nat.find (ex p))
    have allc : Computable all :=
      have l1 : Computable₂ fun (p : α × α) (i : ℕ) => lev live s b p.1 [p.2] (i + 1) :=
        Computable.comp (f := fun p : (α × α) × ℕ => lev live s b p.1.1 [p.1.2] p.2)
          (g := fun q : (α × α) × ℕ => (q.1, q.2 + 1)) lc (Computable.fst.pair (Computable.succ.comp .snd))
      gat_comp l1 hK
    refine ⟨fun y x => decide ((all (y, x)).idxOf y < (all (y, x)).length), ?_, fun y x => ?_⟩
    · exact Primrec.nat_lt.decide.to_comp.comp (Primrec.list_idxOf.to_comp.comp .fst allc) (Computable.list_length.comp allc)
    · rw [decide_eq_true_eq, List.idxOf_lt_length_iff, mem_gat]
      constructor
      · rintro ⟨i, -, hi⟩; exact (sound y x (i + 1) y hi).2 (by omega)
      · intro r
        obtain ⟨k, hk⟩ := compl y x r
        refine ⟨k, ?_, hk⟩
        by_contra q
        have e := Nat.find_spec (ex (y, x))
        have e' : ∀ j, lev live s b y [x] (Nat.find (ex (y, x)) + j) = [] := by
          intro j
          induction j with
          | zero => exact e
          | succ j ih => change nxt live s b y (lev live s b y [x] (Nat.find (ex (y, x)) + j)) = []; rw [ih]; rfl
        have := e' (k + 1 - Nat.find (ex (y, x)))
        rw [show Nat.find (ex (y, x)) + (k + 1 - Nat.find (ex (y, x))) = k + 1 by omega] at this
        rw [this] at hk; simp at hk
end

/-! ### Words that change at the end only -/
def ne (w : List ℕ) : Bool := decide (w ≠ [])
/-- A step from `w` keeps all but the last letter. The results for growing `n` prolong each other, and either they do not depend
on `n` or they become long. -/
structure Stack (s : List ℕ → ℕ → List ℕ) : Prop where
  keep : ∀ w n, w ≠ [] → w.dropLast <+: s w n
  pre : ∀ w n, w ≠ [] → s w n <+: s w (n + 1)
  grow : ∀ w, w ≠ [] → (∀ n, s w n = s w 0) ∨ ∀ n, n ≤ (s w n).length

namespace Stack
variable {s : List ℕ → ℕ → List ℕ} (S : Stack s)
include S
/-- A run that loses the beginning `p` passes through `p`. -/
theorem pass {p w y : List ℕ} (h : Rq ne s y w) (hp : p <+: w) (hy : ¬ p <+: y) : Rq ne s p w ∧ Re ne s y p := by
  induction h with
  | refl => exact absurd hp hy
  | @tail b c h st ih =>
    by_cases e : p = c
    · subst e; exact ⟨.refl, TransGen.tail' h st⟩
    · have st' := st
      obtain ⟨hl, n, rfl⟩ := st
      have c0 : c ≠ [] := by simpa [ne] using hl
      have : p <+: c.dropLast := by
        obtain ⟨t, rfl⟩ := hp
        have : t ≠ [] := by rintro rfl; simp at e
        rw [List.dropLast_append_of_ne_nil this]; exact ⟨_, rfl⟩
      obtain ⟨a, b⟩ := ih (this.trans (S.keep c n c0))
      exact ⟨a.tail st', b⟩
theorem prefix_mono {w : List ℕ} (h : w ≠ []) (n k : ℕ) : s w n <+: s w (n + k) := by
  induction k with
  | zero => exact List.prefix_rfl
  | succ k ih => exact ih.trans (S.pre w _ h)
/-- The bound: to reach `y`, a first choice `n ≤ |y| + 1` is enough. -/
theorem bound {x y : List ℕ} (h : Re ne s y x) : ∃ n ≤ y.length + 1, s x n = y ∨ Re ne s y (s x n) := by
  obtain ⟨hl, n, hn⟩ := re_iff.1 h
  have x0 : x ≠ [] := by simpa [ne] using hl
  rcases S.grow x x0 with c | c
  · exact ⟨0, by omega, by rwa [c n] at hn⟩
  · by_cases q : n ≤ y.length + 1
    · exact ⟨n, q, hn⟩
    · refine ⟨_, le_rfl, .inr (S.pass (rq_iff.2 (hn.imp_left Eq.symm)) ?_ fun k => ?_).2⟩
      · have := S.prefix_mono x0 (y.length + 1) (n - (y.length + 1))
        rwa [show y.length + 1 + (n - (y.length + 1)) = n by omega] at this
      · have := k.length_le; have := c (y.length + 1); omega
omit S in
theorem to_nil (wf : WellFounded (St ne s)) (w : List ℕ) : Rq ne s [] w := by
  induction w using wf.induction with
  | _ w ih =>
    by_cases e : w = []
    · subst e; exact .refl
    · have st : St ne s (s w 0) w := ⟨by simp [ne, e], 0, rfl⟩
      exact (ih _ st).tail st
/-- Each call reaches the call before it. -/
theorem nested (wf : WellFounded (St ne s)) (x : List ℕ) (n : ℕ) (h : ne x = true) : Rq ne s (s x n) (s x (n + 1)) := by
  by_cases e : s x n = []
  · rw [e]; exact to_nil wf _
  · exact (S.pass (to_nil wf _) (S.pre x n (by simpa [ne] using h)) (by simpa using e)).1
/-- **Reachability in a computable stack system whose runs end is decidable.** -/
theorem decidable (hs : Computable₂ s) (wf : WellFounded (St ne s)) :
    ∃ R : List ℕ → List ℕ → Bool, Computable₂ R ∧ ∀ y x, R y x = true ↔ Re ne s y x := by
  have hl : Computable ne := ((Primrec.eq (α := List ℕ)).comp .id (.const [])).not.decide.to_comp
  exact (decidable_iff_bound hl hs wf).2 ⟨fun _ y => y.length + 1,
    Computable.succ.comp (Computable.list_length.comp .snd), fun x y h => S.bound h⟩
end Stack

/-! ### Worms -/
/-- The end part of `w` that consists of letters `≥ k`. -/
def tl (k : ℕ) (w : List ℕ) : List ℕ := (w.reverse.takeWhile (k ≤ ·)).reverse
def hd (k : ℕ) (w : List ℕ) : List ℕ := (w.reverse.dropWhile (k ≤ ·)).reverse
/-- The step of the worm game: a last letter 0 falls away; for a last letter `k + 1` the end part `r` with letters `≥ k + 1`,
followed by `k`, is written `n + 1` times. -/
def worm (w : List ℕ) (n : ℕ) : List ℕ :=
  match w.getLast? with
  | none => []
  | some 0 => w.dropLast
  | some (k + 1) => hd (k + 1) w.dropLast ++ (List.replicate (n + 1) (tl (k + 1) w.dropLast ++ [k])).flatten
theorem hd_tl (k w) : hd k w ++ tl k w = w := by
  unfold hd tl
  rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
theorem worm_stack : Stack worm := by
  have cs : ∀ w : List ℕ, w ≠ [] → (∀ n, worm w n = w.dropLast) ∨ ∃ k, ∀ n, worm w n =
      hd (k + 1) w.dropLast ++ (List.replicate (n + 1) (tl (k + 1) w.dropLast ++ [k])).flatten := by
    intro w h
    rw [← List.getLast?_isSome, Option.isSome_iff_exists] at h
    obtain ⟨a, ha⟩ := h
    cases a with
    | zero => left; intro n; simp only [worm, ha]
    | succ k => right; exact ⟨k, fun n => by simp only [worm, ha]⟩
  refine ⟨fun w n h => ?_, fun w n h => ?_, fun w h => ?_⟩
  · rcases cs w h with c | ⟨k, c⟩
    · rw [c]
    · rw [c, List.replicate_succ, List.flatten_cons]
      refine ⟨[k] ++ (List.replicate n (tl (k + 1) w.dropLast ++ [k])).flatten, ?_⟩
      have e := hd_tl (k + 1) w.dropLast
      calc w.dropLast ++ ([k] ++ (List.replicate n (tl (k + 1) w.dropLast ++ [k])).flatten)
          = (hd (k + 1) w.dropLast ++ tl (k + 1) w.dropLast) ++ ([k] ++ (List.replicate n (tl (k + 1) w.dropLast ++ [k])).flatten) := by rw [e]
        _ = _ := by simp only [List.append_assoc]
  · rcases cs w h with c | ⟨k, c⟩
    · rw [c, c]
    · rw [c, c, List.replicate_succ' (n := n + 1), List.flatten_append, ← List.append_assoc]
      exact List.prefix_append _ _
  · rcases cs w h with c | ⟨k, c⟩
    · exact .inl fun n => by rw [c, c]
    · refine .inr fun n => ?_
      rw [c]
      simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, List.length_singleton, smul_eq_mul]
      nlinarith [Nat.zero_le (tl (k + 1) w.dropLast).length]

end LogicUnity.CrossRepo.RoadFootReach

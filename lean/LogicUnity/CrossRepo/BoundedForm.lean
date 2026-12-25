import Mathlib.Computability.PartrecCode
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Tactic

/-! Recursively enumerable relations have a bounded form.

`Bdd R`: the relation `R` on `n` numbers is given by a formula with 0, successor, +, ·, =, ¬, ∧ and quantifiers `∃ x ≤ y`, `y` a variable.
`Sg R`: `R v ↔ ∃ w, Q (w, v)` with `Q` bounded. **`sg_of_partrec`**: the graph of every partial recursive function is of the second kind
(induction over `Nat.Partrec`, sequences by Gödel's beta function). Known; here for use where a sentence of arithmetic has to be named. -/
namespace LogicUnity.CrossRepo.BoundedForm

inductive Tm (n : ℕ)
  | var (i : Fin n)
  | zero
  | succ (a : Tm n)
  | add (a b : Tm n)
  | mul (a b : Tm n)

def Tm.val {n : ℕ} (v : Fin n → ℕ) : Tm n → ℕ
  | .var i => v i
  | .zero => 0
  | .succ a => a.val v + 1
  | .add a b => a.val v + b.val v
  | .mul a b => a.val v * b.val v

def Tm.ren {n k : ℕ} (r : Fin n → Fin k) : Tm n → Tm k
  | .var i => .var (r i)
  | .zero => .zero
  | .succ a => .succ (a.ren r)
  | .add a b => .add (a.ren r) (b.ren r)
  | .mul a b => .mul (a.ren r) (b.ren r)

theorem Tm.val_ren {n k : ℕ} (r : Fin n → Fin k) (v : Fin k → ℕ) (a : Tm n) : (a.ren r).val v = a.val (v ∘ r) := by
  induction a <;> simp [Tm.ren, Tm.val, *]

/-- Relations given by a bounded formula. -/
inductive Bdd : ∀ {n : ℕ}, ((Fin n → ℕ) → Prop) → Prop
  | eq {n} (a b : Tm n) : Bdd fun v => a.val v = b.val v
  | not {n} {R : (Fin n → ℕ) → Prop} : Bdd R → Bdd fun v => ¬ R v
  | and {n} {R Q : (Fin n → ℕ) → Prop} : Bdd R → Bdd Q → Bdd fun v => R v ∧ Q v
  | ex {n} {R : (Fin (n + 1) → ℕ) → Prop} (c : Fin n) : Bdd R → Bdd fun v => ∃ x ≤ v c, R (Fin.cons x v)

variable {n k : ℕ}

theorem Bdd.of_iff {R Q : (Fin n → ℕ) → Prop} (h : Bdd R) (e : ∀ v, Q v ↔ R v) : Bdd Q := by
  rwa [show Q = R from funext fun v => propext (e v)]

theorem cons_comp (r : Fin n → Fin k) (v : Fin k → ℕ) (x : ℕ) :
    (Fin.cons x v : Fin (k + 1) → ℕ) ∘ (Fin.cons 0 fun i => (r i).succ) = Fin.cons x (v ∘ r) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem Bdd.ren {R : (Fin n → ℕ) → Prop} (h : Bdd R) : ∀ {k : ℕ} (r : Fin n → Fin k), Bdd fun v => R (v ∘ r) := by
  induction h with
  | eq a b => exact fun r => (Bdd.eq (a.ren r) (b.ren r)).of_iff fun v => by rw [Tm.val_ren, Tm.val_ren]
  | not _ ih => exact fun r => (ih r).not
  | and _ _ i j => exact fun r => (i r).and (j r)
  | ex c _ ih =>
    intro k r
    refine ((ih (Fin.cons 0 fun i => (r i).succ)).ex (r c)).of_iff fun v => ?_
    simp only [cons_comp]; rfl

theorem Bdd.or {R Q : (Fin n → ℕ) → Prop} (h : Bdd R) (h' : Bdd Q) : Bdd fun v => R v ∨ Q v :=
  (h.not.and h'.not).not.of_iff fun v => by tauto

theorem Bdd.all {R : (Fin (n + 1) → ℕ) → Prop} (c : Fin n) (h : Bdd R) : Bdd fun v => ∀ x ≤ v c, R (Fin.cons x v) :=
  (h.not.ex c).not.of_iff fun v => by simp

theorem Bdd.lt (a b : Tm n) (c : Fin n) (hc : b = .var c) : Bdd fun v => a.val v < b.val v := by
  subst hc
  refine ((Bdd.eq (.succ (.add (a.ren Fin.succ) (.var 0))) (.var c.succ)).ex c).of_iff fun v => ?_
  simp only [Tm.val, Tm.val_ren]
  have e : ∀ x : ℕ, (Fin.cons x v : Fin (n + 1) → ℕ) ∘ Fin.succ = v := fun x => by funext i; simp
  simp only [e, Fin.cons_zero, Fin.cons_succ]
  exact ⟨fun h => ⟨v c - a.val v - 1, by omega, by omega⟩, fun ⟨x, _, h⟩ => by omega⟩

/-- Relations `∃ w, Q (w, v)` with `Q` bounded. -/
def Sg (R : (Fin n → ℕ) → Prop) : Prop := ∃ Q : (Fin (n + 1) → ℕ) → Prop, Bdd Q ∧ ∀ v, R v ↔ ∃ w, Q (Fin.cons w v)

theorem Sg.of_iff {R Q : (Fin n → ℕ) → Prop} (h : Sg R) (e : ∀ v, Q v ↔ R v) : Sg Q := by
  rwa [show Q = R from funext fun v => propext (e v)]

theorem Bdd.sg {R : (Fin n → ℕ) → Prop} (h : Bdd R) : Sg R :=
  ⟨_, h.ren Fin.succ, fun v => by
    have e : ∀ x : ℕ, (Fin.cons x v : Fin (n + 1) → ℕ) ∘ Fin.succ = v := fun x => by funext i; simp
    simp [e]⟩

theorem Sg.ren {R : (Fin n → ℕ) → Prop} (h : Sg R) (r : Fin n → Fin k) : Sg fun v => R (v ∘ r) := by
  obtain ⟨Q, hQ, e⟩ := h
  exact ⟨_, hQ.ren (Fin.cons 0 fun i => (r i).succ), fun v => by simp only [cons_comp]; exact e _⟩

/-- The witness may be replaced by a bound for it. -/
theorem Sg.mono {R : (Fin n → ℕ) → Prop} (h : Sg R) :
    ∃ Q : (Fin (n + 1) → ℕ) → Prop, Bdd Q ∧ (∀ v, R v ↔ ∃ w, Q (Fin.cons w v)) ∧ ∀ v w w', w ≤ w' → Q (Fin.cons w v) → Q (Fin.cons w' v) := by
  obtain ⟨Q, hQ, e⟩ := h
  have r := (hQ.ren (Fin.cons 0 fun i => i.succ.succ)).ex 0
  have c : ∀ (x w : ℕ) (v : Fin n → ℕ), (Fin.cons x (Fin.cons w v : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) ∘
      (Fin.cons 0 fun i => i.succ.succ) = Fin.cons x v := fun x w v => by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  refine ⟨_, r, fun v => ?_, fun v w w' ww h => ?_⟩
  · simp only [c, Fin.cons_zero, e]
    exact ⟨fun ⟨w, h⟩ => ⟨w, w, le_rfl, h⟩, fun ⟨_, w, _, h⟩ => ⟨w, h⟩⟩
  · simp only [c, Fin.cons_zero] at h ⊢
    obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx.trans ww, h⟩

theorem Sg.and {R R' : (Fin n → ℕ) → Prop} (h : Sg R) (h' : Sg R') : Sg fun v => R v ∧ R' v := by
  obtain ⟨Q, hQ, e, m⟩ := h.mono
  obtain ⟨Q', hQ', e', m'⟩ := h'.mono
  refine ⟨_, hQ.and hQ', fun v => ?_⟩
  show R v ∧ R' v ↔ _
  rw [e, e']
  exact ⟨fun ⟨⟨w, h⟩, ⟨w', h'⟩⟩ => ⟨max w w', m _ _ _ (le_max_left _ _) h, m' _ _ _ (le_max_right _ _) h'⟩,
    fun ⟨w, h, h'⟩ => ⟨⟨w, h⟩, ⟨w, h'⟩⟩⟩

theorem Sg.or {R R' : (Fin n → ℕ) → Prop} (h : Sg R) (h' : Sg R') : Sg fun v => R v ∨ R' v := by
  obtain ⟨Q, hQ, e⟩ := h
  obtain ⟨Q', hQ', e'⟩ := h'
  refine ⟨_, hQ.or hQ', fun v => ?_⟩
  show R v ∨ R' v ↔ _
  rw [e, e', ← exists_or]

/-- Exchange of the two newest variables. -/
theorem swap_cons (x w : ℕ) (v : Fin n → ℕ) : (Fin.cons x (Fin.cons w v : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) ∘
    (Fin.cons 1 (Fin.cons 0 fun i => i.succ.succ) : Fin (n + 2) → Fin (n + 2)) = Fin.cons w (Fin.cons x v : Fin (n + 1) → ℕ) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem Sg.ex {R : (Fin (n + 1) → ℕ) → Prop} (h : Sg R) : Sg fun v => ∃ x, R (Fin.cons x v) := by
  obtain ⟨Q, hQ, e, m⟩ := h.mono
  refine ⟨_, (hQ.ren (Fin.cons 1 (Fin.cons 0 fun i => i.succ.succ))).ex 0, fun v => ?_⟩
  simp only [swap_cons, Fin.cons_zero, e]
  exact ⟨fun ⟨x, w, h⟩ => ⟨max x w, x, le_max_left _ _, m _ _ _ (le_max_right _ _) h⟩, fun ⟨w, x, _, h⟩ => ⟨x, w, h⟩⟩

theorem Sg.all {R : (Fin (n + 1) → ℕ) → Prop} (c : Fin n) (h : Sg R) : Sg fun v => ∀ x ≤ v c, R (Fin.cons x v) := by
  obtain ⟨Q, hQ, e, m⟩ := h.mono
  refine ⟨_, (hQ.ren (Fin.cons 1 (Fin.cons 0 fun i => i.succ.succ))).all c.succ, fun v => ?_⟩
  simp only [swap_cons, Fin.cons_succ, e]
  constructor
  · intro h
    choose w hw using h
    refine ⟨(Finset.range (v c + 1)).sup fun x => if hx : x ≤ v c then w x hx else 0, fun x hx => m _ _ _ ?_ (hw x hx)⟩
    have := Finset.le_sup (f := fun x => if hx : x ≤ v c then w x hx else 0) (Finset.mem_range.2 (Nat.lt_succ_of_le hx))
    simpa [hx] using this
  · exact fun ⟨w, h⟩ x hx => ⟨w, h x hx⟩

theorem sg_eq (a b : Tm n) : Sg fun v => a.val v = b.val v := (Bdd.eq a b).sg

theorem sg_lt (a b : Tm n) : Sg fun v => a.val v < b.val v := by
  refine ((sg_eq (n := n + 1) (.succ (.add (a.ren Fin.succ) (.var 0))) (b.ren Fin.succ)).ex).of_iff fun v => ?_
  have e : ∀ x : ℕ, (Fin.cons x v : Fin (n + 1) → ℕ) ∘ Fin.succ = v := fun x => by funext i; simp
  simp only [Tm.val, Tm.val_ren, e, Fin.cons_zero]
  exact ⟨fun h => ⟨b.val v - a.val v - 1, by omega⟩, fun ⟨x, h⟩ => by omega⟩

/-- `c = Nat.pair a b`. -/
theorem sg_pair (a b c : Tm n) : Sg fun v => Nat.pair (a.val v) (b.val v) = c.val v := by
  refine (((sg_lt a b).and (sg_eq (.add (.mul b b) a) c)).or
    ((sg_lt b (.succ a)).and (sg_eq (.add (.add (.mul a a) a) b) c))).of_iff fun _ => ?_
  simp only [Tm.val, Nat.pair]
  split_ifs with h <;> constructor <;> intro h' <;> omega

/-- `r = beta s i`. -/
theorem sg_beta (s i r : Tm n) : Sg fun v => Nat.beta (s.val v) (i.val v) = r.val v := by
  let S : Fin n → Fin (n + 3) := fun j => j.succ.succ.succ
  have h : Sg (n := n + 3) _ := ((sg_pair (.var 0) (.var 1) (s.ren S)).and
    (sg_eq (.var 0) (.add (.mul (.var 2) (.succ (.mul (.succ (i.ren S)) (.var 1)))) (r.ren S)))).and
    (sg_lt (r.ren S) (.succ (.mul (.succ (i.ren S)) (.var 1))))
  refine h.ex.ex.ex.of_iff fun v => ?_
  have e : ∀ x y z : ℕ, (Fin.cons x (Fin.cons y (Fin.cons z v : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) : Fin (n + 3) → ℕ) ∘ S = v :=
    fun x y z => by funext i; simp [S]
  simp only [Tm.val, Tm.val_ren, e]
  change _ ↔ ∃ q b a, (Nat.pair a b = s.val v ∧ a = q * ((i.val v + 1) * b + 1) + r.val v) ∧ r.val v < (i.val v + 1) * b + 1
  rw [Nat.beta]
  constructor
  · intro h
    refine ⟨(Nat.unpair (s.val v)).1 / ((i.val v + 1) * (Nat.unpair (s.val v)).2 + 1), _, _, ⟨Nat.pair_unpair _, ?_⟩, ?_⟩
    · rw [← h, Nat.div_add_mod']
    · rw [← h]; exact Nat.mod_lt _ (Nat.succ_pos _)
  · rintro ⟨q, b, a, ⟨h1, h2⟩, h3⟩
    rw [← h1, Nat.unpair_pair]
    simp only
    rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3]

/-- The graph of a partial function. -/
def Graph (f : ℕ →. ℕ) : Prop := Sg fun v : Fin 2 → ℕ => v 1 ∈ f (v 0)

theorem Graph.at {f : ℕ →. ℕ} (h : Graph f) (i j : Fin n) : Sg fun v : Fin n → ℕ => v j ∈ f (v i) :=
  (h.ren ![i, j]).of_iff fun v => Iff.rfl

theorem sg_of_partrec {f : ℕ →. ℕ} (h : Nat.Partrec f) : Graph f := by
  induction h with
  | zero => exact (sg_eq (.var 1) .zero).of_iff fun v => by simp [Tm.val, pure, PFun.pure]
  | succ => exact (sg_eq (.var 1) (.succ (.var 0))).of_iff fun v => by simp [Tm.val]
  | left =>
    refine (sg_pair (n := 3) (.var 2) (.var 0) (.var 1)).ex.of_iff fun v => ?_
    change _ ↔ ∃ x, Nat.pair (v 1) x = v 0
    simp only [PFun.coe_val, Part.mem_some_iff]
    exact ⟨fun h => ⟨(Nat.unpair (v 0)).2, by rw [h, Nat.pair_unpair]⟩, fun ⟨x, h⟩ => by rw [← h, Nat.unpair_pair]⟩
  | right =>
    refine (sg_pair (n := 3) (.var 0) (.var 2) (.var 1)).ex.of_iff fun v => ?_
    change _ ↔ ∃ x, Nat.pair x (v 1) = v 0
    simp only [PFun.coe_val, Part.mem_some_iff]
    exact ⟨fun h => ⟨(Nat.unpair (v 0)).1, by rw [h, Nat.pair_unpair]⟩, fun ⟨x, h⟩ => by rw [← h, Nat.unpair_pair]⟩
  | @pair f g _ _ hf hg =>
    refine (((hf.at (n := 4) 2 0).and (hg.at 2 1)).and (sg_pair (.var 0) (.var 1) (.var 3))).ex.ex.of_iff fun v => ?_
    change _ ↔ ∃ b a, (a ∈ f (v 0) ∧ b ∈ g (v 0)) ∧ Nat.pair a b = v 1
    simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩; exact ⟨b, a, ⟨ha, hb⟩, e⟩
    · rintro ⟨b, a, ⟨ha, hb⟩, e⟩; exact ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩
  | @comp f g _ _ hf hg =>
    refine ((hg.at (n := 3) 1 0).and (hf.at 0 2)).ex.of_iff fun v => ?_
    change _ ↔ ∃ c, c ∈ g (v 0) ∧ v 1 ∈ f c
    simp only [Part.bind_eq_bind, Part.mem_bind_iff]
  | @prec f g _ _ hf hg =>
    -- variables: 0 = y; 1 = s (the sequence), 2 = k, 3 = a, 4 = the argument, 5 = the value
    have step : Sg (n := 6) fun v => v 0 < v 2 → ∃ i j p q, (Nat.beta (v 1) (v 0) = i ∧ Nat.beta (v 1) (v 0 + 1) = j) ∧
        (Nat.pair (v 0) i = p ∧ Nat.pair (v 3) p = q) ∧ j ∈ g q := by
      have a := (((sg_beta (n := 10) (.var 5) (.var 4) (.var 3)).and (sg_beta (.var 5) (.succ (.var 4)) (.var 2))).and
        ((sg_pair (.var 4) (.var 3) (.var 1)).and (sg_pair (.var 7) (.var 1) (.var 0))) |>.and (hg.at 0 2)).ex.ex.ex.ex
      have b : Sg (n := 6) fun v => v 2 < v 0 + 1 := sg_lt (.var 2) (.succ (.var 0))
      refine (b.or a).of_iff fun v => ?_
      change _ ↔ _ ∨ ∃ i j p q, ((Nat.beta (v 1) (v 0) = i ∧ Nat.beta (v 1) (v 0 + 1) = j) ∧
        (Nat.pair (v 0) i = p ∧ Nat.pair (v 3) p = q)) ∧ j ∈ g q
      constructor
      · intro h
        rcases Nat.lt_or_ge (v 0) (v 2) with l | l
        · obtain ⟨i, j, p, q, h1, h2, h3⟩ := h l; exact .inr ⟨i, j, p, q, ⟨h1, h2⟩, h3⟩
        · exact .inl (by omega)
      · rintro (h | ⟨i, j, p, q, ⟨h1, h2⟩, h3⟩) l
        · omega
        · exact ⟨i, j, p, q, h1, h2, h3⟩
    have start : Sg (n := 5) fun v => ∃ z, Nat.beta (v 0) 0 = z ∧ z ∈ f (v 2) :=
      ((sg_beta (n := 6) (.var 1) .zero (.var 0)).and (hf.at 3 0)).ex
    refine ((((sg_pair (n := 5) (.var 2) (.var 1) (.var 3)).and start).and (step.all 1)).and
      (sg_beta (.var 0) (.var 1) (.var 4))).ex.ex.ex.of_iff fun v => ?_
    change _ ↔ ∃ a k s, ((Nat.pair a k = v 0 ∧ ∃ z, Nat.beta s 0 = z ∧ z ∈ f a) ∧
      ∀ y ≤ k, y < k → ∃ i j p q, (Nat.beta s y = i ∧ Nat.beta s (y + 1) = j) ∧ (Nat.pair y i = p ∧ Nat.pair a p = q) ∧ j ∈ g q) ∧
      Nat.beta s k = v 1
    have key : ∀ a k x, (x ∈ Nat.rec (motive := fun _ => Part ℕ) (f a) (fun y IH => IH.bind fun i => g (Nat.pair a (Nat.pair y i))) k) ↔
        ∃ l : ℕ → ℕ, l 0 ∈ f a ∧ (∀ y < k, l (y + 1) ∈ g (Nat.pair a (Nat.pair y (l y)))) ∧ l k = x := by
      intro a k
      induction k with
      | zero => exact fun x => ⟨fun h => ⟨fun _ => x, h, by simp, rfl⟩, fun ⟨l, h, _, e⟩ => e ▸ h⟩
      | succ k ih =>
        intro x
        simp only [Part.mem_bind_iff, ih]
        constructor
        · rintro ⟨i, ⟨l, h0, hs, rfl⟩, hx⟩
          refine ⟨fun y => if y ≤ k then l y else x, by simpa using h0, fun y hy => ?_, by simp⟩
          rcases Nat.lt_or_ge y k with c | c
          · simpa [show y ≤ k by omega, show y + 1 ≤ k by omega] using hs y c
          · obtain rfl : y = k := by omega
            simpa using hx
        · rintro ⟨l, h0, hs, rfl⟩
          exact ⟨l k, ⟨l, h0, fun y hy => hs y (by omega), rfl⟩, hs k (by omega)⟩
    refine (key _ _ _).trans ?_
    constructor
    · rintro ⟨l, h0, hs, e⟩
      let L := (List.range ((Nat.unpair (v 0)).2 + 1)).map l
      have b : ∀ y ≤ (Nat.unpair (v 0)).2, Nat.beta (Nat.unbeta L) y = l y := fun y hy => by
        have := Nat.beta_unbeta_coe L ⟨y, by simp [L]; omega⟩
        simpa [L] using this
      refine ⟨(Nat.unpair (v 0)).1, (Nat.unpair (v 0)).2, Nat.unbeta L, ⟨⟨Nat.pair_unpair _, _, rfl, ?_⟩, fun y _ hy => ?_⟩, ?_⟩
      · rw [b 0 (Nat.zero_le _)]; exact h0
      · refine ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
        rw [b y (by omega), b (y + 1) (by omega)]; exact hs y hy
      · rw [b _ le_rfl]; exact e
    · rintro ⟨a, k, s, ⟨⟨h1, z, rfl, h2⟩, h3⟩, h4⟩
      rw [← h1, Nat.unpair_pair]
      refine ⟨Nat.beta s, h2, fun y hy => ?_, h4⟩
      obtain ⟨i, j, p, q, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩ := h3 y (le_of_lt hy) hy
      exact h
  | @rfind f _ hf =>
    -- variables: 0 = y, 1 = the argument, 2 = the value
    have step : Sg (n := 3) fun v => v 0 < v 2 → ∃ z q, (Nat.pair (v 1) (v 0) = q ∧ 0 < z) ∧ z ∈ f q := by
      have a := (((sg_pair (n := 5) (.var 3) (.var 2) (.var 0)).and (sg_lt .zero (.var 1))).and (hf.at 0 1)).ex.ex
      have b : Sg (n := 3) fun v => v 2 < v 0 + 1 := sg_lt (.var 2) (.succ (.var 0))
      refine (b.or a).of_iff fun v => ?_
      change _ ↔ _ ∨ ∃ z q, (Nat.pair (v 1) (v 0) = q ∧ 0 < z) ∧ z ∈ f q
      constructor
      · intro h
        rcases Nat.lt_or_ge (v 0) (v 2) with l | l
        · exact .inr (h l)
        · exact .inl (by omega)
      · rintro (h | h) l
        · omega
        · exact h
    refine ((((sg_eq (n := 4) (.var 1) .zero).and (sg_pair (.var 2) (.var 3) (.var 0))).and (hf.at 0 1)).ex.ex.and
      (step.all 1)).of_iff fun v => ?_
    change _ ↔ (∃ z q, (z = 0 ∧ Nat.pair (v 0) (v 1) = q) ∧ z ∈ f q) ∧
      ∀ y ≤ v 1, y < v 1 → ∃ z q, (Nat.pair (v 0) y = q ∧ 0 < z) ∧ z ∈ f q
    rw [Nat.mem_rfind]
    simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      refine ⟨⟨0, _, ⟨rfl, rfl⟩, hz⟩, fun y _ hy => ?_⟩
      obtain ⟨z, hz, h⟩ := h hy
      exact ⟨z, _, ⟨rfl, Nat.pos_of_ne_zero h⟩, hz⟩
    · rintro ⟨⟨z, q, ⟨rfl, rfl⟩, hz⟩, h⟩
      refine ⟨⟨0, hz, rfl⟩, fun {y} hy => ?_⟩
      obtain ⟨z, q, ⟨rfl, h0⟩, hz⟩ := h y (le_of_lt hy) hy
      exact ⟨z, hz, h0.ne'⟩

end LogicUnity.CrossRepo.BoundedForm


import MeasColGrid
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigPair

/-!
# Names in closed form; the condition on the sets

* `val_typein`: in a well-founded order the name (j, a, b) has the value κ_j + ω·a + b; for j = 0 the value is ω·a + b if a > 0, and
  b − 1 if a = 0.
* `IsRule`, `compare_iff_rule`: **for coloured orders the names can be compared by a program iff there is a computable rule for names**: a
  computable set of names, a computable step "the next element with the colour c", and a computable order of the names. That the
  colouring is computable where this makes sense (below ω) follows (`words_compare`) and does not suffice.
* `above_compare`: if some element is the first of its colour, and the elements after it have the colours f(K 0), f(K 1), … for a set K of
  numbers that is infinite with infinite complement, then a program for comparison computes K.
-/

namespace LogicUnity.CrossRepo.MainBench
open Set Ordinal MainCoitPart

set_option autoImplicit false

universe a b u

/-! ### Closed form -/

section Closed
variable {O : Type b} [LinearOrder O] [WellFoundedLT O] {P : O → Prop} {sc nl : WithBot O → O}

/-- The position of x: the order type of the elements below x. -/
noncomputable def pos (x : O) : Ordinal.{b} := typein (· < · : O → O → Prop) x
theorem pos_lt {x y : O} : pos x < pos y ↔ x < y := typein_lt_typein _
theorem pos_le {x y : O} : pos x ≤ pos y ↔ x ≤ y := by rw [← not_lt, pos_lt, not_lt]
theorem pos_init {o : Ordinal.{b}} {x : O} (h : o < pos x) : ∃ y, y < x ∧ pos y = o := by
  obtain ⟨y, rfl⟩ := typein_surj (· < · : O → O → Prop) (h.trans (typein_lt_type _ x))
  exact ⟨y, pos_lt.mp h, rfl⟩

variable (G : Grid (fun x : O => Der 1 x) P sc nl)
include G

theorem pos_sc_bot : pos (sc ⊥) = 0 := by
  by_contra h
  obtain ⟨y, h1, -⟩ := pos_init (pos_iff_ne_zero.mpr h)
  exact absurd (G.sc2 ⊥ y (WithBot.bot_lt_coe y)) (not_le.mpr h1)

theorem pos_sc (x : O) : pos (sc x) = pos x + 1 := by
  refine le_antisymm (not_lt.mp fun h => ?_) (Order.add_one_le_of_lt (pos_lt.mpr (WithBot.coe_lt_coe.mp (G.sc1 x))))
  obtain ⟨y, h1, h2⟩ := pos_init h
  exact absurd (G.sc2 x y (WithBot.coe_lt_coe.mpr (pos_lt.mp (by rw [h2]; exact lt_add_one _)))) (not_le.mpr h1)

/-- Limits have limit positions, and conversely. -/
theorem pos_der (x : O) : Der 1 x ↔ Order.IsSuccLimit (pos x) := by
  constructor
  · rintro ⟨⟨y, hy⟩, h⟩
    refine ⟨fun m => absurd (pos_lt.mpr hy) (not_lt.mpr (m (pos_lt.mpr hy).le)), fun o k => ?_⟩
    obtain ⟨z, h1, rfl⟩ := pos_init k.1
    obtain ⟨z', h2, h3, -⟩ := h z h1
    exact k.2 (pos_lt.mpr h3) (pos_lt.mpr h2)
  · intro h
    obtain ⟨y, hy, -⟩ := pos_init (h.bot_lt)
    refine ⟨⟨y, hy⟩, fun y hy => ⟨sc y, ?_, WithBot.coe_lt_coe.mp (G.sc1 y), y, WithBot.coe_lt_coe.mp (G.sc1 y)⟩⟩
    rw [← pos_lt, pos_sc G, ← Order.succ_eq_add_one]
    exact h.succ_lt (pos_lt.mpr hy)

theorem pos_nl {o : Ordinal.{b}} {x : WithBot O} (hx : ∀ y : O, x < y ↔ o ≤ pos y) : pos (nl x) = o + ω := by
  have l := (pos_der G _).mp (G.nl3 x)
  refine le_antisymm (not_lt.mp fun h => ?_) ?_
  · obtain ⟨y, h1, h2⟩ := pos_init h
    refine absurd (G.nl2 x y ((hx y).mpr (by rw [h2]; exact le_self_add)) ((pos_der G y).mpr ?_)) (not_le.mpr h1)
    rw [h2]; exact isSuccLimit_add _ isSuccLimit_omega0
  · refine (add_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun d hd => ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hd
    have h0 := (hx _).mp (G.nl1 x)
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h1 := ih (Ordinal.natCast_lt_omega0 n)
      -- o + n is not the limit itself, unless n = 0
      have : o + (n : Ordinal.{b}) < pos (nl x) := by
        refine lt_of_le_of_ne h1 fun e => ?_
        cases n with
        | zero =>
          -- the first element above x is no limit
          have e1 : pos (sc x) ≤ o := not_lt.mp fun k => by
            obtain ⟨y, h2, h3⟩ := pos_init k
            exact absurd (G.sc2 x y ((hx y).mpr h3.ge)) (not_le.mpr h2)
          have : nl x = sc x := le_antisymm (pos_le.mp (by rw [← e, Nat.cast_zero, add_zero]; exact (hx _).mp (G.sc1 x))) (G.sc2 x _ (G.nl1 x))
          exact G.sc3 x (this ▸ G.nl3 x)
        | succ n =>
          rw [← e, Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one] at l
          exact Order.not_isSuccLimit_succ _ l
      rw [Nat.cast_succ, ← add_assoc]
      exact Order.add_one_le_of_lt this

theorem pos_nl_bot : pos (nl ⊥) = ω := by
  rw [pos_nl G (o := 0) fun y => iff_of_true (WithBot.bot_lt_coe y) zero_le, zero_add]

theorem pos_nl_coe (x : O) : pos (nl x) = pos x + ω := by
  rw [pos_nl G (o := pos x + 1) fun y => by rw [WithBot.coe_lt_coe, ← pos_lt, ← Order.succ_eq_add_one, Order.succ_le_iff], add_assoc, one_add_omega0]

theorem pos_scN (n : ℕ) (x : O) : ∃ y : O, scN sc n x = y ∧ pos y = pos x + n := by
  induction n with
  | zero => exact ⟨x, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := ih
    exact ⟨sc y, by rw [scN_succ, h1], by rw [pos_sc G, h2, Nat.cast_succ, add_assoc]⟩

theorem pos_nlN (n : ℕ) (x : O) : ∃ y : O, scN nl n x = y ∧ pos y = pos x + ω * n := by
  induction n with
  | zero => exact ⟨x, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := ih
    exact ⟨nl y, by rw [scN_succ, h1], by rw [pos_nl_coe G, h2, Nat.cast_succ, mul_add, mul_one, add_assoc]⟩

omit [WellFoundedLT O] [LinearOrder O] G in
theorem scN_shift (f : WithBot O → O) (n : ℕ) (x : WithBot O) : scN f (n+1) x = scN f n (f x) := rfl

/-- The value of the name (j, a, b), if k j is the position of point number j. -/
noncomputable def clo (k : ℕ → Ordinal.{b}) : ℕ × ℕ × ℕ → Ordinal.{b}
  | (0, 0, b) => ((b-1 : ℕ) : Ordinal.{b})
  | (0, a+1, b) => ω * ((a+1 : ℕ) : Ordinal.{b}) + b
  | (j+1, a, b) => k j + ω * a + b

/-- **Names in closed form.** -/
theorem val_typein {I : Type u} [LinearOrder I] {pt : I → O} (g : Good I) {k : ℕ → Ordinal.{b}} (hk : ∀ j i, Nth j i → k j = pos (pt i))
    (s : ℕ × ℕ × ℕ) (hs : Has I s.1) {y : O} (h : valT sc nl pt s = y) : pos y = clo k s := by
  obtain ⟨j, a, b⟩ := s
  have two (x : O) : ∃ y : O, scN sc b (scN nl a x) = y ∧ pos y = pos x + ω * a + b := by
    obtain ⟨z, h1, h2⟩ := pos_nlN G a x
    obtain ⟨y, h3, h4⟩ := pos_scN G b z
    exact ⟨y, by rw [h1, h3], by rw [h4, h2]⟩
  cases j with
  | succ j =>
    obtain ⟨i, hi⟩ := g j hs
    obtain ⟨y', h1, h2⟩ := two (pt i)
    have : valT sc nl pt (j+1, a, b) = y' := by
      change scN sc b (scN nl a (ptN pt (j+1))) = _
      rw [ptN_eq hi, h1]
    rw [h] at this
    obtain rfl := WithBot.coe_injective this
    rw [h2, clo, hk j i hi]
  | zero =>
    change scN sc b (scN nl a ⊥) = _ at h
    cases a with
    | succ a =>
      obtain ⟨z, h1, h2⟩ := pos_nlN G a (nl ⊥)
      obtain ⟨y', h3, h4⟩ := pos_scN G b z
      rw [scN_shift, h1, h3] at h
      obtain rfl := WithBot.coe_injective h
      rw [h4, h2, pos_nl_bot G, clo]
      congr 1
      rw [add_comm a 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    | zero =>
      cases b with
      | zero => exact absurd h (WithBot.bot_ne_coe)
      | succ b =>
        obtain ⟨y', h1, h2⟩ := pos_scN G b (sc ⊥)
        change scN sc (b+1) ⊥ = _ at h
        rw [scN_shift, h1] at h
        obtain rfl := WithBot.coe_injective h
        rw [h2, pos_sc_bot G, zero_add, clo]; rfl
end Closed

/-! ### The condition: a computable rule for names -/

section Rule
variable {C : Type} [Primcodable C]

/-- **A computable rule for names** of a coloured order: names with a computable step to the next element of a given colour and a computable
order. `ok s` says that s names something, `v s` is what it names, `s₀` is the name of the place before all elements. -/
structure IsRule (w : CW.{b} C) {N : Type} [Primcodable N] (step : N → C → Option N) (le : N × N → Bool) (ok : N → Prop) (v : N → WithBot w.O) (s₀ : N) : Prop where
  cstep : Computable₂ step
  cle : Computable le
  greedy : Greedy w.col step ok v
  ok0 : ok s₀
  bot0 : v s₀ = ⊥
  leq : ∀ a b, ok a → ok b → (le (a, b) = true ↔ v a ≤ v b)

/-- One more point. -/
theorem snoc_copy {w : CW.{b} C} {p : List C} {e : Fin p.length → w.O} (he : (words C).Copy p w e) {x : w.O} (hx : ∀ i, e i < x) :
    ∃ d : Fin (p ++ [w.col x]).length → w.O, (words C).Copy (p ++ [w.col x]) w d ∧ (∀ i (h : i < p.length) (h'), d ⟨i, h'⟩ = e ⟨i, h⟩) ∧ ∀ h', d ⟨p.length, h'⟩ = x := by
  have len : (p ++ [w.col x]).length = p.length + 1 := by simp
  refine ⟨fun i => if h : i.1 < p.length then e ⟨i.1, h⟩ else x, ⟨fun i j l => ?_, fun i => ?_⟩, fun i h h' => dif_pos h, fun h' => dif_neg (lt_irrefl _)⟩
  · have l : i.1 < j.1 := l
    have hj := j.2.trans_eq len
    have hi : i.1 < p.length := by omega
    simp only [dif_pos hi]
    split_ifs with h
    · exact he.1 l
    · exact hx _
  · have hi := i.2.trans_eq len
    simp only [List.get_eq_getElem]
    split_ifs with h
    · rw [List.getElem_append_left h]; exact he.2 ⟨i.1, h⟩
    · have : i.1 = p.length := by omega
      simp [this]

theorem init_copy {w : CW.{b} C} {p : List C} {c : C} {d : Fin (p ++ [c]).length → w.O} (hd : (words C).Copy (p ++ [c]) w d) :
    (words C).Copy p w fun i => d ⟨i.1, by rw [List.length_append]; exact Nat.lt_add_right _ i.2⟩ :=
  ⟨fun _ _ l => hd.1 l, fun i => (hd.2 _).trans (show (p ++ [c])[i.1]'_ = p[i.1] from List.getElem_append_left i.2)⟩

theorem last_col {w : CW.{b} C} {p : List C} {c : C} {d : Fin (p ++ [c]).length → w.O} (hd : (words C).Copy (p ++ [c]) w d) (h) : w.col (d ⟨p.length, h⟩) = c :=
  (hd.2 _).trans (by simp)

open Classical in
/-- The last point of the least copy of p; ⊥ for the empty word. -/
noncomputable def lastV (w : CW.{b} C) (p : List C) : WithBot w.O :=
  if h : (∃ d : Fin p.length → w.O, (words C).LeastCopy p w d) ∧ 0 < p.length then ((h.1.choose ⟨p.length - 1, by have := h.2; omega⟩ : w.O) : WithBot w.O) else ⊥

theorem lastV_eq {w : CW.{b} C} {p : List C} {d : Fin p.length → w.O} (hd : (words C).LeastCopy p w d) (h : 0 < p.length) :
    lastV w p = d ⟨p.length - 1, by omega⟩ := by
  have k : (∃ d : Fin p.length → w.O, (words C).LeastCopy p w d) ∧ 0 < p.length := ⟨⟨d, hd⟩, h⟩
  rw [lastV, dif_pos k]
  have := Level.least_unique k.1.choose_spec hd
  exact congrArg (fun x : w.O => (x : WithBot w.O)) (congrFun this _)

theorem lastV_lt {w : CW.{b} C} {p : List C} {d : Fin p.length → w.O} (hd : (words C).LeastCopy p w d) (x : w.O) : lastV w p < x ↔ ∀ i, d i < x := by
  rcases Nat.eq_zero_or_pos p.length with h | h
  · refine iff_of_true ?_ fun i => absurd i.2 (by omega)
    rw [lastV, dif_neg (by omega)]; exact WithBot.bot_lt_coe x
  · rw [lastV_eq hd h, WithBot.coe_lt_coe]
    refine ⟨fun k i => lt_of_le_of_lt (hd.1.1.monotone (show i.1 ≤ p.length - 1 from by have := i.2; omega)) k, fun k => k _⟩

/-- **The names can be compared by a program iff there is a computable rule for names.** -/
theorem compare_iff_rule (w : CW.{b} C) : (words C).Compare w ↔
    ∃ (N : Type) (_ : Primcodable N) (step : N → C → Option N) (le : N × N → Bool) (ok : N → Prop) (v : N → WithBot w.O) (s₀ : N), IsRule w step le ok v s₀ := by
  constructor
  · rintro ⟨t, ht, k⟩
    have lst (p : List C) (hp : (words C).Occurs p w) : ∃ d : Fin p.length → w.O, (words C).LeastCopy p w d := by
      obtain ⟨c, -, h, -⟩ := k p p hp hp; exact ⟨c, h⟩
    let le : List C × List C → Bool := fun q => bif q.1.length == 0 then true else bif q.2.length == 0 then false else t ((q.1, q.1.length - 1), (q.2, q.2.length - 1))
    have cl : Computable fun p : List C => p.length := Computable.list_length
    have cz : Computable fun p : List C => (p.length == 0) := Primrec.beq.to_comp.comp cl (.const 0)
    have cm : Computable fun p : List C => (p, p.length - 1) := Computable.id.pair (Primrec.pred.to_comp.comp cl)
    refine ⟨List C, inferInstance, fun s c => some (s ++ [c]), le, fun s => (words C).Occurs s w, lastV w, [],
      ⟨?_, ?_, ⟨?_, ?_⟩, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_⟩⟩
    · exact (Computable.option_some.comp (Primrec.list_append.to_comp.comp .fst (Primrec.list_cons.to_comp.comp .snd (.const [])))).to₂
    · exact Computable.cond (cz.comp .fst) (.const true) (Computable.cond (cz.comp .snd) (.const false) (ht.comp ((cm.comp .fst).pair (cm.comp .snd))))
    · rintro s c _ hs ⟨⟩ hs'
      obtain ⟨e, he⟩ := lst s hs
      obtain ⟨d, hd⟩ := lst _ hs'
      have len : (s ++ [c]).length = s.length + 1 := by simp
      have ll : s.length < (s ++ [c]).length := by omega
      refine ⟨d ⟨s.length, ll⟩, ?_, ?_, last_col hd.1 ll, fun x hx cx => ?_⟩
      · rw [lastV_eq hd (by omega)]
        exact congrArg (fun i => ((d i : w.O) : WithBot w.O)) (Fin.ext (show (s ++ [c]).length - 1 = s.length by omega))
      · refine (lastV_lt he _).mpr fun i => lt_of_le_of_lt (he.2 _ (init_copy hd.1) i) (hd.1.1 i.2)
      · subst cx
        obtain ⟨d', h1, -, h2⟩ := snoc_copy he.1 ((lastV_lt he x).mp hx)
        exact (hd.2 d' h1 ⟨s.length, ll⟩).trans (h2 ll).le
    · intro s c hs h x hx cx
      subst cx
      obtain ⟨e, he⟩ := lst s hs
      obtain ⟨d', h1, -⟩ := snoc_copy he.1 ((lastV_lt he x).mp hx)
      exact h _ rfl ⟨d', h1⟩
    · rw [lastV, dif_neg (by simp)]
    · intro (p : List C) (q : List C) hp hq
      obtain ⟨(c : Fin p.length → w.O), (d : Fin q.length → w.O), hc, hd, e⟩ := k p q hp hq
      rcases Nat.eq_zero_or_pos p.length with h | h
      · have : lastV w p = ⊥ := by rw [lastV, dif_neg (by omega)]
        simp [le, h, this]
      rcases Nat.eq_zero_or_pos q.length with h' | h'
      · have : lastV w q = ⊥ := by rw [lastV, dif_neg (by omega)]
        rw [this, lastV_eq hc h]
        have e1 : (p.length == 0) = false := beq_eq_false_iff_ne.mpr h.ne'
        simp [le, h', e1]
      · have e1 : (p.length == 0) = false := beq_eq_false_iff_ne.mpr h.ne'
        have e2 : (q.length == 0) = false := beq_eq_false_iff_ne.mpr h'.ne'
        simp only [le, e1, e2, cond_false]
        rw [lastV_eq hc h, lastV_eq hd h', WithBot.coe_le_coe]
        exact e ⟨p.length - 1, Nat.sub_lt h Nat.one_pos⟩ ⟨q.length - 1, Nat.sub_lt h' Nat.one_pos⟩
  · rintro ⟨N, _, step, le, ok, v, s₀, R⟩
    exact ⟨_, cmp_comp R.cstep s₀ R.cle, greedy_tests R.greedy R.ok0 R.bot0 R.leq⟩
end Rule

/-! ### Colours above an element that is the first of its colour -/

section Above
variable {C : Type} [Primcodable C] {w : CW.{b} C} {K : ℕ → Prop} {r : ℕ → w.O} {f : Bool → C}

open Classical in
/-- The colours of r 0, …, r n, then b. -/
noncomputable def wd (c : C) (f : Bool → C) (K : ℕ → Prop) (n : ℕ) (b : Bool) : List C := (c :: (List.range n).map fun i => f (decide (K i))) ++ [f b]

omit [Primcodable C] in
theorem wd_len (c : C) (n b) : (wd c f K n b).length = n + 2 := by simp [wd]

open Classical in
theorem above_compare (hr : StrictMono r) (init : ∀ n x, r 0 ≤ x → x < r n → ∃ m, x = r m) (first : ∀ x, w.col x = w.col (r 0) → r 0 ≤ x)
    (hf : Function.Injective f) (hK : ∀ n, w.col (r (n+1)) = f (decide (K n))) (i1 : ∀ n, ∃ m ≥ n, K m) (i2 : ∀ n, ∃ m ≥ n, ¬ K m)
    (h : (words C).Compare w) : ComputablePred K := by
  obtain ⟨t, ht, k⟩ := h
  let W := wd (w.col (r 0)) f K
  have len (n b) : (W n b).length = n + 2 := wd_len _ n b
  have g0 (n b) (h) : (W n b).get ⟨0, h⟩ = w.col (r 0) := by simp [W, wd]
  have g1 (n b i) (hi : i < n) (h) : (W n b).get ⟨i+1, h⟩ = f (decide (K i)) := by
    simp [W, wd, hi]
  have g2 (n b) (h) : (W n b).get ⟨n+1, h⟩ = f b := by simp [W, wd]
  -- the copy that ends at r (m+1)
  have cop (n m b) (hm : n ≤ m) (cm : decide (K m) = b) : (words C).Copy (W n b) w fun i => r (if i.1 < n+1 then i.1 else m+1) := by
    refine ⟨fun i j l => hr ?_, fun ⟨i, hi⟩ => ?_⟩
    · have := i.2.trans_eq (len n b); have := j.2.trans_eq (len n b); have l : i.1 < j.1 := l
      split_ifs <;> omega
    · have hi' := hi.trans_eq (len n b)
      rcases i with _ | i
      · rw [g0]; simp
      · by_cases l : i < n
        · rw [g1 n b i l hi]; simp [l, hK]
        · obtain rfl : i = n := by omega
          rw [g2]; simp [hK, cm]
  have low (n b) (e) (he : (words C).Copy (W n b) w e) : ∀ i (hi : i < (W n b).length), r i ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => exact fun hi => first _ ((he.2 _).trans (g0 n b hi))
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.lt_of_succ_lt hi)
      have h2 : (e ⟨i, Nat.lt_of_succ_lt hi⟩ : w.O) < e ⟨i+1, hi⟩ := he.1 (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (W n b).length) < ⟨i+1, hi⟩ from Nat.lt_succ_self i)
      by_contra l
      have l := not_le.mp l
      obtain ⟨m, e1⟩ := init (i+1) _ ((hr.monotone i.zero_le).trans (h1.trans h2.le)) l
      have a1 := hr.lt_iff_lt.mp ((h1.trans_lt h2).trans_eq e1)
      have a2 := hr.lt_iff_lt.mp (e1.symm.trans_lt l)
      omega
  have last (n m b) (hm : n ≤ m) (cm : decide (K m) = b) (lm : ∀ i, n ≤ i → decide (K i) = b → m ≤ i) (d) (hd : (words C).LeastCopy (W n b) w d) (h) :
      d ⟨n+1, h⟩ = r (m+1) := by
    refine le_antisymm ((hd.2 _ (cop n m b hm cm) ⟨n+1, h⟩).trans (le_of_eq (congrArg r (if_neg (lt_irrefl _))))) (not_lt.mp fun l => ?_)
    have h1 := low n b d hd.1 (n+1) h
    obtain ⟨q, e1⟩ := init (m+1) _ ((hr.monotone (Nat.zero_le _)).trans h1) l
    have a1 := hr.le_iff_le.mp (h1.trans_eq e1)
    have a2 := hr.lt_iff_lt.mp (e1.symm.trans_lt l)
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q-1, by omega⟩
    have c1 : w.col (d ⟨n+1, h⟩) = f b := (hd.1.2 _).trans (g2 n b h)
    rw [e1, hK] at c1
    have := lm q (by omega) (hf c1)
    omega
  have step (n : ℕ) : t ((W n true, n+1), (W n false, n+1)) = true ↔ K n := by
    have a1 := Nat.find_spec (i1 n); have a2 := Nat.find_spec (i2 n)
    have e1 (i) (l : n ≤ i) (q : decide (K i) = true) : Nat.find (i1 n) ≤ i := Nat.find_min' _ ⟨l, of_decide_eq_true q⟩
    have e2 (i) (l : n ≤ i) (q : decide (K i) = false) : Nat.find (i2 n) ≤ i := Nat.find_min' _ ⟨l, of_decide_eq_false q⟩
    obtain ⟨c, d, hc, hd, e⟩ := k _ _ ⟨_, cop n _ true a1.1 (decide_eq_true a1.2)⟩ ⟨_, cop n _ false a2.1 (decide_eq_false a2.2)⟩
    have r1 := last n _ true a1.1 (decide_eq_true a1.2) e1 c hc ((Nat.lt_succ_self _).trans_eq (len n _).symm)
    have r2 := last n _ false a2.1 (decide_eq_false a2.2) e2 d hd ((Nat.lt_succ_self _).trans_eq (len n _).symm)
    refine (e ⟨n+1, (Nat.lt_succ_self _).trans_eq (len n _).symm⟩ ⟨n+1, (Nat.lt_succ_self _).trans_eq (len n _).symm⟩).trans ?_
    rw [r1, r2]
    refine (show r _ ≤ r _ ↔ _ from hr.le_iff_le).trans (Nat.add_le_add_iff_right.trans ?_)
    refine ⟨fun l => ?_, fun q => (e1 n le_rfl (decide_eq_true q)).trans a2.1⟩
    by_contra q
    have := e2 n le_rfl (decide_eq_false q)
    exact a2.2 ((show Nat.find (i2 n) = Nat.find (i1 n) by omega) ▸ a1.2)
  -- the program
  let mk (b : Bool) (l : List Bool) : List C := (w.col (r 0) :: l.map f) ++ [f b]
  let F : ℕ → List Bool := fun n => n.rec [] fun n l => l ++ [t ((mk true l, n+1), (mk false l, n+1))]
  have hF (n) : F n = (List.range n).map fun i => decide (K i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change F n ++ [t ((mk true (F n), n+1), (mk false (F n), n+1))] = _
      rw [ih, List.range_succ, List.map_append]
      refine congrArg (fun b => (List.range n).map (fun i => decide (K i)) ++ [b]) ?_
      have e (b) : mk b ((List.range n).map fun i => decide (K i)) = W n b := by simp [mk, W, wd]
      rw [e, e, Bool.eq_iff_iff, step n, decide_eq_true_iff]
  have cf : Primrec f := Primrec.dom_finite f
  have cmk (b : Bool) : Computable (mk b) :=
    (Primrec.list_append.comp (Primrec.list_cons.comp (.const _) (Primrec.list_map .id (cf.comp .snd).to₂)) (.const [f b])).to_comp
  have cF : Computable F := by
    have l : Computable fun x : ℕ × (ℕ × List Bool) => x.2.2 := Computable.snd.comp .snd
    have n1 : Computable fun x : ℕ × (ℕ × List Bool) => x.2.1 + 1 := Computable.succ.comp (Computable.fst.comp .snd)
    have g : Computable₂ fun (_ : ℕ) (x : ℕ × List Bool) => x.2 ++ [t ((mk true x.2, x.1+1), (mk false x.2, x.1+1))] :=
      Primrec.list_append.to_comp.comp l (Primrec.list_cons.to_comp.comp (ht.comp ((((cmk true).comp l).pair n1).pair (((cmk false).comp l).pair n1))) (.const []))
    exact Computable.nat_rec .id (.const []) g
  refine computablePred_of (f := fun n => (F (n+1)).getD n false) ((Primrec.list_getD false).to_comp.comp (cF.comp Computable.succ) .id) fun n => ?_
  refine (iff_of_eq (congrArg (fun l : List Bool => l.getD n false = true) (hF (n+1)))).trans ?_
  simp
end Above

end LogicUnity.CrossRepo.MainBench
#print axioms LogicUnity.CrossRepo.MainBench.val_typein
#print axioms LogicUnity.CrossRepo.MainBench.compare_iff_rule
#print axioms LogicUnity.CrossRepo.MainBench.above_compare

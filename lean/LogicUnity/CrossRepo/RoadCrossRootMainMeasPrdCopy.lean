import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdFact

/-!
# Copies of the patterns, and their least copies

`CopT r h D x`: the points x of the iterate of (order, +, ·) have the signed facts of D.
* `pair`, `tst_tr`: a fact on order, sums, products and indecomposability of words depends on the order of the letters only.
* `cop_iff`: the copies of D are the values of the words at letters with the facts of D on letters; the other facts are decided once and for all (`Stat`).
* `least_tr`: along a well-order, D has a copy iff its translation has one, and the least copy of the translation gives the letters of the least copy of D.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasSum (plus pt ex ev term Tm Fine Over supp over_supp ex_right fine_nonempty)
open LogicUnity.CrossRepo.MainMeasExp (patx Cop IsLeast')
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasFin
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false

universe u v w

/-! ### Words of the pattern -/

section Words
variable {D : Dat}

theorem wrd_get (s : ℕ) {a : ℕ} (ha : a < D.1) : (wrd D (s+1)).getD a [] = (w0 D a ++ D.2.flatMap (w1 (wrd D s) a)).take 1 := by
  simp [wrd, List.getD, ha]

theorem wrd_lt : ∀ (s : ℕ) {a : ℕ} {W : Wd}, W ∈ (wrd D s).getD a [] → a < D.1
  | 0, a, W, hW => absurd hW (by simp [wrd])
  | s+1, a, W, hW => by
    by_contra c
    rw [List.getD_eq_default _ _ (by simp [wrd]; omega)] at hW
    exact absurd hW List.not_mem_nil

/-- The ways to get a word. -/
theorem wrd_cases {s a : ℕ} {W : Wd} (hW : W ∈ (wrd D (s+1)).getD a []) :
    (Lr D a ∧ W = [[a]]) ∨ (((1, a, a, a), true) ∈ D.2 ∧ W = []) ∨ (((2, a, a, a), true) ∈ D.2 ∧ ((3, a, a, a), true) ∈ D.2 ∧ W = [[]]) ∨
    (∃ b c A B, ((1, b, c, a), true) ∈ D.2 ∧ A ∈ (wrd D s).getD b [] ∧ B ∈ (wrd D s).getD c [] ∧ W = A ++ B) ∨
    ∃ b c A B, ((2, b, c, a), true) ∈ D.2 ∧ [A] ∈ (wrd D s).getD b [] ∧ [B] ∈ (wrd D s).getD c [] ∧ W = [A ++ B] := by
  have h0 := hW
  rw [wrd_get s (wrd_lt _ hW)] at h0
  clear hW
  replace h0 := List.mem_of_mem_take h0
  rcases List.mem_append.mp h0 with hW | hW
  · unfold w0 at hW
    rcases List.mem_append.mp hW with hW | hW
    · split_ifs at hW with c
      · exact .inl ⟨c, List.mem_singleton.mp hW⟩
      · exact absurd hW List.not_mem_nil
    rcases List.mem_append.mp hW with hW | hW
    · split_ifs at hW with c
      · exact .inr (.inl ⟨c, List.mem_singleton.mp hW⟩)
      · exact absurd hW List.not_mem_nil
    · split_ifs at hW with c
      · exact .inr (.inr (.inl ⟨c.1, c.2, List.mem_singleton.mp hW⟩))
      · exact absurd hW List.not_mem_nil
  · obtain ⟨⟨⟨k, b, c, a'⟩, sg⟩, hf, h1⟩ := List.mem_flatMap.mp hW
    clear hW h0
    unfold w1 at h1
    split_ifs at h1 with c1 c2 c3
    · obtain ⟨rfl, rfl⟩ := c1
      simp only at c2; subst c2
      obtain ⟨A, hA, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h2
      exact .inr (.inr (.inr (.inl ⟨b, c, A, B, hf, hA, hB, rfl⟩)))
    · obtain ⟨rfl, rfl⟩ := c1
      simp only at c3; subst c3
      obtain ⟨A, hA, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨B, hB, h3⟩ := List.mem_flatMap.mp h2
      split_ifs at h3 with c4
      · obtain ⟨A, rfl⟩ := List.length_eq_one_iff.mp c4.1
        obtain ⟨B, rfl⟩ := List.length_eq_one_iff.mp c4.2
        refine .inr (.inr (.inr (.inr ⟨b, c, A, B, hf, hA, hB, ?_⟩)))
        simpa using h3
      · exact absurd h3 List.not_mem_nil
    · exact absurd h1 List.not_mem_nil
    · exact absurd h1 List.not_mem_nil

/-- Words consist of letters. -/
theorem wrd_lr : ∀ (s : ℕ) {a : ℕ} {W : Wd}, W ∈ (wrd D s).getD a [] → ∀ L ∈ W, ∀ b ∈ L, Lr D b
  | 0, _, _, hW => absurd hW (by simp [wrd])
  | s+1, a, W, hW => by
    intro L hL b hb
    rcases wrd_cases hW with ⟨c, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨b', c, A, B, -, hA, hB, rfl⟩ | ⟨b', c, A, B, -, hA, hB, rfl⟩
    · obtain rfl := List.mem_singleton.mp hL
      obtain rfl := List.mem_singleton.mp hb; exact c
    · exact absurd hL List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp hL; exact absurd hb List.not_mem_nil
    · rcases List.mem_append.mp hL with hL | hL
      exacts [wrd_lr s hA L hL b hb, wrd_lr s hB L hL b hb]
    · obtain rfl := List.mem_singleton.mp hL
      rcases List.mem_append.mp hb with hb | hb
      exacts [wrd_lr s hA A List.mem_cons_self b hb, wrd_lr s hB B List.mem_cons_self b hb]

theorem wo_mem (G : Good D) {a : ℕ} (ha : a < D.1) : wo D a ∈ (wrd D D.1).getD a [] := by
  have := G.1 a ha
  unfold wo
  generalize (wrd D D.1).getD a [] = l at *
  cases l with
  | nil => exact absurd rfl this
  | cons W l => exact List.mem_cons_self

theorem wo_lr (G : Good D) {a : ℕ} (ha : a < D.1) : ∀ L ∈ wo D a, ∀ b ∈ L, Lr D b := wrd_lr _ (wo_mem G ha)

theorem wo_letter {a : ℕ} (ha : a < D.1) (l : Lr D a) : wo D a = [[a]] := by
  obtain ⟨n, hn⟩ : ∃ n, D.1 = n + 1 := ⟨D.1 - 1, by omega⟩
  rw [wo, hn, wrd_get n ha, w0, if_pos l]; rfl

end Words

/-! ### Facts on words -/

section Transfer
variable {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J] {τ : ℕ → Nm I} {τ' : ℕ → Nm J}

/-- The terms of a product come from the factors. -/
theorem mulx_sub (A B : Tx I) : (mulx A B).flatten ⊆ A.flatten ++ B.flatten := by
  intro t ht
  obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
  unfold mulx at hL
  split_ifs at hL
  · exact absurd hL List.not_mem_nil
  · obtain ⟨K, hK, hL⟩ := List.mem_flatMap.mp hL
    unfold mulo at hL
    split_ifs at hL
    · exact List.mem_append_left _ (List.mem_flatten.mpr ⟨L, hL, ht⟩)
    · rw [List.mem_singleton.mp hL] at ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases lead_mem (N := A) with c | c
        · exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, c, ht⟩)
        · rw [c] at ht; exact absurd ht List.not_mem_nil
      · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨K, hK, ht⟩)

theorem supp_app {L L' : Tm I} {F : Finset I} (a : supp L ⊆ F) (b : supp L' ⊆ F) : supp (L ++ L') ⊆ F := by
  intro i hi
  rw [supp, List.mem_toFinset, List.mem_filterMap] at hi
  obtain ⟨t, ht, e⟩ := hi
  rcases List.mem_append.mp ht with ht | ht
  exacts [a (over_supp _ ht i e), b (over_supp _ ht i e)]

omit [LinearOrder I] in
/-- The value of a word. -/
theorem evx_sub {θ : Cardinal.{u}} {s : I → Pt θ} {A : List ℕ} {W : Wd} (hW : ∀ L ∈ W, ∀ a ∈ L, a ∈ A)
    (H : ∀ a ∈ A, ∀ i, (τ a).1 = some i → ω ^ (s i : Ordinal.{u}) = s i) :
    evx s (sub τ W) = (W.map fun L => ω ^ (L.map fun a => ω ^ ex s (τ a)).sum).sum := by
  unfold evx sub
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun L hL => ?_)
  rw [Function.comp_apply, ev_ex, List.map_map]
  · rfl
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact H a (hW L hL a ha)

/-- **Two choices of letters in the same order**, at good samples: all words have related values. -/
theorem pair {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') (A : List ℕ)
    (H : ∀ a ∈ A, ∀ b ∈ A, nlt (τ a) (τ b) = true ↔ nlt (τ' a) (τ' b) = true) :
    ∃ (F : Finset I) (s : I → Pt θ) (F' : Finset J) (s' : J → Pt θ') (E : Set P2.{u}), Fine h F s ∧ Fine h' F' s' ∧ Op E ∧
      ∀ W : Wd, (∀ L ∈ W, ∀ a ∈ L, a ∈ A) → supp (sub τ W).flatten ⊆ F ∧ supp (sub τ' W).flatten ⊆ F' ∧
        ((evx s (sub τ W), evx s' (sub τ' W)) : P2.{u}) ∈ Su (Su E) := by
  obtain ⟨s, g⟩ := fine_nonempty r h (supp (A.map τ))
  obtain ⟨s', g'⟩ := fine_nonempty r' h' (supp (A.map τ'))
  have o {a} (ha : a ∈ A) : Over (supp (A.map τ)) (τ a) := over_supp _ (List.mem_map_of_mem ha)
  have o' {a} (ha : a ∈ A) : Over (supp (A.map τ')) (τ' a) := over_supp _ (List.mem_map_of_mem ha)
  refine ⟨_, s, _, s', {q | ∃ a ∈ A, q = (ex s (τ a), ex s' (τ' a))}, g, g', ?_, fun W hW => ⟨?_, ?_, ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← ex_right h g _ _ (o ha) (o hb), ← ex_right h' g' _ _ (o' ha) (o' hb)]
    exact H a ha b hb
  · refine supp_mono fun t ht => ?_
    obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hL
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact List.mem_map_of_mem (hW L0 hL0 a ha)
  · refine supp_mono fun t ht => ?_
    obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hL
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact List.mem_map_of_mem (hW L0 hL0 a ha)
  · rw [evx_sub hW fun a ha i hi => (g.1 i (o ha i hi)).1, evx_sub hW fun a ha i hi => (g'.1 i (o' ha i hi)).1]
    exact Su.of_names fun L hL => Su.of_names fun a ha => ⟨a, hW L hL a ha, rfl⟩

/-- **Facts on words depend on the order of the letters only.** -/
theorem tst_tr {S : ℕ → Prop} (H : ∀ a b, S a → S b → (nlt (τ a) (τ b) = true ↔ nlt (τ' a) (τ' b) = true)) {w : ℕ → Wd}
    {c : Cd} (hw : ∀ a, a = c.2.1 ∨ a = c.2.2.1 ∨ a = c.2.2.2 → ∀ L ∈ w a, ∀ b ∈ L, S b) :
    tst (fun a => sub τ (w a)) c ↔ tst (fun a => sub τ' (w a)) c := by
  have r := isRegular_aleph_one.{0}
  have h := aleph0_lt_aleph_one.{0}
  obtain ⟨k, a, b, d⟩ := c
  obtain ⟨F, s, F', s', E, g, g', o, P⟩ := pair (τ := τ) (τ' := τ') r h r h (w a ++ w b ++ w d).flatten fun x hx y hy => by
    have m {x} (hx : x ∈ (w a ++ w b ++ w d).flatten) : S x := by
      obtain ⟨L, hL, hx⟩ := List.mem_flatten.mp hx
      rcases List.mem_append.mp hL with hL | hL
      · rcases List.mem_append.mp hL with hL | hL
        exacts [hw a (.inl rfl) L hL x hx, hw b (.inr (.inl rfl)) L hL x hx]
      · exact hw d (.inr (.inr rfl)) L hL x hx
    exact H x y (m hx) (m hy)
  have o1 := Su.op o
  have o2 := Su.op o1
  have pa := P (w a) fun L hL x hx => List.mem_flatten.mpr ⟨L, by simp [hL], hx⟩
  have pb := P (w b) fun L hL x hx => List.mem_flatten.mpr ⟨L, by simp [hL], hx⟩
  have pd := P (w d) fun L hL x hx => List.mem_flatten.mpr ⟨L, by simp [hL], hx⟩
  have eq {A B : Tx I} {A' B' : Tx J} (a1 : supp A.flatten ⊆ F) (a2 : supp A'.flatten ⊆ F') (a3 : ((evx s A, evx s' A') : P2.{0}) ∈ Su (Su E))
      (b1 : supp B.flatten ⊆ F) (b2 : supp B'.flatten ⊆ F') (b3 : ((evx s B, evx s' B') : P2.{0}) ∈ Su (Su E)) : eqx A B = true ↔ eqx A' B' = true := by
    rw [eqx_iff r h, eqx_iff r h, eq_fine r h g a1 b1, eq_fine r h g' a2 b2]
    exact o2.eq a3 b3
  unfold tst
  simp only
  split_ifs with k0 k1 k2 k3
  · rw [cmpx_iff r h, cmpx_iff r h, lt_fine r h g pa.1 pb.1, lt_fine r h g' pa.2.1 pb.2.1]
    exact o2 _ pa.2.2 _ pb.2.2
  · refine eq ?_ ?_ ?_ pd.1 pd.2.1 pd.2.2
    · rw [addx, List.flatten_append]; exact supp_app pa.1 pb.1
    · rw [addx, List.flatten_append]; exact supp_app pa.2.1 pb.2.1
    · rw [addx, addx, evx_append, evx_append]; exact Su.add pa.2.2 pb.2.2
  · refine eq ?_ ?_ ?_ pd.1 pd.2.1 pd.2.2
    · exact (supp_mono (mulx_sub _ _)).trans (supp_app pa.1 pb.1)
    · exact (supp_mono (mulx_sub _ _)).trans (supp_app pa.2.1 pb.2.1)
    · rw [mul_sub h _ _ g pa.1 pb.1, mul_sub h _ _ g' pa.2.1 pb.2.1]
      exact Su.mul o1 Su.zero (fun p hp q hq => Su.add hp hq) pa.2.2 pb.2.2
  · have key {L} (hL : L ∈ w a) := P [L] fun K hK x hx => List.mem_flatten.mpr ⟨L, by simp [hL], List.mem_singleton.mp hK ▸ hx⟩
    constructor
    · rintro ⟨L, hL, e⟩
      obtain ⟨L0, h0, rfl⟩ := List.mem_map.mp hL
      have k := key h0
      exact ⟨_, List.mem_map_of_mem h0, (eq pa.1 pa.2.1 pa.2.2 k.1 k.2.1 k.2.2).mp e⟩
    · rintro ⟨L, hL, e⟩
      obtain ⟨L0, h0, rfl⟩ := List.mem_map.mp hL
      have k := key h0
      exact ⟨_, List.mem_map_of_mem h0, (eq pa.1 pa.2.1 pa.2.2 k.1 k.2.1 k.2.2).mpr e⟩
  · have two := P [[], []] fun L hL x hx => by
      have : L = [] := by simpa using hL
      rw [this] at hx; exact absurd hx List.not_mem_nil
    have key {L x} (hL : L ∈ w a) (hx : x ∈ L) := P [[x]] fun K hK y hy => by
      rw [List.mem_singleton.mp hK] at hy
      rw [List.mem_singleton.mp hy]
      exact List.mem_flatten.mpr ⟨L, by simp [hL], hx⟩
    refine or_congr (eq pa.1 pa.2.1 pa.2.2 two.1 two.2.1 two.2.2) ?_
    constructor
    · rintro ⟨L, hL, t, ht, e⟩
      obtain ⟨L0, h0, rfl⟩ := List.mem_map.mp hL
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      have k := key h0 hx
      exact ⟨_, List.mem_map_of_mem h0, _, List.mem_map_of_mem hx, (eq pa.1 pa.2.1 pa.2.2 k.1 k.2.1 k.2.2).mp e⟩
    · rintro ⟨L, hL, t, ht, e⟩
      obtain ⟨L0, h0, rfl⟩ := List.mem_map.mp hL
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      have k := key h0 hx
      exact ⟨_, List.mem_map_of_mem h0, _, List.mem_map_of_mem hx, (eq pa.1 pa.2.1 pa.2.2 k.1 k.2.1 k.2.2).mpr e⟩

end Transfer

/-! ### Copies -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- **The fact of a code.** -/
def yt (x : Fin n → (times r h).Iter I) (c : Cd) (hc : In n c) : Prop :=
  if c.1 = 0 then x ⟨_, hc.1⟩ < x ⟨_, hc.2.1⟩ else if c.1 = 1 then Add r h (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩)
    else if c.1 = 2 then Mul r h (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) else if c.1 = 3 then IndA r h (x ⟨_, hc.1⟩)
    else if c.1 = 4 then IndM r h (x ⟨_, hc.1⟩) else if c.1 = 5 then ClT r h (x ⟨_, hc.1⟩) else PwT r h (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩)

/-- **A copy of the pattern**: the signed facts are right. -/
def CopT (D : Dat) (x : Fin D.1 → (times r h).Iter I) : Prop := ∀ f ∈ D.2, ∀ hc : In D.1 f.1, yt r h x f.1 hc ↔ f.2 = true

theorem yt_tst {N : ℕ → Tx I} {x : Fin n → (times r h).Iter I} (hx : ∀ a : Fin n, x a = ptx r h (N a)) {c : Cd} (hc : In n c) (l : c.1 < 5) :
    yt r h x c hc ↔ tst N c := by
  unfold yt tst
  simp only [hx]
  split_ifs with k0 k1 k2 k3 k4 k5
  · exact (cmpx_iff r h _ _).symm
  · exact (addx_iff r h _ _ _).trans (eqx_iff r h _ _).symm
  · exact (mulx_iff r h _ _ _).trans (eqx_iff r h _ _).symm
  · exact indA_iff r h _
  · exact indM_iff r h _
  · omega
  · omega

theorem yt_cl (x : Fin n → (times r h).Iter I) {c : Cd} (hc : In n c) (l : c.1 = 5) : yt r h x c hc ↔ ClT r h (x ⟨_, hc.1⟩) := by
  unfold yt; simp [l]

theorem yt_pw (x : Fin n → (times r h).Iter I) {c : Cd} (hc : In n c) (l : c.1 = 6) :
    yt r h x c hc ↔ PwT r h (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) := by
  unfold yt; simp [l]

variable {D : Dat}

/-- **In a copy every point is the value of its word.** -/
theorem wrd_val {x : Fin D.1 → (times r h).Iter I} (H : CopT r h D x) {t : ℕ → Nm I} (ht : ∀ a (ha : a < D.1), Lr D a → x ⟨a, ha⟩ = ptx r h [[t a]]) :
    ∀ s a (ha : a < D.1) W, W ∈ (wrd D s).getD a [] → x ⟨a, ha⟩ = ptx r h (sub t W)
  | 0, _, _, _, hW => absurd hW (by simp [wrd])
  | s+1, a, ha, W, hW => by
    have ih := wrd_val H ht s
    have use {k b c d : ℕ} (hf : ((k, b, c, d), true) ∈ D.2) (hb : b < D.1) (hc : c < D.1) (hd : d < D.1) : yt r h x (k, b, c, d) ⟨hb, hc, hd⟩ :=
      (H _ hf ⟨hb, hc, hd⟩).mpr rfl
    rcases wrd_cases hW with ⟨c, rfl⟩ | ⟨m, rfl⟩ | ⟨m, m', rfl⟩ | ⟨b, c, A, B, m, hA, hB, rfl⟩ | ⟨b, c, A, B, m, hA, hB, rfl⟩
    · exact ht a ha c
    · have q : Add r h (x ⟨a, ha⟩) (x ⟨a, ha⟩) (x ⟨a, ha⟩) := use m ha ha ha
      obtain ⟨N, hN⟩ := ptx_onto r h (x ⟨a, ha⟩)
      rw [← hN] at q ⊢
      rw [addx_iff] at q
      obtain ⟨F, s, g, a1, a2, a3⟩ := three r h (addx N N) N (sub t [])
      rw [eq_fine r h g a1 a2, addx, evx_append] at q
      rw [eq_fine r h g a2 a3]
      exact add_left_cancel (q.trans (add_zero _).symm)
    · have q : Mul r h (x ⟨a, ha⟩) (x ⟨a, ha⟩) (x ⟨a, ha⟩) := use m ha ha ha
      have q' : IndA r h (x ⟨a, ha⟩) := use m' ha ha ha
      obtain ⟨N, hN⟩ := ptx_onto r h (x ⟨a, ha⟩)
      rw [← hN] at q q' ⊢
      obtain ⟨L, -, e⟩ := (isA_iff r h N).mp ((indA_iff r h N).mp q')
      rw [e] at q ⊢
      rw [mulx_iff, mul_one_word] at q
      obtain ⟨F, s, g, a1, a2, a3⟩ := three r h [L ++ L] [L] (sub t [[]])
      rw [eq_fine r h g a1 a2, evx_one, evx_one, opow_right_inj one_lt_omega0, MainMeasSum.ev_append] at q
      rw [eq_fine r h g a2 a3]
      change _ = evx s [[]]
      rw [evx_one, evx_one, add_left_cancel (q.trans (add_zero _).symm)]; rfl
    · have hb := wrd_lt s hA
      have hc := wrd_lt s hB
      have q : Add r h (x ⟨b, hb⟩) (x ⟨c, hc⟩) (x ⟨a, ha⟩) := use m hb hc ha
      obtain ⟨N, hN⟩ := ptx_onto r h (x ⟨a, ha⟩)
      rw [ih b hb A hA, ih c hc B hB, ← hN, addx_iff] at q
      rw [← hN, ← q, addx, sub, sub, sub, List.map_append]
    · have hb := wrd_lt s hA
      have hc := wrd_lt s hB
      have q : Mul r h (x ⟨b, hb⟩) (x ⟨c, hc⟩) (x ⟨a, ha⟩) := use m hb hc ha
      obtain ⟨N, hN⟩ := ptx_onto r h (x ⟨a, ha⟩)
      rw [ih b hb _ hA, ih c hc _ hB, ← hN, mulx_iff] at q
      rw [← hN, ← q]
      refine (mul_one_word r h (A.map t) (B.map t)).trans ?_
      rw [← List.map_append]; rfl

/-- More members, larger count. -/
theorem cnt_lt {l : List ℕ} {p q : ℕ → Bool} (H : ∀ c, p c = true → q c = true) {a : ℕ} (ha : a ∈ l) (qa : q a = true) (pa : p a = false) :
    (l.filter p).length < (l.filter q).length := by
  have le (l : List ℕ) : (l.filter p).length ≤ (l.filter q).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]; exact List.countP_mono_left fun c _ => H c
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [List.filter_cons_of_pos qa, List.filter_cons_of_neg (by simp [pa]), List.length_cons]
      exact Nat.lt_succ_of_le (le l)
    · have := ih ha
      by_cases pb : p b = true
      · rw [List.filter_cons_of_pos pb, List.filter_cons_of_pos (H b pb)]; simpa using this
      · rw [List.filter_cons_of_neg pb]
        refine this.trans_le ?_
        rw [List.filter_cons]; split
        · exact Nat.le_succ _
        · exact le_rfl

/-- **The ranks have the order of the letters.** -/
theorem rl_lt (G : Good D) {t : ℕ → Nm I} (H : LT D t) {a b : ℕ} (ha : Lr D a) (hb : Lr D b) :
    nlt (fn (I := ℕ) (rl D a)) (fn (rl D b)) = true ↔ nlt (t a) (t b) = true := by
  rw [fn_nlt]
  have up {a b : ℕ} (ha : Lr D a) (hb : Lr D b) (l : nlt (t a) (t b) = true) : rl D a < rl D b := by
    refine cnt_lt (fun c hc => ?_) (List.mem_range.mpr (G.lr_lt ha)) (decide_eq_true ⟨ha, (H.lt_iff G ha hb).mpr l⟩) (decide_eq_false fun c => ?_)
    · have hc := of_decide_eq_true hc
      exact decide_eq_true ⟨hc.1, (H.lt_iff G hc.1 hb).mpr (nlt_trans ((H.lt_iff G hc.1 ha).mp hc.2) l)⟩
    · have := (H.lt_iff G ha ha).mp c.2
      rw [nlt_irrefl] at this; exact Bool.false_ne_true this
  refine ⟨fun l => ?_, up ha hb⟩
  rcases nlt_tri (H.1 a) (H.1 b) with c | c | c
  · exact c
  · have e1 := (H.eq_iff G ha hb).mpr c
    have : rl D a = rl D b := by
      unfold rl
      congr 1
      refine List.filter_congr fun c _ => decide_eq_decide.mpr (and_congr_right fun hc => ?_)
      rw [H.lt_iff G hc ha, H.lt_iff G hc hb]
      rw [‹t a = t b›]
    omega
  · have := up hb ha c; omega

/-- The points with the words of D at the letters t. -/
noncomputable def vx (D : Dat) (t : ℕ → Nm I) (a : Fin D.1) : (times r h).Iter I := ptx r h (sub t (wo D a))

theorem vx_lr (t : ℕ → Nm I) {a : ℕ} (ha : a < D.1) (l : Lr D a) : vx r h D t ⟨a, ha⟩ = ptx r h [[t a]] := by
  rw [vx, wo_letter ha l]; rfl

/-- The facts on order, sums, products and indecomposability at letters t with the facts of D. -/
theorem stat_t (G : Good D) {t : ℕ → Nm I} (H : LT D t) {f : Cd × Bool} (l : f.1.1 < 5) (hc : In D.1 f.1) :
    yt r h (vx r h D t) f.1 hc ↔ tst (nw D) f.1 := by
  refine (yt_tst r h (N := fun a => sub t (wo D a)) (fun a => rfl) hc l).trans ?_
  refine tst_tr (S := Lr D) (fun a b ha hb => (rl_lt G H ha hb).symm) (w := wo D) fun a ha => ?_
  refine wo_lr G ?_
  rcases ha with rfl | rfl | rfl
  exacts [hc.1, hc.2.1, hc.2.2]

/-- **The copies of a pattern**: the values of the words at letters with the facts of the pattern on letters, if the other facts agree with the words. -/
theorem cop_iff (G : Good D) (x : Fin D.1 → (times r h).Iter I) : CopT r h D x ↔ Stat D ∧ ∃ t : ℕ → Nm I, LT D t ∧ x = vx r h D t := by
  classical
  constructor
  · intro H
    have ex (a : ℕ) : ∃ t : Nm I, nf t = t ∧ ∀ ha : a < D.1, Lr D a → x ⟨a, ha⟩ = ptx r h [[t]] := by
      by_cases c : a < D.1 ∧ Lr D a
      · obtain ⟨ha, l⟩ := c
        have h1 : IndA r h (x ⟨a, ha⟩) := (H _ l.1 ⟨ha, ha, ha⟩).mpr rfl
        have h2 : IndM r h (x ⟨a, ha⟩) := (H _ l.2 ⟨ha, ha, ha⟩).mpr rfl
        obtain ⟨t, n, e⟩ := (letter_iff r h _).mp ⟨h1, h2⟩
        exact ⟨t, n, fun _ _ => e⟩
      · exact ⟨fn 0, fn_nf 0, fun ha l => absurd ⟨ha, l⟩ c⟩
    choose t n e using ex
    have L : LT D t := by
      refine ⟨n, fun f hf => ?_⟩
      obtain ⟨-, hc, o5, o6⟩ := G.2.2 f hf
      have F := H f hf hc
      refine ⟨fun k ha hb => ?_, fun k => ?_, fun k => ?_⟩
      · rw [← F, yt, if_pos k, e _ hc.1 ha, e _ hc.2.1 hb, let_lt]
      · rw [← F, yt_cl r h x hc k, e _ hc.1 (o5 k), let_cl r h (n _)]
      · obtain ⟨⟨a1, a2, a3⟩, -⟩ := o6 k
        rw [← F, yt_pw r h x hc k, e _ hc.1 a1, e _ hc.2.1 a2, e _ hc.2.2 a3, let_pw r h (n _) (n _) (n _)]
    have hx : x = vx r h D t := funext fun a => wrd_val r h H e _ a.1 a.2 _ (wo_mem G a.2)
    refine ⟨fun f hf l => ?_, t, L, hx⟩
    rw [← stat_t r h G L l (G.2.2 f hf).2.1, ← hx]
    exact H f hf _
  · rintro ⟨S, t, L, rfl⟩ f hf hc
    obtain ⟨k7, -, o5, o6⟩ := G.2.2 f hf
    by_cases l : f.1.1 < 5
    · exact (stat_t r h G L l hc).trans (S f hf l)
    by_cases k : f.1.1 = 5
    · rw [yt_cl r h _ hc k, vx_lr r h t hc.1 (o5 k), let_cl r h (L.1 _)]
      exact (L.2 f hf).2.1 k
    · have k : f.1.1 = 6 := by omega
      obtain ⟨⟨a1, a2, a3⟩, -⟩ := o6 k
      rw [yt_pw r h _ hc k, vx_lr r h t hc.1 a1, vx_lr r h t hc.2.1 a2, vx_lr r h t hc.2.2 a3, let_pw r h (L.1 _) (L.1 _) (L.1 _)]
      exact (L.2 f hf).2.2 k

/-- **Words are monotone in the letters.** -/
theorem sub_le {t t' : ℕ → Nm I} : ∀ {W : Wd}, (∀ L ∈ W, ∀ a ∈ L, nlt (t' a) (t a) = false) → ptx r h (sub t W) ≤ ptx r h (sub t' W) := by
  intro W H
  obtain ⟨F, s, g, a1, a2, -⟩ := three r h (sub t W) (sub t' W) []
  rw [le_fine r h g a1 a2]
  have o {t : ℕ → Nm I} (a : supp (sub t W).flatten ⊆ F) {L} (hL : L ∈ W) {b} (hb : b ∈ L) : Over F (t b) :=
    over_fl a _ (List.mem_map_of_mem hL) _ (List.mem_map_of_mem hb)
  have one : ∀ L ∈ W, ev s (L.map t) ≤ ev s (L.map t') := by
    intro L hL
    have : ∀ K : List ℕ, (∀ b ∈ K, b ∈ L) → ev s (K.map t) ≤ ev s (K.map t') := by
      intro K
      induction K with
      | nil => intro _; exact le_rfl
      | cons b K ih =>
        intro hK
        have hb := hK b List.mem_cons_self
        rw [List.map_cons, List.map_cons, ev, ev]
        refine add_le_add ?_ (ih fun c hc => hK c (List.mem_cons_of_mem _ hc))
        rw [term_ex fun i hi => (g.1 i (o a1 hL hb i hi)).1, term_ex fun i hi => (g.1 i (o a2 hL hb i hi)).1]
        refine opow_le_opow_right omega0_pos (not_lt.mp fun c => ?_)
        have := (ex_right h g _ _ (o a2 hL hb) (o a1 hL hb)).mpr c
        rw [H L hL b hb] at this; exact Bool.false_ne_true this
    exact this L fun b hb => hb
  have : ∀ V : Wd, (∀ L ∈ V, L ∈ W) → evx s (sub t V) ≤ evx s (sub t' V) := by
    intro V
    induction V with
    | nil => intro _; exact le_rfl
    | cons L V ih =>
      intro hV
      change evx s (L.map t :: sub t V) ≤ evx s (L.map t' :: sub t' V)
      rw [evx_cons, evx_cons]
      exact add_le_add (opow_le_opow_right omega0_pos (one L (hV L List.mem_cons_self))) (ih fun K hK => hV K (List.mem_cons_of_mem _ hK))
  exact this W fun _ hL => hL

/-- The word sees the letters of the pattern only. -/
theorem vx_congr (G : Good D) {t t' : ℕ → Nm I} (e : ∀ a, Lr D a → t a = t' a) : vx r h D t = vx r h D t' := by
  funext a
  unfold vx sub
  congr 1
  exact List.map_congr_left fun L hL => List.map_congr_left fun b hb => e b (wo_lr G a.2 L hL b hb)

variable [WellFoundedLT I]

/-- **A pattern has a copy iff its translation has one.** -/
theorem occ_tr (G : Good D) : (∃ x : Fin D.1 → (times r h).Iter I, CopT r h D x) ↔ ∃ z : Fin (tr D).1 → (plus r h).Iter I, Cop r h (patx (tr D)) z := by
  constructor
  · rintro ⟨x, H⟩
    obtain ⟨S, t, L, -⟩ := (cop_iff r h G x).mp H
    obtain ⟨t0, M, -⟩ := exists_min G L
    exact ⟨_, to_tr r h G S M⟩
  · rintro ⟨z, H⟩
    obtain ⟨S, t, L, -⟩ := of_tr r h G H
    exact ⟨_, (cop_iff r h G _).mpr ⟨S, t, L, rfl⟩⟩

/-- **The least copy**: the words of the pattern at the letters that are given by the least copy of the translation. -/
theorem least_tr (G : Good D) {z : Fin (tr D).1 → (plus r h).Iter I} (Z : IsLeast' r h (patx (tr D)) z) {t : ℕ → Nm I}
    (ht : ∀ a (l : a < (tr D).1), Lr D a → nf (t a) = t a ∧ z ⟨a, l⟩ = pt r h [t a]) :
    CopT r h D (vx r h D t) ∧ ∀ y, CopT r h D y → vx r h D t ≤ y := by
  obtain ⟨S, t1, L1, rfl⟩ := of_tr r h G Z.1
  have lt {a} (l : Lr D a) : a < (tr D).1 := by
    have := G.lr_lt l; change a < D.1 + kp D; omega
  have e (a) (l : Lr D a) : t a = t1 a := by
    obtain ⟨n, e⟩ := ht a (lt l) l
    have e : yv r h D t1 a = pt r h [t a] := e
    rw [yv_lr r h G l, pt_inj r h (L1.1 _) n] at e
    exact e.symm
  rw [vx_congr r h G e]
  refine ⟨(cop_iff r h G _).mpr ⟨S, t1, L1, rfl⟩, fun y hy a => ?_⟩
  obtain ⟨-, t2, L2, rfl⟩ := (cop_iff r h G y).mp hy
  obtain ⟨t0, M, le⟩ := exists_min G L2
  refine sub_le r h fun K hK b hb => ?_
  have lb := wo_lr G a.2 K hK b hb
  have := Z.2 _ (to_tr r h G S M) ⟨b, lt lb⟩
  change yv r h D t1 b ≤ yv r h D t0 b at this
  rw [yv_lr r h G lb, yv_lr r h G lb, ← not_lt, pt_nlt r h (M.1.1 _) (L1.1 _)] at this
  rw [← Bool.not_eq_true]
  intro c
  have l0 := le b lb
  rcases nlt_tri (L2.1 b) (M.1.1 b) with k | k | k
  · rw [k] at l0; exact Bool.noConfusion l0
  · rw [k] at c; exact this c
  · exact this (nlt_trans k c)

end

end LogicUnity.CrossRepo.MainMeasPrd

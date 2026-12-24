import LogicUnity.CrossRepo.RoadWeakBaseLsnLie
import LogicUnity.CrossRepo.RoadWeakBaseRefDep

/-!
# WEAK BASE: ξ ↦ β + ξ: least tuples that contain β, in two worlds

First part of the proof that the finite list of the restriction theorem depends only on the patterns that have a copy (`RoadWeakBaseOnlSrv`). A world is a linear order (D, L) with a name B over it, for β.

* **`typB_two`**: `Reb.typB_inv` for two worlds: tuples at the same places of closed tuples with one datum have the same type. `typ_cut`: if (s, β) and r have the same type, then the last point of r is β′, and the points before it have the type of s.
* `Ex n r r'`: the exponents of r and those of r′ at the same places. **`ex_PI`**: if r and r′ have the same type, this respects the orders.
* **`low_of`**: if r is the least tuple of its type and contains β, the set of its exponents is *low*: if f < e, e occurs in r and f does not, then there is a term b of β with f < b ≤ e.
* `Bij`: r and r′ correspond, both are low, and the terms of β go to those of β′. **`Bij.lex`**: for two such correspondences between the same worlds, the order of the names in one tuple against the names in the other is the same in both worlds.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Onl
open LogicUnity.CrossRepo.WeakBase Res Reb Omc Omr Lsn
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Types in two worlds -/

section
variable {D L D' L' : Set 𝔐.N} {B B' : 𝔐.N}

/-- Closed tuples with one datum: a relation between the exponents that respects the orders. -/
theorem dat_rel (l : Lin D L) (l' : Lin D' L') {y y' P : 𝔐.N} (hy : ClosedB D L B y) (d : DatB D L B P y) (hy' : Tup (Pw D' L') (LexL L') (len y') y') (d' : DatB D' L' B' P y') :
    ∃ R : 𝔐.N → 𝔐.N → Prop, PI L L' R ∧ ∀ p, p < len y → SeqR R (ent y p) (ent y' p) := by
  have e := ((dat_sam d).mp d').len
  have F (f : 𝔐.N) : FctB D L B y f ↔ FctB D' L' B' y' f := (d.2.2 f).symm.trans (d'.2.2 f)
  obtain ⟨Q, k⟩ := datB_ex l pw_nil hy.tup.dom
  obtain ⟨R, r1, -, r3⟩ := two_zero l l' (cl_zero l hy) k hy' (dat_zero l l' hy.tup hy' e F k)
  exact ⟨R, r1, r3⟩

/-- The members of y at the places u. -/
theorem sub_mk {y u : 𝔐.N} (h : ∀ i, i < len u → ent u i < len y) : ∃ c, Sub y u c := by
  obtain ⟨c, c1, c2, c3⟩ := seq_fn (g := fun i => ent y (ent u i)) (by bdd [Fn0.ent]) (len u)
  exact ⟨c, c1, c2, fun i hi => ⟨h i hi, c3 i hi⟩⟩

/-- **A closed tuple around the points decides their type**, for two worlds. -/
theorem typB_two (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') {P y y' s s' σ t : 𝔐.N} (hy : ClosedB D L B y) (hy' : ClosedB D' L' B' y') (d : DatB D L B P y) (d' : DatB D' L' B' P y')
    (p : Plc y s σ) (p' : Plc y' s' σ) (h : TypB D L B s t) : TypB D' L' B' s' t := by
  have K := lookB l l' hB hB' hy d hy' d'
  have ey := K.1
  have o := pw_lin l
  have es : len s' = len s := p'.2.1.symm.trans p.2.1
  obtain ⟨x, ⟨⟨x1, x2⟩, x3⟩, t1, t2, t3, t4, t5⟩ := h
  -- the hull x of s in y, and the members of y′ at the same places
  obtain ⟨u, u1, u2, u3⟩ := plc_ex l (show Has y x from x3 y hy fun i hi => ⟨_, p.2.2 i hi⟩)
  have sx : Sub y u x := ⟨x1.tup.seq, u2.symm, fun i hi => ⟨(u3 i (u2 ▸ hi)).1, (u3 i (u2 ▸ hi)).2.symm⟩⟩
  obtain ⟨x', sx'⟩ := sub_mk (y := y') (u := u) fun i hi => ey.symm ▸ (sx.2.2 i hi).1
  obtain ⟨c1, c2⟩ := (K.2 u x x' _ sx sx').mp ⟨x1, t2⟩
  have el : len x' = len x := sx'.2.1.trans u2
  have pl (i : 𝔐.N) (hi : i < len s) : ent x' (ent (snd t) i) = ent s' i := by
    obtain ⟨a1, a2⟩ := t5 i hi
    obtain ⟨b1, b2⟩ := p.2.2 i hi
    rw [(sx'.2.2 _ (u2.symm ▸ a1)).2, (hy.tup.eq_iff o (u3 _ a1).1 b1).mp ((u3 _ a1).2.trans (a2.trans b2.symm))]
    exact (p'.2.2 i (es.symm ▸ hi)).2
  refine ⟨x', ⟨⟨c1, fun i hi => ⟨_, el.symm ▸ (t5 i (es ▸ hi)).1, pl i (es ▸ hi)⟩⟩, fun z hz1 hz2 r hr => ?_⟩, t1, c2, t3, t4.trans es.symm, fun i hi => ⟨el.symm ▸ (t5 i (es ▸ hi)).1, pl i (es ▸ hi)⟩⟩
  -- the least closed superset of s′, and the members of y at its places
  have hr := el ▸ hr
  obtain ⟨k', ⟨k1, k2⟩, k3⟩ := least_sup l' hB' (s := s') fun i hi => by rw [← (p'.2.2 i hi).2]; exact hy'.tup.dom _ (p'.2.2 i hi).1
  obtain ⟨w, w1, w2, w3⟩ := plc_ex l' (show Has y' k' from k3 y' hy' fun i hi => ⟨_, p'.2.2 i hi⟩)
  have sk' : Sub y' w k' := ⟨k1.tup.seq, w2.symm, fun i hi => ⟨(w3 i (w2 ▸ hi)).1, (w3 i (w2 ▸ hi)).2.symm⟩⟩
  obtain ⟨k, sk⟩ := sub_mk (y := y) (u := w) fun i hi => ey ▸ (sk'.2.2 i hi).1
  obtain ⟨Q, hQ⟩ := datB_ex l' hB' k1.tup.dom
  have kc := ((K.2 w k k' Q sk sk').mpr ⟨k1, hQ⟩).1
  have ks : Has k s := fun i hi => by
    obtain ⟨q, hq, e⟩ := k2 i (es.symm ▸ hi)
    obtain ⟨b1, b2⟩ := p'.2.2 i (es.symm ▸ hi)
    refine ⟨q, by rw [sk.2.1, w2]; exact hq, ?_⟩
    rw [(sk.2.2 q (w2.symm ▸ hq)).2, (hy'.tup.eq_iff (pw_lin l') (w3 q hq).1 b1).mp ((w3 q hq).2.trans (e.trans b2.symm))]
    exact (p.2.2 i hi).2
  obtain ⟨q, hq, e⟩ := x3 k kc ks r hr
  have hq' : q < len k' := by rw [← w2, ← sk.2.1]; exact hq
  have : ent w q = ent u r := (hy.tup.eq_iff o (ey ▸ (w3 q hq').1) (u3 r hr).1).mp (by rw [← (sk.2.2 q (w2.symm ▸ hq')).2, e]; exact (u3 r hr).2.symm)
  obtain ⟨v, hv, ev⟩ := k3 z hz1 hz2 q hq'
  exact ⟨v, hv, by rw [ev, (sx'.2.2 r (u2.symm ▸ hr)).2, ← this]; exact (w3 q hq').2.symm⟩

/-! ### Tuples with β at the end -/

/-- r is the tuple s of m points, and then b. -/
def Snc (m s b r : 𝔐.N) : Prop := (∀ i, i < m → ent r i = ent s i) ∧ ent r m = b

theorem snc_ex (hB : B ∈ Pw D L) {m s : 𝔐.N} (hs : Pts D L m s) : ∃ r, Pts D L (m + 1) r ∧ Snc m s B r := by
  obtain ⟨r, r1, r2, r3⟩ := seq_fn (g := fun i => if i < m then ent s i else B) (.ite (by bdd) (.ent (.const _) (.var _)) (.const _)) (m + 1)
  have a (i) (hi : i < m) : ent r i = ent s i := by rw [r3 i (hi.trans (lt_succ_self m)), if_pos hi]
  have b : ent r m = B := by rw [r3 m (lt_succ_self m), if_neg (RCA0.irrefl m)]
  refine ⟨r, ⟨r1, r2, fun i hi => ?_⟩, a, b⟩
  rcases ((lt_succ_le _ _).mp hi).eq_or_lt with rfl | hi
  exacts [b.symm ▸ hB, (a i hi).symm ▸ hs.2.2 i hi]

/-- The first m points. -/
theorem snc_back {m r : 𝔐.N} (hr : Pts D L (m + 1) r) : ∃ s, Pts D L m s ∧ Snc m s (ent r m) r := by
  obtain ⟨s, s1, s2, s3⟩ := seq_fn (g := fun i => ent r i) (by bdd [Fn0.ent]) m
  exact ⟨s, ⟨s1, s2, fun i hi => by rw [s3 i hi]; exact hr.2.2 i (hi.trans (lt_succ_self m))⟩, fun i hi => (s3 i hi).symm, rfl⟩

/-- **If (s, β) and r have one type, then r = (s₁, β′), where s₁ has the type of s.** -/
theorem typ_cut (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') {m s r r₁ s₁ b₁ τ t : 𝔐.N} (hs : Pts D L m s) (hr : Pts D L (m + 1) r) (c : Snc m s B r) (hr₁ : Pts D' L' (m + 1) r₁) (hs₁ : Pts D' L' m s₁)
    (c₁ : Snc m s₁ b₁ r₁) (h : TypB D L B r τ) (h₁ : TypB D' L' B' r₁ τ) (ht : TypB D L B s t) : b₁ = B' ∧ TypB D' L' B' s₁ t := by
  obtain ⟨y, y1, -, y2, y3, y4, y5⟩ := h
  obtain ⟨y', z1, -, z2, z3, z4, z5⟩ := h₁
  have S := (dat_sam y2).mp z2
  have lm : m < len r := hr.2.1.symm ▸ lt_succ_self m
  have lm₁ : m < len r₁ := hr₁.2.1.symm ▸ lt_succ_self m
  constructor
  · obtain ⟨q, hq, e⟩ := y1.1.1.zero
    obtain ⟨a1, a2⟩ := y5 m lm
    have := (S.map q hq _ a1).mp ((add_nil e).mpr (a2.trans c.2))
    rw [← c₁.2, ← (z5 m lm₁).2]; exact (add_nil ((S.zero q hq).mp e)).mp this
  · obtain ⟨σ, s1, s2, s3⟩ := seq_fn (g := fun i => ent (snd τ) i) (by bdd [Fn0.ent]) m
    refine typB_two l l' hB hB' y1.1.1 z1.1.1 y2 z2 (σ := σ) ⟨s1, s2.trans hs.2.1.symm, fun i hi => ?_⟩ ⟨s1, s2.trans hs₁.2.1.symm, fun i hi => ?_⟩ ht
    · have hi := hs.2.1 ▸ hi
      rw [s3 i hi, ← c.1 i hi]; exact y5 i (hr.2.1.symm ▸ hi.trans (lt_succ_self m))
    · have hi := hs₁.2.1 ▸ hi
      rw [s3 i hi, ← c₁.1 i hi]; exact z5 i (hr₁.2.1.symm ▸ hi.trans (lt_succ_self m))

/-! ### Exponents at the same places -/

/-- x is an exponent of a point of r (n points). -/
def Oc (n r x : 𝔐.N) : Prop := ∃ i, i < n ∧ ∃ k, k < len (ent r i) ∧ x = ent (ent r i) k
/-- x and x′ are the exponents of r and r′ at one place. -/
def Ex (n r r' x x' : 𝔐.N) : Prop := ∃ i, i < n ∧ ∃ k, k < len (ent r i) ∧ (x = ent (ent r i) k ∧ x' = ent (ent r' i) k)

theorem Ex.left {n r r' x x' : 𝔐.N} (h : Ex n r r' x x') : Oc n r x := by obtain ⟨i, hi, k, hk, a, -⟩ := h; exact ⟨i, hi, k, hk, a⟩
theorem Oc.dom {n r x : 𝔐.N} (hr : Pts D L n r) (h : Oc n r x) : x ∈ D := by obtain ⟨i, hi, k, hk, rfl⟩ := h; exact (hr.2.2 i hi).2.1 k hk
theorem Oc.mate {n r r' x : 𝔐.N} (h : Oc n r x) : ∃ x', Ex n r r' x x' := by obtain ⟨i, hi, k, hk, a⟩ := h; exact ⟨_, i, hi, k, hk, a, rfl⟩
theorem Ex.swap {n r r' x x' : 𝔐.N} (e : ∀ i, i < n → len (ent r i) = len (ent r' i)) (h : Ex n r r' x x') : Ex n r' r x' x := by
  obtain ⟨i, hi, k, hk, a, b⟩ := h; exact ⟨i, hi, k, e i hi ▸ hk, b, a⟩

/-- **Tuples of one type have exponents in the same order.** -/
theorem ex_PI (l : Lin D L) (l' : Lin D' L') {n r r' τ : 𝔐.N} (hr : Pts D L n r) (hr' : Pts D' L' n r') (h : TypB D L B r τ) (h' : TypB D' L' B' r' τ) :
    PI L L' (Ex n r r') ∧ ∀ i, i < n → len (ent r i) = len (ent r' i) := by
  obtain ⟨y, y1, -, y2, y3, y4, y5⟩ := h
  obtain ⟨y', z1, -, z2, z3, z4, z5⟩ := h'
  obtain ⟨R, P, hR⟩ := dat_rel l l' y1.1.1 y2 z1.1.1.tup z2
  have a (i) (hi : i < n) : SeqR R (ent r i) (ent r' i) := by
    obtain ⟨a1, a2⟩ := y5 i (hr.2.1.symm ▸ hi)
    have := hR _ a1
    rwa [a2, (z5 i (hr'.2.1.symm ▸ hi)).2] at this
  have b {x x'} (h : Ex n r r' x x') : R x x' := by obtain ⟨i, hi, k, hk, rfl, rfl⟩ := h; exact (a i hi).2.2.2 k hk
  exact ⟨fun x x' z z' h k => P x x' z z' (b h) (b k), fun i hi => (a i hi).2.2.1⟩

/-! ### Low sets of exponents -/

/-- **The exponents of r are low**: below an exponent e of r, all f that do not occur in r are separated from e by a term b of β, f < b ≤ e. -/
def Low (D L : Set 𝔐.N) (B n r : 𝔐.N) : Prop := ∀ e f, Oc n r e → f ∈ D → ¬ Oc n r f → Less L f e → ∃ k, k < len B ∧ (Less L f (ent B k) ∧ ¬ Less L e (ent B k))

/-- **A tuple that contains β and is the least one of its type is low.** -/
theorem low_of (w : WO D L) (hB : B ∈ Pw D L) {n τ r j : 𝔐.N} (h : LeaT D L B n τ r) (hj : j < n) (e : ent r j = B) : Low D L B n r := by
  have l := w.toLin
  obtain ⟨⟨hr, ty⟩, min⟩ := h
  intro e₁ f he hf nf q
  by_contra no
  push Not at no
  have hL := l.graph
  -- e₀ is the least exponent of r above f
  obtain ⟨e₀, ⟨a1, a2⟩, a3⟩ := w.min (S := fun x => Oc n r x ∧ Less L f x) (by unfold Oc; bdd [Fn0.less, Fn0.ent, Fn0.len]) (fun x h => h.1.dom hr) (a := e₁) ⟨he, q⟩
  have d0 := a1.dom hr
  have ne {x : 𝔐.N} (h : Oc n r x) : f ≠ x := fun z => nf (z ▸ h)
  -- e₀ becomes f
  let R (x x' : 𝔐.N) : Prop := Oc n r x ∧ ((x = e₀ ∧ x' = f) ∨ (x ≠ e₀ ∧ x' = x))
  have hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1) := by simp only [R]; unfold Oc; bdd [Fn0.ent, Fn0.len]
  have P : PI L L R := by
    rintro x x' z z' ⟨hx, ⟨rfl, rfl⟩ | ⟨x1, rfl⟩⟩ ⟨hz, ⟨z0, rfl⟩ | ⟨z1, rfl⟩⟩
    · rw [z0]; exact ⟨iff_of_false (l.irr _ d0) (l.irr _ hf), iff_of_true rfl rfl⟩
    · have dz := hz.dom hr
      refine ⟨⟨fun k => l.tr _ _ _ hf d0 dz a2 k, fun k => ?_⟩, iff_of_false z1.symm (ne hz)⟩
      rcases l.tot _ _ d0 dz with c | c | c
      exacts [c, absurd c.symm z1, absurd c (a3 _ ⟨hz, k⟩)]
    · have dx := hx.dom hr
      rw [z0]
      refine ⟨⟨fun k => ?_, fun k => l.tr _ _ _ dx hf d0 k a2⟩, iff_of_false x1 (ne hx).symm⟩
      rcases l.tot _ _ dx hf with c | c | c
      exacts [c, absurd c.symm (ne hx), absurd k (a3 _ ⟨hx, c⟩)]
    · exact ⟨Iff.rfl, Iff.rfl⟩
  have rB : SeqR R B B := ⟨hB.1, hB.1, rfl, fun k hk => ⟨⟨j, hj, k, e.symm ▸ hk, by rw [e]⟩, .inr ⟨fun z => a3 _ ⟨he, q⟩ (by rw [← z]; exact no k hk (z ▸ a2)), rfl⟩⟩⟩
  obtain ⟨r₁, r1, r2, r3⟩ := exists_seq (R := fun i z => SeqR R (ent r i) z) (by bdd [Fn0.seqR hR, Fn0.ent]) n fun i hi => by
    obtain ⟨z, z1, z2, z3⟩ := seq_fn (g := fun k => if ent (ent r i) k = e₀ then f else ent (ent r i) k) (.ite (by bdd [Fn0.ent]) (.const _) (.ent (.const _) (.var _))) (len (ent r i))
    refine ⟨z, (hr.2.2 i hi).1, z1, z2.symm, fun k hk => ⟨⟨i, hi, k, hk, rfl⟩, ?_⟩⟩
    by_cases c : ent (ent r i) k = e₀
    · exact .inl ⟨c, by rw [z3 k hk, if_pos c]⟩
    · exact .inr ⟨c, by rw [z3 k hk, if_neg c]⟩
  have hr₁ : Pts D L n r₁ := ⟨r1, r2, fun i hi => PI.pw P (r3 i hi) (hr.2.2 i hi) fun k hk => by
    have hk : k < len (ent r i) := (r3 i hi).2.2.1.symm ▸ hk
    rcases (r3 i hi).2.2.2 k hk with ⟨c, ⟨-, z⟩ | ⟨-, z⟩⟩ <;> rw [z]
    exacts [hf, c.dom hr]⟩
  have ty₁ := typB_ren l hB hR P rB hr hr₁ r3 ty
  obtain ⟨i, hi, k, hk, z⟩ := a1
  have A := min r₁ hr₁ ty₁ i hi
  -- at no place r is below r₁, so they are equal at i
  have E := (r3 i hi).2.2.1
  have A' : ¬ LexS L (ent r i) (ent r₁ i) := lex_le E fun k hk => by
    have hk : k < len (ent r i) := E.symm ▸ hk
    rcases (r3 i hi).2.2.2 k hk with ⟨c, ⟨z1, z2⟩ | ⟨-, z2⟩⟩ <;> rw [z2]
    · rw [z1]; exact l.asymm hf d0 a2
    · exact l.irr _ (c.dom hr)
  have same : ent r i = ent r₁ i := by
    rcases (pw_lin l).tot _ _ (hr.2.2 i hi) (hr₁.2.2 i hi) with c | c | c
    exacts [absurd (lexL.mp c) A', c, absurd (lexL.mp c) A]
  have := (r3 i hi).2.2.2 k hk
  rw [← same, ← z] at this
  rcases this.2 with ⟨-, c⟩ | ⟨c, -⟩
  · exact ne ⟨i, hi, k, hk, z⟩ c.symm
  · exact c rfl

/-! ### Joining two correspondences -/

/-- r over (D, L), B and r′ over (D′, L′), B′ correspond, and both are low. -/
structure Bij (D L : Set 𝔐.N) (B : 𝔐.N) (D' L' : Set 𝔐.N) (B' n r r' : 𝔐.N) : Prop where
  pts : Pts D L n r
  pts' : Pts D' L' n r'
  len : ∀ i, i < n → len (ent r i) = len (ent r' i)
  pi : PI L L' (Ex n r r')
  lenB : WeakBase.len B = WeakBase.len B'
  ter : ∀ k, k < WeakBase.len B → Ex n r r' (ent B k) (ent B' k)
  low : Low D L B n r
  low' : Low D' L' B' n r'

variable {n r r' u u' : 𝔐.N}

theorem Bij.symm (h : Bij D L B D' L' B' n r r') : Bij D' L' B' D L B n r' r := by
  have e' (i) (hi : i < n) := (h.len i hi).symm
  exact ⟨h.pts', h.pts, e', fun x x' z z' a b => h.pi.symm x x' z z' (a.swap e') (b.swap e'), h.lenB.symm, fun k hk => (h.ter k (h.lenB ▸ hk)).swap h.len, h.low', h.low⟩

/-- **Least tuples of one type, both with β at the place j, correspond.** -/
theorem bij_of (w : WO D L) (w' : WO D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') {τ j : 𝔐.N} (h : LeaT D L B n τ r) (h' : LeaT D' L' B' n τ r') (hj : j < n) (e : ent r j = B) (e' : ent r' j = B') : Bij D L B D' L' B' n r r' := by
  obtain ⟨P, ln⟩ := ex_PI w.toLin w'.toLin h.1.1 h'.1.1 h.1.2 h'.1.2
  have eB : len B = len B' := by rw [← e, ← e']; exact ln j hj
  exact ⟨h.1.1, h'.1.1, ln, P, eB, fun k hk => ⟨j, hj, k, e.symm ▸ hk, by rw [e], by rw [e']⟩, low_of w hB h hj e, low_of w' hB' h' hj e'⟩

/-- One step down: if x goes to a by r and to b by u, and a < b, there is a smaller such exponent. -/
theorem Bij.step (l' : Lin D' L') (h : Bij D L B D' L' B' n r r') (g : Bij D L B D' L' B' n u u') {x a b : 𝔐.N} (ha : Ex n r r' x a) (hb : Ex n u u' x b) (q : Less L' a b) :
    ∃ v p, Ex n r r' v p ∧ Ex n u u' v a ∧ p ≠ a ∧ Less L v x := by
  have hb' := hb.swap g.len
  have ha' := ha.swap h.len
  -- a occurs in u′
  have oa : Oc n u' a := by
    by_contra c
    obtain ⟨k, hk, k1, k2⟩ := g.low' b a hb'.left (ha'.left.dom h.pts') c q
    have hk := h.lenB.symm ▸ hk
    exact k2 ((g.pi _ _ _ _ hb (g.ter k hk)).1.mp ((h.pi _ _ _ _ ha (h.ter k hk)).1.mpr k1))
  obtain ⟨v, hv⟩ := oa.mate (r' := u)
  have hv := hv.swap fun i hi => (g.len i hi).symm
  have vx : Less L v x := (g.pi _ _ _ _ hv hb).1.mpr q
  -- its partner v occurs in r
  have ov : Oc n r v := by
    by_contra c
    obtain ⟨k, hk, k1, k2⟩ := h.low x v ha.left (hv.left.dom g.pts) c vx
    exact k2 ((h.pi _ _ _ _ ha (h.ter k hk)).1.mpr ((g.pi _ _ _ _ hv (g.ter k hk)).1.mp k1))
  obtain ⟨p, hp⟩ := ov.mate (r' := r')
  have pa := (h.pi _ _ _ _ hp ha).1.mp vx
  exact ⟨v, p, hp, hv, fun z => l'.irr _ (ha'.left.dom h.pts') (z ▸ pa), vx⟩

/-- **The two correspondences agree.** -/
theorem Bij.agree (w : WO D L) (l' : Lin D' L') (h : Bij D L B D' L' B' n r r') (g : Bij D L B D' L' B' n u u') {x a b : 𝔐.N} (ha : Ex n r r' x a) (hb : Ex n u u' x b) : a = b := by
  by_contra c
  obtain ⟨x, ⟨i, hi, k, hk, j, hj, m, hm, e1, e2⟩, mn⟩ := w.min (S := fun x => ∃ i, i < n ∧ ∃ k, k < WeakBase.len (ent r i) ∧ ∃ j, j < n ∧ ∃ m, m < WeakBase.len (ent u j) ∧
      ((x = ent (ent r i) k ∧ x = ent (ent u j) m) ∧ ent (ent r' i) k ≠ ent (ent u' j) m)) (by bdd [Fn0.ent, Fn0.len])
    (fun x ⟨i, hi, k, hk, _, _, _, _, e, _⟩ => (show Oc n r x from ⟨i, hi, k, hk, e.1⟩).dom h.pts) (a := x) (by
      obtain ⟨i, hi, k, hk, a1, a2⟩ := ha; obtain ⟨j, hj, m, hm, b1, b2⟩ := hb
      exact ⟨i, hi, k, hk, j, hj, m, hm, ⟨a1, b1⟩, a2 ▸ b2 ▸ c⟩)
  have ha : Ex n r r' x (ent (ent r' i) k) := ⟨i, hi, k, hk, e1.1, rfl⟩
  have hb : Ex n u u' x (ent (ent u' j) m) := ⟨j, hj, m, hm, e1.2, rfl⟩
  have bad {v p q : 𝔐.N} (hp : Ex n r r' v p) (hq : Ex n u u' v q) (ne : p ≠ q) (vx : Less L v x) : False := by
    obtain ⟨i, hi, k, hk, a1, a2⟩ := hp; obtain ⟨j, hj, m, hm, b1, b2⟩ := hq
    exact mn v ⟨i, hi, k, hk, j, hj, m, hm, ⟨a1, b1⟩, a2 ▸ b2 ▸ ne⟩ vx
  rcases l'.tot _ _ ((ha.swap h.len).left.dom h.pts') ((hb.swap g.len).left.dom g.pts') with q | q | q
  · obtain ⟨v, p, h1, h2, h3, h4⟩ := h.step l' g ha hb q; exact bad h1 h2 h3 h4
  · exact e2 q
  · obtain ⟨v, p, h1, h2, h3, h4⟩ := g.step l' h hb ha q; exact bad h2 h1 h3.symm h4

/-- The order of an exponent of r and one of u goes over. -/
theorem Bij.mono (w : WO D L) (w' : WO D' L') (h : Bij D L B D' L' B' n r r') (g : Bij D L B D' L' B' n u u') {x y a b : 𝔐.N} (ha : Ex n r r' x a) (hb : Ex n u u' y b) (q : Less L x y) : Less L' a b := by
  have l := w.toLin
  have ha' := ha.swap h.len
  have hb' := hb.swap g.len
  have dx := ha.left.dom h.pts; have dy := hb.left.dom g.pts
  rcases w'.toLin.tot _ _ (ha'.left.dom h.pts') (hb'.left.dom g.pts') with c | c | c
  · exact c
  · exact absurd (h.symm.agree w' l g.symm ha' (c.symm ▸ hb') ▸ q) (l.irr _ dy)
  · exfalso
    by_cases o : Oc n r' b
    · obtain ⟨v, hv'⟩ := o.mate (r' := r)
      have vx := (h.symm.pi _ _ _ _ hv' ha').1.mp c
      rw [h.symm.agree w' l g.symm hv' hb'] at vx
      exact l.asymm dx dy q vx
    · obtain ⟨k, hk, k1, k2⟩ := h.low' a b ha'.left (hb'.left.dom g.pts') o c
      have hk := h.lenB.symm ▸ hk
      have k3 := (g.pi _ _ _ _ hb (g.ter k hk)).1.mpr k1
      exact k2 ((h.pi _ _ _ _ ha (h.ter k hk)).1.mp (l.tr _ _ _ dx dy ((h.ter k hk).left.dom h.pts) q k3))

/-- **The two correspondences join to one that respects the orders.** -/
theorem Bij.join (w : WO D L) (w' : WO D' L') (h : Bij D L B D' L' B' n r r') (g : Bij D L B D' L' B' n u u') : PI L L' fun x a => Ex n r r' x a ∨ Ex n u u' x a := by
  have key {r r' u u' : 𝔐.N} (h : Bij D L B D' L' B' n r r') (g : Bij D L B D' L' B' n u u') {x y a b : 𝔐.N} (ha : Ex n r r' x a) (hb : Ex n u u' y b) : (Less L x y ↔ Less L' a b) ∧ (x = y ↔ a = b) :=
    ⟨⟨h.mono w w' g ha hb, h.symm.mono w' w g.symm (ha.swap h.len) (hb.swap g.len)⟩,
      fun e => h.agree w w'.toLin g ha (e ▸ hb), fun e => h.symm.agree w' w.toLin g.symm (ha.swap h.len) (e ▸ hb.swap g.len)⟩
  rintro x a y b (ha | ha) (hb | hb)
  exacts [h.pi _ _ _ _ ha hb, key h g ha hb, key g h ha hb, g.pi _ _ _ _ ha hb]

/-- **The order between the points of r and those of u is the same in both worlds.** -/
theorem Bij.lex (w : WO D L) (w' : WO D' L') (h : Bij D L B D' L' B' n r r') (g : Bij D L B D' L' B' n u u') {i j : 𝔐.N} (hi : i < n) (hj : j < n) : LexS L (ent r i) (ent u j) ↔ LexS L' (ent r' i) (ent u' j) := by
  have P := h.join w w' g
  exact lexL.symm.trans ((P.seq _ _ _ _ ⟨(h.pts.2.2 i hi).1, (h.pts'.2.2 i hi).1, h.len i hi, fun k hk => .inl ⟨i, hi, k, hk, rfl, rfl⟩⟩
    ⟨(g.pts.2.2 j hj).1, (g.pts'.2.2 j hj).1, g.len j hj, fun k hk => .inr ⟨j, hj, k, hk, rfl, rfl⟩⟩).1.trans lexL)
end
end LogicUnity.CrossRepo.WeakBase.Onl

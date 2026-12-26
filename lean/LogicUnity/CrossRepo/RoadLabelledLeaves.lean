import LogicUnity.CrossRepo.RoadLabelledSpine

/-!
# Labelled patterns of order 2: one ≤₁-chain with leaves of any kinds, no bound

The points of one kind form a ≤₁-chain, with any forest for ≤₂. The other points are ≤₁-maximal (leaves). They may lie on both sides
of the chain, and they have labels from any well-quasi-order. The points of the chain have no labels.

* `leaf_label_wqo`: these are well-quasi-ordered under coverings, for words with a forest (`RoadLabelledSpine.Wd`).
* `spine_code_wqo`, `spine_finite_wqo`: the same for coded patterns; with finitely many labels, kept exactly.
* `u_all`: the statement of the induction, for words on a base: a ≤₂-chain with letters from any well-quasi-order that comes first.
* `mark`: from coverings to coverings that keep the open points. `master`: the gluing lemma.

Open here: labels on the points of the chain with no bound, and patterns that are not on one ≤₁-chain.
-/

namespace LogicUnity.CrossRepo.RoadLabelledLeaves
open RoadLabelledPatterns (Pat min_bad H_zero)
open RoadLabelledSpine

variable {L : Type}

/-! ### 1. Open points and marked coverings -/

/-- x is on the chain and r-below all later points of the chain in P: it is open at the end of P. -/
def al (P : Wd L) (x : ℕ) : Prop := P.A x ∧ ∀ p ∈ P.X, P.A p → x < p → P.r x p

def MC [LE L] (P Q : Wd L) (f : ℕ → ℕ) : Prop := IsW P Q f ∧ ∀ x ∈ P.X, al P x → al Q (f x)

/-- A covering that sends open points to open points. -/
def MCov [LE L] (P Q : Wd L) : Prop := ∃ f, MC P Q f

theorem MCov.w [LE L] {P Q : Wd L} (h : MCov P Q) : WCov P Q := h.imp fun _ h => h.1

theorem isw_comp [Preorder L] {P Q R : Wd L} {f g : ℕ → ℕ} (hf : IsW P Q f) (hg : IsW Q R g) : IsW P R (g ∘ f) := fun x hx => by
  obtain ⟨a, b, k, c⟩ := hf x hx
  obtain ⟨a', b', k', c'⟩ := hg _ a
  exact ⟨a', b.trans b', k.trans k', fun y hy => ⟨(c' _ (hf y hy).1).1 ∘ (c y hy).1, (c' _ (hf y hy).1).2 ∘ (c y hy).2⟩⟩

theorem IsW.sub [LE L] {P Q : Wd L} {f : ℕ → ℕ} (hf : IsW P Q f) {Y : Finset ℕ} (hY : Y ⊆ P.X) : IsW (P.on Y) Q f := fun x hx =>
  ⟨(hf x (hY hx)).1, (hf x (hY hx)).2.1, (hf x (hY hx)).2.2.1, fun y hy => (hf x (hY hx)).2.2.2 y (hY hy)⟩

theorem IsW.to [LE L] {P Q : Wd L} {f : ℕ → ℕ} (hf : IsW P Q f) {Y : Finset ℕ} (hY : ∀ x ∈ P.X, f x ∈ Y) : IsW P (Q.on Y) f := fun x hx =>
  ⟨hY x hx, (hf x hx).2⟩

instance [Preorder L] : IsPreorder (Wd L) MCov where
  refl P := ⟨id, fun x hx => ⟨hx, le_rfl, Iff.rfl, fun _ _ => ⟨id, id⟩⟩, fun _ _ => id⟩
  trans := by
    rintro P Q R ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
    exact ⟨g ∘ f, isw_comp hf hg, fun x hx a => hg' _ (hf x hx).1 (hf' x hx a)⟩

/-- Words with marked coverings as order. -/
def MW (L : Type) : Type := Wd L

instance [Preorder L] : Preorder (MW L) where
  le := fun P Q => MCov (L := L) P Q
  le_refl := fun P => (inferInstance : IsPreorder (Wd L) MCov).refl P
  le_trans _ _ _ := (inferInstance : IsPreorder (Wd L) MCov).trans _ _ _

theorem al_chain {P : Wd L} {x y : ℕ} (hx : al P x) (hy : y ∈ P.X) (ay : P.A y) (l : x ≤ y) : x = y ∨ P.r x y :=
  l.lt_or_eq.elim (fun l => .inr (hx.2 y hy ay l)) .inl

/-- What is r-below an open point is open. -/
theorem al_of_r {P : Wd L} {w x : ℕ} (hx : al P x) (r : P.r w x) : al P w :=
  ⟨P.ra r, fun p hp ap l => by
    rcases lt_trichotomy p x with h | h | h
    · exact P.cv l h ap r
    · rwa [h]
    · exact P.tr r (hx.2 p hp ap h)⟩

/-- What is r-below a later point is open. -/
theorem al_of_later {P : Wd L} {Y : Finset ℕ} {w z : ℕ} (h : ∀ p ∈ Y, p < z) (r : P.r w z) : al (P.on Y) w :=
  ⟨P.ra r, fun p hp ap l => P.cv l (h p hp) ap r⟩

/-- The beginning of the set Y up to x. -/
def le (Y : Finset ℕ) (x : ℕ) : Finset ℕ := Y.filter fun y => y ≤ x

theorem mem_le {Y : Finset ℕ} {x y : ℕ} : y ∈ le Y x ↔ y ∈ Y ∧ y ≤ x := Finset.mem_filter

theorem al_le {P : Wd L} {Y : Finset ℕ} {x y : ℕ} (hx : x ∈ Y) (ax : al (P.on Y) x) (hy : y ≤ x) : al (P.on (le Y x)) y ↔ al (P.on Y) y :=
  ⟨fun h => by
    rcases hy.lt_or_eq with l | rfl
    · exact al_of_r (P := P.on Y) ax (h.2 x (mem_le.2 ⟨hx, le_rfl⟩) ax.1 l)
    · exact ax, fun h => ⟨h.1, fun p hp => h.2 p (mem_le.1 hp).1⟩⟩

theorem MC.le [LE L] {P Q : Wd L} {Y : Finset ℕ} {f : ℕ → ℕ} (h : MC (P.on Y) Q f) {x : ℕ} (hx : x ∈ Y) (ax : al (P.on Y) x) : MC (P.on (le Y x)) Q f :=
  ⟨IsW.sub (P := P.on Y) h.1 (Finset.filter_subset _ _), fun y hy a => h.2 y (mem_le.1 hy).1 ((al_le hx ax (mem_le.1 hy).2).1 a)⟩

/-! ### 2. The gluing lemma -/

/-- **Gluing.** P is A followed by B. A is covered with marks; B is covered by g; and for x in A and z in B with r x z there is a covering of
the beginning up to x that sends x r-below g z. Then the open points of A go to the least places that the beginnings allow. -/
theorem master [Preorder L] {P Q : Wd L} {A B A' B' : Finset ℕ} (hP : ∀ x ∈ P.X, x ∈ A ∨ x ∈ B) (hA' : A' ⊆ Q.X) (hB' : B' ⊆ Q.X)
    (ab : ∀ x ∈ A, ∀ z ∈ B, x < z) (ab' : ∀ x ∈ A', ∀ z ∈ B', x < z) (k : MCov (P.on A) (Q.on A')) {g : ℕ → ℕ} (hg : IsW (P.on B) (Q.on B') g)
    (ctx : ∀ z ∈ B, ∀ x ∈ A, P.r x z → ∃ e, MC (P.on (le A x)) (Q.on A') e ∧ Q.r (e x) (g z)) :
    ∃ f, IsW P Q f ∧ (∀ z ∈ B, f z = g z) ∧ ∀ x ∈ A, al (P.on A) x → f x ∈ A' ∧ al (Q.on A') (f x) ∧ ∀ e, MC (P.on (le A x)) (Q.on A') e → f x ≤ e x := by
  classical
  obtain ⟨k, hk⟩ := k
  let E : ℕ → ℕ → Prop := fun x y => ∃ e, MC (P.on (le A x)) (Q.on A') e ∧ e x = y
  have hE : ∀ x, ∃ y, x ∈ A → al (P.on A) x → E x y := fun x => by
    by_cases h : x ∈ A ∧ al (P.on A) x
    · exact ⟨k x, fun _ _ => ⟨k, hk.le h.1 h.2, rfl⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  have hE' : ∀ x, x ∈ A → al (P.on A) x → ∃ y, E x y := fun x a b => (hE x).imp fun _ h => h a b
  let θ : ℕ → ℕ := fun x => if h : ∃ y, E x y then Nat.find h else 0
  have θs : ∀ x ∈ A, al (P.on A) x → E x (θ x) := fun x a b => by
    have h := hE' x a b
    simp only [θ, h, dif_pos]; exact Nat.find_spec h
  have θm : ∀ {x e}, MC (P.on (le A x)) (Q.on A') e → θ x ≤ e x := fun {x e} h => by
    have h' : ∃ y, E x y := ⟨_, e, h, rfl⟩
    simp only [θ, h', dif_pos]; exact Nat.find_min' h' ⟨e, h, rfl⟩
  have memx : ∀ {x}, x ∈ A → x ∈ le A x := fun h => mem_le.2 ⟨h, le_rfl⟩
  have alx : ∀ {x}, x ∈ A → al (P.on A) x → al (P.on (le A x)) x := fun a b => (al_le a b le_rfl).2 b
  have θA : ∀ x ∈ A, al (P.on A) x → θ x ∈ A' ∧ al (Q.on A') (θ x) ∧ P.lab x ≤ Q.lab (θ x) := fun x a b => by
    obtain ⟨e, he, e'⟩ := θs x a b
    have h := he.1 x (memx a)
    have h2 := he.2 x (memx a) (alx a b)
    rw [e'] at h h2
    exact ⟨h.1, h2, h.2.1⟩
  have ex : ∀ x, ∃ e : ℕ → ℕ, x ∈ A → al (P.on A) x → MC (P.on (le A x)) (Q.on A') e ∧ e x = θ x := fun x => by
    by_cases h : x ∈ A ∧ al (P.on A) x
    · obtain ⟨e, he⟩ := θs x h.1 h.2
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨id, fun a b => absurd ⟨a, b⟩ h⟩
  choose m hm using ex
  have θl : ∀ x ∈ A, al (P.on A) x → ∀ y ∈ A, al (P.on A) y → x < y → θ x < θ y := fun x hx ax y hy ay l => by
    obtain ⟨h, h'⟩ := hm y hy ay
    have a := ((h.1 x (mem_le.2 ⟨hx, l.le⟩)).2.2.2 y (memx hy)).1 l
    have b : MC (P.on (le A x)) (Q.on A') (m y) := by
      have := MC.le h (mem_le.2 ⟨hx, l.le⟩) ((al_le hy ay l.le).2 ax)
      rwa [show le (le A y) x = le A x from by ext z; simp only [mem_le]; constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> first | exact h.1.1 | exact h.2 | exact ⟨h.1, h.2.trans l.le⟩] at this
    exact (θm b).trans_lt (h' ▸ a)
  have θle : ∀ x ∈ A, al (P.on A) x → ∀ y ∈ A, al (P.on A) y → x ≤ y → θ x ≤ θ y := fun x hx ax y hy ay l => by
    rcases l.lt_or_eq with l | rfl
    · exact (θl x hx ax y hy ay l).le
    · exact le_rfl
  let N : ℕ → Finset ℕ := fun w => A.filter fun x => al (P.on A) x ∧ w < x
  have mN : ∀ {w x}, x ∈ N w ↔ x ∈ A ∧ al (P.on A) x ∧ w < x := Finset.mem_filter
  let ε : Finset ℕ → ℕ → ℕ := fun S => if h : S.Nonempty then m (S.min' h) else k
  -- for a point w that is not open: its covering
  have pc : ∀ w ∈ A, (∀ x ∈ A, al (P.on A) x → x < w → θ x ≤ ε (N w) x ∧ al (Q.on A') (ε (N w) x) ∧ ε (N w) x ∈ A') ∧
      (∀ x ∈ A, al (P.on A) x → w < x → ¬al (P.on A) w → ε (N w) w < θ x) ∧
      ∀ v ∈ A, v ≤ w → ε (N w) v ∈ A' ∧ P.lab v ≤ Q.lab (ε (N w) v) ∧ (P.A v ↔ Q.A (ε (N w) v)) ∧
        ∀ u ∈ A, u ≤ w → (v < u → ε (N w) v < ε (N w) u) ∧ (P.r v u → Q.r (ε (N w) v) (ε (N w) u)) := fun w hw => by
    by_cases h : (N w).Nonempty
    · obtain ⟨n1, n2, n3⟩ := mN.1 (Finset.min'_mem _ h)
      have n4 : ∀ x ∈ N w, (N w).min' h ≤ x := fun x hx => Finset.min'_le _ x hx
      have e : ε (N w) = m ((N w).min' h) := by simp only [ε, h, dif_pos]
      rw [e]
      generalize (N w).min' h = n at n1 n2 n3 n4
      obtain ⟨h1, h2⟩ := hm n n1 n2
      have sub : ∀ v ∈ A, v ≤ w → v ∈ le A n := fun v hv l => mem_le.2 ⟨hv, l.trans n3.le⟩
      refine ⟨fun x hx ax l => ?_, fun x hx ax l _ => ?_, fun v hv l => ?_⟩
      · have xn := sub x hx l.le
        have b := MC.le h1 xn ((al_le n1 n2 (mem_le.1 xn).2).2 ax)
        rw [show le (le A n) x = le A x from by ext z; simp only [mem_le]; constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> first | exact h.1.1 | exact h.2 | exact ⟨h.1, h.2.trans (mem_le.1 xn).2⟩] at b
        exact ⟨θm b, h1.2 x xn ((al_le n1 n2 (mem_le.1 xn).2).2 ax), (h1.1 x xn).1⟩
      · have a := ((h1.1 w (sub w hw le_rfl)).2.2.2 n (memx n1)).1 n3
        rw [h2] at a
        exact a.trans_le (θle n n1 n2 x hx ax (n4 x (mN.2 ⟨hx, ax, l⟩)))
      · have := h1.1 v (sub v hv l)
        exact ⟨this.1, this.2.1, this.2.2.1, fun u hu l' => this.2.2.2 u (sub u hu l')⟩
    · have e : ε (N w) = k := by simp only [ε, h, dif_neg, not_false_iff]
      rw [e]
      refine ⟨fun x hx ax l => ⟨θm (hk.le hx ax), hk.2 x hx ax, (hk.1 x hx).1⟩, fun x hx ax l _ => absurd ⟨x, mN.2 ⟨hx, ax, l⟩⟩ h, fun v hv l => ?_⟩
      have := hk.1 v hv
      exact ⟨this.1, this.2.1, this.2.2.1, fun u hu _ => this.2.2.2 u hu⟩
  have same : ∀ w v, w < v → (∀ x ∈ A, al (P.on A) x → w < x → v < x) → N w = N v := fun w v l h => by
    ext x; rw [mN, mN]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, h x a b c⟩, fun ⟨a, b, c⟩ => ⟨a, b, l.trans c⟩⟩
  let f : ℕ → ℕ := fun x => if x ∈ B then g x else if al (P.on A) x then θ x else ε (N x) x
  have nB : ∀ x ∈ A, x ∉ B := fun x a b => absurd (ab x a x b) (lt_irrefl _)
  have fB : ∀ z ∈ B, f z = g z := fun z hz => if_pos hz
  have fa : ∀ x ∈ A, al (P.on A) x → f x = θ x := fun x hx a => by simp only [f, nB x hx, a, if_true, if_false]
  have fn : ∀ x ∈ A, ¬al (P.on A) x → f x = ε (N x) x := fun x hx a => by simp only [f, nB x hx, a, if_false]
  have fA' : ∀ x ∈ A, f x ∈ A' ∧ P.lab x ≤ Q.lab (f x) ∧ (P.A x ↔ Q.A (f x)) := fun x hx => by
    by_cases a : al (P.on A) x
    · rw [fa x hx a]
      obtain ⟨h1, h2, h3⟩ := θA x hx a
      exact ⟨h1, h3, iff_of_true a.1 h2.1⟩
    · rw [fn x hx a]
      obtain ⟨h1, h2, h3, _⟩ := (pc x hx).2.2 x hx le_rfl
      exact ⟨h1, h2, h3⟩
  refine ⟨f, fun x hx => ?_, fB, fun x hx a => by rw [fa x hx a]; exact ⟨(θA x hx a).1, (θA x hx a).2.1, fun e he => θm he⟩⟩
  rcases hP x hx with xA | xB
  swap
  · have h := hg x xB
    rw [fB x xB]
    refine ⟨hB' h.1, h.2.1, h.2.2.1, fun y hy => ?_⟩
    rcases hP y hy with yA | yB
    · have := ab y yA x xB
      exact ⟨fun l => absurd l this.not_gt, fun r => absurd (P.lt r) this.not_gt⟩
    · rw [fB y yB]; exact h.2.2.2 y yB
  obtain ⟨h1, h2, h3⟩ := fA' x xA
  refine ⟨hA' h1, h2, h3, fun y hy => ?_⟩
  rcases hP y hy with yA | yB
  swap
  · rw [fB y yB]
    have gy := (hg y yB).1
    refine ⟨fun _ => ab' _ h1 _ gy, fun r => ?_⟩
    have a : al (P.on A) x := al_of_later (fun p hp => ab p hp y yB) r
    obtain ⟨e, he, r'⟩ := ctx y yB x xA r
    have ey := he.1 x (memx xA)
    rw [fa x xA a]
    rcases al_chain (P := Q.on A') (θA x xA a).2.1 ey.1 (ey.2.2.1.1 a.1) (θm he) with h | h
    · rw [h]; exact r'
    · exact Q.tr h r'
  by_cases ax : al (P.on A) x <;> by_cases ay : al (P.on A) y
  · rw [fa x xA ax, fa y yA ay]
    refine ⟨θl x xA ax y yA ay, fun r => ?_⟩
    have l := θl x xA ax y yA ay (P.lt r)
    exact (θA x xA ax).2.1.2 _ (θA y yA ay).1 (θA y yA ay).2.1.1 l
  · rw [fa x xA ax, fn y yA ay]
    have key : x < y → θ x < ε (N y) y ∧ (P.r x y → Q.r (θ x) (ε (N y) y)) := fun l => by
      obtain ⟨p1, p2, p3⟩ := (pc y yA).1 x xA ax l
      have := ((pc y yA).2.2 x xA l.le).2.2.2 y yA le_rfl
      refine ⟨p1.trans_lt (this.1 l), fun r => ?_⟩
      rcases al_chain (P := Q.on A') (θA x xA ax).2.1 p3 p2.1 p1 with h | h
      · rw [h]; exact this.2 r
      · exact Q.tr h (this.2 r)
    exact ⟨fun l => (key l).1, fun r => (key (P.lt r)).2 r⟩
  · rw [fn x xA ax, fa y yA ay]
    exact ⟨fun l => (pc x xA).2.1 y yA ay l ax, fun r => absurd (al_of_r (P := P.on A) ay r) ax⟩
  · rw [fn x xA ax, fn y yA ay]
    have key : x < y → (∀ z ∈ A, al (P.on A) z → x < z → y < z) → (ε (N x) x < ε (N y) y) ∧ (P.r x y → Q.r (ε (N x) x) (ε (N y) y)) := fun l h => by
      rw [same x y l h]
      have := ((pc y yA).2.2 x xA l.le).2.2.2 y yA le_rfl
      exact ⟨this.1 l, this.2⟩
    refine ⟨fun l => ?_, fun r => (key (P.lt r) fun z hz az l => ?_).2 r⟩
    · by_cases h : ∀ z ∈ A, al (P.on A) z → x < z → y < z
      · exact (key l h).1
      · push Not at h
        obtain ⟨z, hz, az, l1, l2⟩ := h
        have l2 : z < y := lt_of_le_of_ne l2 fun e => ay (e ▸ az)
        obtain ⟨p1, _, _⟩ := (pc y yA).1 z hz az l2
        have := (((pc y yA).2.2 z hz l2.le).2.2.2 y yA le_rfl).1 l2
        exact ((pc x xA).2.1 z hz az l1 ax).trans (p1.trans_lt this)
    · by_contra n
      rcases (not_lt.1 n).lt_or_eq with n | rfl
      · exact ax (al_of_r (P := P.on A) az (P.cv l n az.1 r))
      · exact ay az

/-! ### 3. Words on a base -/

/-- The labels: letters of the base, points of the chain, leaves that may be above something, leaves that are above nothing. -/
abbrev Lb (S K1 K2 : Type) : Type := S ⊕ (Unit ⊕ (K1 ⊕ K2))

section Based
variable {S K1 K2 : Type}

/-- x is a point of the base. -/
def isB (P : Wd (Lb S K1 K2)) (x : ℕ) : Prop := ∃ σ, P.lab x = .inl σ

/-- A word on a base: the points of the base come first and form a chain for r. The letters are in W0, the leaves of the first kind in W1, those of the second kind in W2. -/
structure Bas (W0 : Set S) (W1 : Set K1) (W2 : Set K2) (P : Wd (Lb S K1 K2)) : Prop where
  b : ∀ x ∈ P.X, ∀ σ, P.lab x = .inl σ → σ ∈ W0 ∧ P.A x ∧ ∀ y ∈ P.X, y < x → isB P y ∧ P.r y x
  p : ∀ x ∈ P.X, P.lab x = .inr (.inl ()) → P.A x
  l1 : ∀ x ∈ P.X, ∀ κ, P.lab x = .inr (.inr (.inl κ)) → ¬P.A x ∧ κ ∈ W1
  l2 : ∀ x ∈ P.X, ∀ κ, P.lab x = .inr (.inr (.inr κ)) → ¬P.A x ∧ κ ∈ W2 ∧ ∀ y, ¬P.r y x

variable {W0 : Set S} {W1 : Set K1} {W2 : Set K2}

theorem Bas.on {P : Wd (Lb S K1 K2)} (h : Bas W0 W1 W2 P) {Y : Finset ℕ} (hY : Y ⊆ P.X) : Bas W0 W1 W2 (P.on Y) where
  b x hx σ e := ⟨(h.b x (hY hx) σ e).1, (h.b x (hY hx) σ e).2.1, fun y hy => (h.b x (hY hx) σ e).2.2 y (hY hy)⟩
  p x hx := h.p x (hY hx)
  l1 x hx := h.l1 x (hY hx)
  l2 x hx := h.l2 x (hY hx)

open Classical in
/-- The base. -/
noncomputable def bs (P : Wd (Lb S K1 K2)) : Finset ℕ := P.X.filter fun x => isB P x

open Classical in
/-- The other points. -/
noncomputable def nb (P : Wd (Lb S K1 K2)) : Finset ℕ := P.X.filter fun x => ¬isB P x

theorem mem_bs {P : Wd (Lb S K1 K2)} {x : ℕ} : x ∈ bs P ↔ x ∈ P.X ∧ isB P x := by classical simp [bs]
theorem mem_nb {P : Wd (Lb S K1 K2)} {x : ℕ} : x ∈ nb P ↔ x ∈ P.X ∧ ¬isB P x := by classical simp [nb]

theorem Bas.lt {P : Wd (Lb S K1 K2)} (h : Bas W0 W1 W2 P) {x z : ℕ} (hx : x ∈ bs P) (hz : z ∈ nb P) : x < z := by
  obtain ⟨hx, σ, e⟩ := mem_bs.1 hx
  obtain ⟨hz, n⟩ := mem_nb.1 hz
  by_contra l
  rcases (not_lt.1 l).lt_or_eq with l | rfl
  · exact n ((h.b x hx σ e).2.2 z hz l).1
  · exact n ⟨σ, e⟩

theorem Bas.al {P : Wd (Lb S K1 K2)} (h : Bas W0 W1 W2 P) {Y : Finset ℕ} (hY : Y ⊆ bs P) {x : ℕ} (hx : x ∈ Y) : al (P.on Y) x := by
  obtain ⟨hx, σ, e⟩ := mem_bs.1 (hY hx)
  refine ⟨(h.b x hx σ e).2.1, fun p hp _ l => ?_⟩
  obtain ⟨hp, τ, e'⟩ := mem_bs.1 (hY hp)
  exact ((h.b p hp τ e').2.2 x hx l).2

/-- All labels. -/
def All (W0 : Set S) (W1 : Set K1) (W2 : Set K2) : Set (Lb S K1 K2) := Sum.inl '' W0 ∪ Sum.inr '' (Set.univ.image Sum.inl ∪ Sum.inr '' (Sum.inl '' W1 ∪ Sum.inr '' W2))

theorem Bas.lab {P : Wd (Lb S K1 K2)} (h : Bas W0 W1 W2 P) {x : ℕ} (hx : x ∈ P.X) : P.lab x ∈ All W0 W1 W2 := by
  rcases e : P.lab x with σ | ⟨⟨⟩⟩ | κ | κ
  · exact .inl ⟨σ, (h.b x hx σ e).1, rfl⟩
  · exact .inr ⟨_, .inl ⟨(), trivial, rfl⟩, rfl⟩
  · exact .inr ⟨_, .inr ⟨_, .inl ⟨κ, (h.l1 x hx κ e).2, rfl⟩, rfl⟩, rfl⟩
  · exact .inr ⟨_, .inr ⟨_, .inr ⟨κ, (h.l2 x hx κ e).2.1, rfl⟩, rfl⟩, rfl⟩

variable [Preorder S] [Preorder K1] [Preorder K2]

theorem all_pwo (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) :
    (All W0 W1 W2).PartiallyWellOrderedOn (· ≤ ·) :=
  (h0.image_of_monotone_on fun _ _ _ _ h => Sum.inl_le_inl_iff.2 h).union
    ((((Set.toFinite _).partiallyWellOrderedOn.image_of_monotone_on fun _ _ _ _ h => Sum.inl_le_inl_iff.2 h).union
      (((h1.image_of_monotone_on fun _ _ _ _ h => Sum.inl_le_inl_iff.2 h).union (h2.image_of_monotone_on fun _ _ _ _ h => Sum.inr_le_inr_iff.2 h)).image_of_monotone_on
        fun _ _ _ _ h => Sum.inr_le_inr_iff.2 h)).image_of_monotone_on fun _ _ _ _ h => Sum.inr_le_inr_iff.2 h)

theorem isB_iff {P Q : Wd (Lb S K1 K2)} {x y : ℕ} (h : P.lab x ≤ Q.lab y) : isB P x ↔ isB Q y := by
  constructor
  · rintro ⟨σ, e⟩
    rw [e] at h
    rcases e' : Q.lab y with τ | τ
    · exact ⟨τ, e'⟩
    · rw [e'] at h; exact absurd h Sum.not_inl_le_inr
  · rintro ⟨σ, e⟩
    rw [e] at h
    rcases e' : P.lab x with τ | τ
    · exact ⟨τ, e'⟩
    · rw [e'] at h; exact absurd h Sum.not_inr_le_inl

/-- Words that are only a base. -/
theorem base_pwo (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) :
    {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∀ x ∈ P.X, isB P x}.PartiallyWellOrderedOn MCov := by
  refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun f hf => ?_
  let g : ℕ → Pat (Lb S K1 K2) := fun n => { X := (f n).X, r1 := fun _ _ => False, r2 := fun _ _ => False, lab := (f n).lab, lt := False.elim, t1 := fun h => h.elim, c1 := fun _ _ h => h, s := id, t2 := fun h => h.elim, c2 := fun h => h.elim }
  obtain ⟨m, n, mn, e, he⟩ := (H_zero (Lb S K1 K2) (Sum.inl '' W0) (h0.image_of_monotone_on fun _ _ _ _ h => Sum.inl_le_inl_iff.2 h)).exists_lt (f := g) fun n =>
    ⟨⟨fun _ => 0, fun x _ => ⟨le_rfl, fun _ _ _ => ⟨id, id⟩, fun _ _ h => h.elim⟩⟩, fun x hx => by
      obtain ⟨σ, e⟩ := (hf n).2 x hx
      exact ⟨σ, ((hf n).1.b x hx σ e).1, e.symm⟩⟩
  have aA : ∀ n, ∀ x ∈ (f n).X, (f n).A x ∧ ∀ y ∈ (f n).X, y < x → (f n).r y x := fun n x hx => by
    obtain ⟨σ, e⟩ := (hf n).2 x hx
    have := (hf n).1.b x hx σ e
    exact ⟨this.2.1, fun y hy l => (this.2.2 y hy l).2⟩
  refine ⟨m, n, mn, e, fun x hx => ?_, fun x hx _ => ?_⟩
  · obtain ⟨a, b, c⟩ := he x hx
    refine ⟨a, b, iff_of_true (aA m x hx).1 (aA n _ a).1, fun y hy => ⟨(c y hy).1, fun r => ?_⟩⟩
    exact (aA n _ (he y hy).1).2 _ a ((c y hy).1 ((f m).lt r))
  · have a := (he x hx).1
    exact ⟨(aA n _ a).1, fun p hp _ l => (aA n p hp).2 _ a l⟩

/-! ### 4. The part below a point, and a new base from the open points -/

omit [Preorder S] [Preorder K1] [Preorder K2] in
open Classical in
/-- The beginning of A up to the last point that is r-below z. -/
noncomputable def low {L : Type} (P : Wd L) (A : Finset ℕ) (z : ℕ) : Finset ℕ := A.filter fun x => ∃ y ∈ A, P.r y z ∧ x ≤ y

theorem mem_low {L : Type} {P : Wd L} {A : Finset ℕ} {z x : ℕ} : x ∈ low P A z ↔ x ∈ A ∧ ∃ y ∈ A, P.r y z ∧ x ≤ y := by classical simp [low]

theorem low_sub {L : Type} {P : Wd L} {A : Finset ℕ} {z : ℕ} : low P A z ⊆ A := fun _ h => (mem_low.1 h).1

theorem low_al {L : Type} {Q : Wd L} {A' : Finset ℕ} {z' q : ℕ} (hq : q ∈ low Q A' z') (a : al (Q.on (low Q A' z')) q) : Q.r q z' := by
  obtain ⟨_, y, hy, r', l⟩ := mem_low.1 hq
  rcases al_chain a (mem_low.2 ⟨hy, y, hy, r', le_rfl⟩ : y ∈ low Q A' z') (Q.ra r') l with e | e
  · rwa [e]
  · exact Q.tr e r'

theorem ctx_low {L : Type} [Preorder L] {P Q : Wd L} {A A' : Finset ℕ} {z z' : ℕ} (hz : ∀ x ∈ A, x < z) (hz' : ∀ x ∈ A', x < z') {e : ℕ → ℕ}
    (he : MC (P.on (low P A z)) (Q.on (low Q A' z')) e) {x : ℕ} (hx : x ∈ A) (r : P.r x z) : MC (P.on (le A x)) (Q.on A') e ∧ Q.r (e x) z' := by
  have xl : x ∈ low P A z := mem_low.2 ⟨hx, x, hx, r, le_rfl⟩
  have ax : al (P.on (low P A z)) x := al_of_later (fun p hp => hz p (low_sub hp)) r
  have h := MC.le he xl ax
  have eq : le (low P A z) x = le A x := by
    ext y; simp only [mem_le, mem_low]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, x, hx, r, h.2⟩, h.2⟩⟩
  rw [eq] at h
  have q : ∀ q ∈ low Q A' z', al (Q.on (low Q A' z')) q → Q.r q z' := fun q hq a => low_al hq a
  refine ⟨⟨fun y hy => ⟨low_sub (h.1 y hy).1, (h.1 y hy).2⟩, fun y hy a => al_of_later hz' (q _ (h.1 y hy).1 (h.2 y hy a))⟩, q _ (he.1 x xl).1 (he.2 x xl ax)⟩

/-- Labels on the new base. -/
def conv {S' : Type} : Lb S K1 K2 → Lb S' K1 K2
  | .inl _ => .inr (.inl ())
  | .inr t => .inr t

open Classical in
/-- The open points of A become a base; the letter of x is the beginning of A up to x. Then follows B. -/
noncomputable def reb (P : Wd (Lb S K1 K2)) (A B : Finset ℕ) : Wd (Lb (MW (Lb S K1 K2)) K1 K2) where
  X := (A.filter fun x => al (P.on A) x) ∪ B
  A := P.A
  r := P.r
  lab x := if x ∈ A then .inl (P.on (le A x)) else conv (P.lab x)
  ra := P.ra
  lt := P.lt
  tr := P.tr
  cv := P.cv

omit [Preorder S] [Preorder K1] [Preorder K2] in
theorem mem_reb {P : Wd (Lb S K1 K2)} {A B : Finset ℕ} {x : ℕ} : x ∈ (reb P A B).X ↔ (x ∈ A ∧ al (P.on A) x) ∨ x ∈ B := by classical simp [reb]

omit [Preorder S] [Preorder K1] [Preorder K2] in
theorem reb_lab {P : Wd (Lb S K1 K2)} {A B : Finset ℕ} {x : ℕ} (h : x ∈ A) : (reb P A B).lab x = .inl (P.on (le A x)) := if_pos h

omit [Preorder S] [Preorder K1] [Preorder K2] in
theorem reb_lab' {P : Wd (Lb S K1 K2)} {A B : Finset ℕ} {x : ℕ} (h : x ∉ A) (n : ¬isB P x) : ∃ t, P.lab x = .inr t ∧ (reb P A B).lab x = .inr t := by
  rcases e : P.lab x with σ | t
  · exact absurd ⟨σ, e⟩ n
  · exact ⟨t, rfl, by show (if x ∈ A then _ else conv (P.lab x)) = _; rw [if_neg h, e]; rfl⟩

omit [Preorder S] [Preorder K1] [Preorder K2] in
theorem reb_bas {P : Wd (Lb S K1 K2)} (h : Bas W0 W1 W2 P) {A B : Finset ℕ} (hB : B ⊆ P.X) (ab : ∀ x ∈ A, ∀ z ∈ B, x < z) (nB : ∀ z ∈ B, ¬isB P z)
    {T : Set (MW (Lb S K1 K2))} (hT : ∀ x ∈ A, al (P.on A) x → P.on (le A x) ∈ T) : Bas T W1 W2 (reb P A B) := by
  have dis : ∀ z ∈ B, z ∉ A := fun z hz a => absurd (ab z a z hz) (lt_irrefl _)
  have inB : ∀ x ∈ (reb P A B).X, ∀ t, (reb P A B).lab x = .inr t → x ∈ B ∧ P.lab x = .inr t := fun x hx t e => by
    rcases mem_reb.1 hx with a | b
    · rw [reb_lab a.1] at e; cases e
    · obtain ⟨t', e1, e2⟩ := reb_lab' (B := B) (dis x b) (nB x b)
      rw [e2] at e; cases e; exact ⟨b, e1⟩
  refine ⟨fun x hx σ e => ?_, fun x hx e => ?_, fun x hx κ e => ?_, fun x hx κ e => ?_⟩
  · rcases mem_reb.1 hx with a | b
    · rw [reb_lab a.1] at e
      cases e
      refine ⟨hT x a.1 a.2, a.2.1, fun y hy l => ?_⟩
      rcases mem_reb.1 hy with a' | b'
      · exact ⟨⟨_, reb_lab a'.1⟩, a'.2.2 x a.1 a.2.1 l⟩
      · exact absurd l (ab x a.1 y b').not_gt
    · obtain ⟨t, _, e2⟩ := reb_lab' (B := B) (dis x b) (nB x b)
      rw [e2] at e; cases e
  · obtain ⟨b, e⟩ := inB x hx _ e; exact h.p x (hB b) e
  · obtain ⟨b, e⟩ := inB x hx _ e; exact h.l1 x (hB b) κ e
  · obtain ⟨b, e⟩ := inB x hx _ e; exact h.l2 x (hB b) κ e

/-- A covering of the words on the new bases covers B, and gives the coverings of beginnings. -/
theorem reb_cov {P Q : Wd (Lb S K1 K2)} {A B A' B' : Finset ℕ} (ab : ∀ x ∈ A, ∀ z ∈ B, x < z) (ab' : ∀ x ∈ A', ∀ z ∈ B', x < z)
    (nB : ∀ z ∈ B, ¬isB P z) (nB' : ∀ z ∈ B', ¬isB Q z) {h : ℕ → ℕ} (hh : IsW (reb P A B) (reb Q A' B') h) :
    IsW (P.on B) (Q.on B') h ∧ ∀ z, P.A z ∨ z ∈ B → ∀ x ∈ A, al (P.on A) x → (z ∈ B → P.r x z → ∃ e, MC (P.on (le A x)) (Q.on A') e ∧ Q.r (e x) (h z)) := by
  have dis : ∀ z ∈ B, z ∉ A := fun z hz a => absurd (ab z a z hz) (lt_irrefl _)
  have dis' : ∀ z ∈ B', z ∉ A' := fun z hz a => absurd (ab' z a z hz) (lt_irrefl _)
  have hB : ∀ z ∈ B, h z ∈ B' ∧ P.lab z ≤ Q.lab (h z) := fun z hz => by
    obtain ⟨a, b, _⟩ := hh z (mem_reb.2 (.inr hz))
    obtain ⟨t, e1, e2⟩ := reb_lab' (B := B) (dis z hz) (nB z hz)
    rw [e2] at b
    rcases mem_reb.1 a with c | c
    · rw [reb_lab c.1] at b; exact absurd b Sum.not_inr_le_inl
    · obtain ⟨t', e1', e2'⟩ := reb_lab' (B := B') (dis' _ c) (nB' _ c)
      rw [e2'] at b
      exact ⟨c, by rw [e1, e1']; exact Sum.inr_le_inr_iff.2 (Sum.inr_le_inr_iff.1 b)⟩
  refine ⟨fun z hz => ⟨(hB z hz).1, (hB z hz).2, (hh z (mem_reb.2 (.inr hz))).2.2.1, fun y hy => (hh z (mem_reb.2 (.inr hz))).2.2.2 y (mem_reb.2 (.inr hy))⟩,
    fun z _ x hx ax hz r => ?_⟩
  obtain ⟨a, b, _, d⟩ := hh x (mem_reb.2 (.inl ⟨hx, ax⟩))
  have rz := (d z (mem_reb.2 (.inr hz))).2 r
  rw [reb_lab hx] at b
  rcases mem_reb.1 a with c | c
  swap
  · obtain ⟨t', _, e2'⟩ := reb_lab' (B := B') (dis' _ c) (nB' _ c)
    rw [e2'] at b; exact absurd b Sum.not_inl_le_inr
  rw [reb_lab c.1] at b
  obtain ⟨e, he⟩ : MCov (P.on (le A x)) (Q.on (le A' (h x))) := Sum.inl_le_inl_iff.1 b
  have xx : x ∈ le A x := mem_le.2 ⟨hx, le_rfl⟩
  have up : ∀ q ∈ le A' (h x), al (Q.on (le A' (h x))) q → al (Q.on A') q := fun q hq => (al_le c.1 c.2 (mem_le.1 hq).2).1
  refine ⟨e, ⟨fun y hy => ⟨(mem_le.1 (he.1 y hy).1).1, (he.1 y hy).2⟩, fun y hy a => up _ (he.1 y hy).1 (he.2 y hy a)⟩, ?_⟩
  have ex := (he.1 x xx).1
  rcases al_chain (up _ ex (he.2 x xx ((al_le hx ax le_rfl).2 ax))) c.1 c.2.1 (mem_le.1 ex).2 with e' | e'
  · rw [e']; exact rz
  · exact Q.tr e' rz

end Based

/-! ### 5. From coverings to marked coverings -/

section Mark
variable {S K1 K2 : Type} [Preorder S] [Preorder K1] [Preorder K2] {W0 : Set S} {W1 : Set K1} {W2 : Set K2}

/-- The words on a base with leaves from W1 and W2 are well-quasi-ordered under coverings, for all sets of letters. -/
def U (W1 : Set K1) (W2 : Set K2) : Prop := ∀ (S : Type) [Preorder S] (W0 : Set S), W0.PartiallyWellOrderedOn (· ≤ ·) →
  {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P}.PartiallyWellOrderedOn WCov

/-- z is the last point. -/
def Last {L : Type} (P : Wd L) (z : ℕ) : Prop := z ∈ P.X ∧ ∀ x ∈ P.X, x ≤ z

theorem Last.lt {L : Type} {P : Wd L} {z : ℕ} (h : Last P z) {x : ℕ} (hx : x ∈ P.X.erase z) : x < z :=
  lt_of_le_of_ne (h.2 x (Finset.mem_erase.1 hx).2) (Finset.mem_erase.1 hx).1

theorem or_last {L : Type} {P : Wd L} {z x : ℕ} (hx : x ∈ P.X) : x ∈ P.X.erase z ∨ x ∈ ({z} : Finset ℕ) := by
  by_cases e : x = z
  · exact .inr (Finset.mem_singleton.2 e)
  · exact .inl (Finset.mem_erase.2 ⟨e, hx⟩)

theorem isW_one {L : Type} [Preorder L] {P Q : Wd L} {z z' : ℕ} (l : P.lab z ≤ Q.lab z') (a : P.A z ↔ Q.A z') : IsW (P.on {z}) (Q.on {z'}) fun _ => z' := fun x hx => by
  obtain rfl := Finset.mem_singleton.1 hx
  refine ⟨Finset.mem_singleton_self _, l, a, fun y hy => ?_⟩
  obtain rfl := Finset.mem_singleton.1 hy
  exact ⟨fun l => absurd l (lt_irrefl _), fun r => absurd (P.lt r) (lt_irrefl _)⟩

/-- The last point is a leaf. -/
theorem case_leaf {L : Type} [Preorder L] {T : Set (Wd L)} {V : Set L} (hT : T.PartiallyWellOrderedOn MCov) (hV : V.PartiallyWellOrderedOn (· ≤ ·)) :
    {P : Wd L | ∃ z, Last P z ∧ ¬P.A z ∧ P.lab z ∈ V ∧ ∀ Y ⊆ P.X, z ∉ Y → (∀ x ∈ Y, al (P.on Y) x → al P x) → P.on Y ∈ T}.PartiallyWellOrderedOn MCov := by
  refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun f hf => ?_
  choose z h1 h2 h3 h4 using hf
  have hT' : @Set.PartiallyWellOrderedOn (MW L) T (· ≤ ·) := hT
  have nz : ∀ n, z n ∉ (f n).X.erase (z n) := fun n => Finset.notMem_erase _ _
  have up : ∀ n x, al ((f n).on ((f n).X.erase (z n))) x → al (f n) x := fun n x a => ⟨a.1, fun p hp ap => a.2 p (Finset.mem_erase.2 ⟨fun e => h2 n (e ▸ ap), hp⟩) ap⟩
  obtain ⟨m, n, mn, l, k, e, he⟩ := (hV.prod (hT'.prod hT')).exists_lt (f := fun n => ((f n).lab (z n), (f n).on ((f n).X.erase (z n)), (f n).on (low (f n) ((f n).X.erase (z n)) (z n))))
    fun n => ⟨h3 n, h4 n _ (Finset.erase_subset _ _) (nz n) fun x _ => up n x, h4 n _ (low_sub.trans (Finset.erase_subset _ _)) (fun h => nz n (low_sub h)) fun x hx a =>
      up n x (al_of_later (fun p hp => (h1 n).lt hp) (low_al hx a))⟩
  have k : MCov ((f m).on ((f m).X.erase (z m))) ((f n).on ((f n).X.erase (z n))) := k
  have he : MC ((f m).on (low (f m) ((f m).X.erase (z m)) (z m))) ((f n).on (low (f n) ((f n).X.erase (z n)) (z n))) e := he
  obtain ⟨g, g1, _, g3⟩ := master (P := f m) (Q := f n) (B := {z m}) (B' := {z n}) (fun x hx => or_last hx) (Finset.erase_subset _ _) (Finset.singleton_subset_iff.2 (h1 n).1)
    (fun x hx y hy => by rw [Finset.mem_singleton.1 hy]; exact (h1 m).lt hx) (fun x hx y hy => by rw [Finset.mem_singleton.1 hy]; exact (h1 n).lt hx) k
    (isW_one l (iff_of_false (h2 m) (h2 n))) fun y hy x hx r => by
      rw [Finset.mem_singleton.1 hy] at r
      exact ⟨e, ctx_low (fun x hx => (h1 m).lt hx) (fun x hx => (h1 n).lt hx) he hx r⟩
  refine ⟨m, n, mn, g, g1, fun x hx a => ?_⟩
  have xz : x ∈ (f m).X.erase (z m) := Finset.mem_erase.2 ⟨fun e => h2 m (e ▸ a.1), hx⟩
  obtain ⟨_, b, _⟩ := g3 x xz ⟨a.1, fun p hp => a.2 p (Finset.mem_erase.1 hp).2⟩
  exact ⟨b.1, fun p hp ap l => b.2 p (Finset.mem_erase.2 ⟨fun e => h2 n (e ▸ ap), hp⟩) ap l⟩

/-- With the last point on the chain, open means to be this point or r-below it. -/
theorem mark_of_last {L : Type} [Preorder L] {P Q : Wd L} {z z' : ℕ} (h : Last P z) (h' : Last Q z') (a : P.A z) (a' : Q.A z') {g : ℕ → ℕ} (hg : IsW P Q g) (gz : g z = z') : MC P Q g :=
  ⟨hg, fun x hx ax => by
    rcases (h.2 x hx).lt_or_eq with l | rfl
    · have := ((hg x hx).2.2.2 z h.1).2 (ax.2 z h.1 a l)
      rw [gz] at this
      exact al_of_r (P := Q) (x := z') ⟨a', fun p hp _ l => absurd l (h'.2 p hp).not_gt⟩ this
    · rw [gz]; exact ⟨a', fun p hp _ l => absurd l (h'.2 p hp).not_gt⟩⟩

theorem ext_last {L : Type} [Preorder L] {P Q : Wd L} {B B' : Finset ℕ} {z z' : ℕ} (hz : ∀ x ∈ B, x < z) (hz' : ∀ x ∈ B', x < z') (nr : ∀ x ∈ B, ¬P.r x z) (l : P.lab z ≤ Q.lab z')
    (a : P.A z ↔ Q.A z') {h : ℕ → ℕ} (hh : IsW (P.on B) (Q.on B') h) : IsW (P.on (insert z B)) (Q.on (insert z' B')) fun x => if x = z then z' else h x := fun x hx => by
  rcases Finset.mem_insert.1 hx with rfl | xB
  · simp only [if_true]
    refine ⟨Finset.mem_insert_self _ _, l, a, fun y hy => ?_⟩
    have : y ≤ x := by rcases Finset.mem_insert.1 hy with rfl | h; exacts [le_rfl, (hz y h).le]
    exact ⟨fun l => absurd l this.not_gt, fun r => absurd (P.lt r) this.not_gt⟩
  · have n := (hz x xB).ne
    have h1 := hh x xB
    simp only [n, if_false]
    refine ⟨Finset.mem_insert_of_mem h1.1, h1.2.1, h1.2.2.1, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | yB
    · simp only [if_true]; exact ⟨fun _ => hz' _ h1.1, fun r => absurd r (nr x xB)⟩
    · simp only [(hz y yB).ne, if_false]; exact h1.2.2.2 y yB

/-- The last point is on the chain and only points of the base are below it. -/
theorem case_base (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·))
    {T : Set (Wd (Lb S K1 K2))} (hT : T.PartiallyWellOrderedOn WCov) :
    {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∃ z, Last P z ∧ P.A z ∧ ¬isB P z ∧ (∀ y ∈ P.X, P.r y z → isB P y) ∧ P.on (P.X.erase z) ∈ T}.PartiallyWellOrderedOn MCov := by
  classical
  refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun f hf => ?_
  choose hb z z1 z2 z3 z4 z5 using hf
  have hT' : @Set.PartiallyWellOrderedOn (Wd (Lb S K1 K2)) (T) (· ≤ ·) := hT
  have hB : @Set.PartiallyWellOrderedOn (MW (Lb S K1 K2)) {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∀ x ∈ P.X, isB P x} (· ≤ ·) := base_pwo h0
  have bz : ∀ n, ∀ x ∈ bs (f n), x < z n := fun n x hx => (hb n).lt hx (mem_nb.2 ⟨(z1 n).1, z3 n⟩)
  obtain ⟨m, n, mn, l, ⟨h, hh⟩, e, he⟩ := ((all_pwo h0 h1 h2).prod (hT'.prod hB)).exists_lt
    (f := fun n => ((f n).lab (z n), (f n).on ((f n).X.erase (z n)), (f n).on (low (f n) (bs (f n)) (z n))))
    fun n => ⟨(hb n).lab (z1 n).1, z5 n, (hb n).on (low_sub.trans fun x hx => (mem_bs.1 hx).1), fun x hx => (mem_bs.1 (low_sub hx)).2⟩
  have er : ∀ n, ∀ x ∈ bs (f n), x ∈ (f n).X.erase (z n) := fun n x hx => Finset.mem_erase.2 ⟨(bz n x hx).ne, (mem_bs.1 hx).1⟩
  have hbs : ∀ x ∈ bs (f m), h x ∈ bs (f n) := fun x hx =>
    mem_bs.2 ⟨(Finset.mem_erase.1 (hh x (er m x hx)).1).2, (isB_iff (hh x (er m x hx)).2.1).1 (mem_bs.1 hx).2⟩
  let D : ℕ → Finset ℕ := fun n => (nb (f n)).erase (z n)
  have mD : ∀ {n x}, x ∈ D n ↔ x ≠ z n ∧ x ∈ (f n).X ∧ ¬isB (f n) x := fun {n x} => by simp only [D, Finset.mem_erase, mem_nb]
  have eD : ∀ n, insert (z n) (D n) = nb (f n) := fun n => Finset.insert_erase (mem_nb.2 ⟨(z1 n).1, z3 n⟩)
  have Dz : ∀ n, ∀ x ∈ D n, x < z n := fun n x hx => (z1 n).lt (Finset.mem_erase.2 ⟨(mD.1 hx).1, (mD.1 hx).2.1⟩)
  have hD : IsW ((f m).on (D m)) ((f n).on (D n)) h := fun x hx => by
    have xe : x ∈ (f m).X.erase (z m) := Finset.mem_erase.2 ⟨(mD.1 hx).1, (mD.1 hx).2.1⟩
    have hx' := hh x xe
    refine ⟨mD.2 ⟨(Finset.mem_erase.1 hx'.1).1, (Finset.mem_erase.1 hx'.1).2, fun b => (mD.1 hx).2.2 ((isB_iff hx'.2.1).2 b)⟩, hx'.2.1, hx'.2.2.1, fun y hy => ?_⟩
    exact hx'.2.2.2 y (Finset.mem_erase.2 ⟨(mD.1 hy).1, (mD.1 hy).2.1⟩)
  have G := ext_last (Dz m) (Dz n) (fun x hx r => (mD.1 hx).2.2 (z4 m x (mD.1 hx).2.1 r)) l (iff_of_true (z2 m) (z2 n)) hD
  rw [eD, eD] at G
  have K : MC ((f m).on (bs (f m))) ((f n).on (bs (f n))) h := ⟨fun x hx => ⟨hbs x hx, (hh x (er m x hx)).2.1, (hh x (er m x hx)).2.2.1, fun y hy => (hh x (er m x hx)).2.2.2 y (er m y hy)⟩,
    fun x hx _ => (hb n).al (Finset.Subset.refl _) (hbs x hx)⟩
  obtain ⟨g, g1, g2, _⟩ := master (P := f m) (Q := f n) (A := bs (f m)) (A' := bs (f n)) (fun x hx => by
      by_cases b : isB (f m) x
      · exact .inl (mem_bs.2 ⟨hx, b⟩)
      · exact .inr (mem_nb.2 ⟨hx, b⟩)) (fun x hx => (mem_bs.1 hx).1) (fun x hx => (mem_nb.1 hx).1) (fun x hx y hy => (hb m).lt hx hy) (fun x hx y hy => (hb n).lt hx hy) ⟨h, K⟩ G
    fun y hy x hx r => by
      by_cases c : y = z m
      · subst c
        simp only [if_true]
        exact ⟨e, ctx_low (bz m) (bz n) he hx r⟩
      · simp only [c, if_false]
        exact ⟨h, K.le hx ((hb m).al (Finset.Subset.refl _) hx), ((hh x (er m x hx)).2.2.2 y (Finset.mem_erase.2 ⟨c, (mem_nb.1 hy).1⟩)).2 r⟩
  refine ⟨m, n, mn, g, mark_of_last (z1 m) (z1 n) (z2 m) (z2 n) g1 ?_⟩
  rw [g2 _ (mem_nb.2 ⟨(z1 m).1, z3 m⟩)]; simp

/-- The last point is on the chain and another point of the word is below it. -/
theorem case_chain (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) (u : U W1 W2)
    {T : Set (Wd (Lb S K1 K2))} (hT : T.PartiallyWellOrderedOn MCov) :
    {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∃ z, Last P z ∧ P.A z ∧ (∃ y ∈ P.X, P.r y z ∧ ¬isB P y) ∧ ∀ Y ⊆ P.X, z ∉ Y → (∀ x ∈ Y, al (P.on Y) x → al P x) → P.on Y ∈ T}.PartiallyWellOrderedOn MCov := by
  classical
  refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun f hf => ?_
  choose hb z z1 z2 z3 z4 using hf
  -- the last point y below z
  have ex : ∀ n, ∃ y ∈ (f n).X, (f n).r y (z n) ∧ ¬isB (f n) y ∧ ∀ x ∈ (f n).X, (f n).r x (z n) → x ≤ y := fun n => by
    obtain ⟨y0, a, b, c⟩ := z3 n
    let F := (f n).X.filter fun x => (f n).r x (z n)
    have mF : ∀ {x}, x ∈ F ↔ x ∈ (f n).X ∧ (f n).r x (z n) := Finset.mem_filter
    have ne : F.Nonempty := ⟨y0, mF.2 ⟨a, b⟩⟩
    obtain ⟨h1, h2⟩ := mF.1 (Finset.max'_mem F ne)
    refine ⟨F.max' ne, h1, h2, fun ⟨σ, e⟩ => c ?_, fun x hx r => Finset.le_max' F x (mF.2 ⟨hx, r⟩)⟩
    rcases (Finset.le_max' F y0 (mF.2 ⟨a, b⟩)).lt_or_eq with l | e'
    · exact (((hb n).b _ h1 σ e).2.2 y0 a l).1
    · rw [e']; exact ⟨σ, e⟩
  choose y y1 y2 y3 y4 using ex
  let A : ℕ → Finset ℕ := fun n => le (f n).X (y n)
  let B : ℕ → Finset ℕ := fun n => (f n).X.filter fun x => y n < x ∧ x ≠ z n
  have mA : ∀ {n x}, x ∈ A n ↔ x ∈ (f n).X ∧ x ≤ y n := mem_le
  have mB : ∀ {n x}, x ∈ B n ↔ x ∈ (f n).X ∧ y n < x ∧ x ≠ z n := Finset.mem_filter
  have yz : ∀ n, y n < z n := fun n => (f n).lt (y2 n)
  have Bz : ∀ n, ∀ x ∈ B n, x < z n := fun n x hx => (z1 n).lt (Finset.mem_erase.2 ⟨(mB.1 hx).2.2, (mB.1 hx).1⟩)
  have ab : ∀ n, ∀ x ∈ A n, ∀ w ∈ B n, x < w := fun n x hx w hw => (mA.1 hx).2.trans_lt (mB.1 hw).2.1
  have nb' : ∀ n, ∀ x ∈ (f n).X, y n < x → ¬isB (f n) x := fun n x hx l ⟨σ, e⟩ => y3 n (((hb n).b x hx σ e).2.2 _ (y1 n) l).1
  have nB : ∀ n, ∀ w ∈ B n, ¬isB (f n) w := fun n w hw => nb' n w (mB.1 hw).1 (mB.1 hw).2.1
  have up : ∀ n, ∀ x ∈ A n, al ((f n).on (A n)) x → al (f n) x := fun n x hx a => by
    have zz : al (f n) (z n) := ⟨z2 n, fun p hp _ l => absurd l ((z1 n).2 p hp).not_gt⟩
    rcases al_chain a (mA.2 ⟨y1 n, le_rfl⟩ : y n ∈ A n) ((f n).ra (y2 n)) (mA.1 hx).2 with e | e
    · exact al_of_r zz (e ▸ y2 n)
    · exact al_of_r zz ((f n).tr e (y2 n))
  have sA : ∀ n (Y : Finset ℕ), Y ⊆ A n → (∀ x ∈ Y, al ((f n).on Y) x → al ((f n).on (A n)) x) → (f n).on Y ∈ T := fun n Y hY h =>
    z4 n Y (fun x hx => (mA.1 (hY hx)).1) (fun h => absurd (mA.1 (hY h)).2 (yz n).not_ge) fun x hx a => up n x (hY hx) (h x hx a)
  have hT' : @Set.PartiallyWellOrderedOn (MW (Lb S K1 K2)) T (· ≤ ·) := hT
  have hG : @Set.PartiallyWellOrderedOn (Wd (Lb (MW (Lb S K1 K2)) K1 K2)) {P | Bas T W1 W2 P} (· ≤ ·) := u (MW (Lb S K1 K2)) T hT'
  obtain ⟨m, n, mn, l, k, h, hh⟩ := ((all_pwo h0 h1 h2).prod (hT'.prod hG)).exists_lt
    (f := fun n => ((f n).lab (z n), (f n).on (A n), reb (f n) (A n) (B n)))
    fun n => ⟨(hb n).lab (z1 n).1, sA n _ (Finset.Subset.refl _) fun _ _ a => a, reb_bas (hb n) (fun x hx => (mB.1 hx).1) (ab n) (nB n) fun x hx ax => sA n _ (Finset.filter_subset _ _) fun q hq => (al_le hx ax (mem_le.1 hq).2).1⟩
  obtain ⟨hB, hc⟩ := reb_cov (ab m) (ab n) (nB m) (nB n) hh
  have k : MCov ((f m).on (A m)) ((f n).on (A n)) := k
  have G := ext_last (Bz m) (Bz n) (fun x hx r => absurd (y4 m x (mB.1 hx).1 r) (mB.1 hx).2.1.not_ge) l (iff_of_true (z2 m) (z2 n)) hB
  obtain ⟨g, g1, g2, _⟩ := master (P := f m) (Q := f n) (A := A m) (A' := A n) (fun x hx => by
      by_cases b : x ≤ y m
      · exact .inl (mA.2 ⟨hx, b⟩)
      · by_cases c : x = z m
        · exact .inr (c ▸ Finset.mem_insert_self _ _)
        · exact .inr (Finset.mem_insert_of_mem (mB.2 ⟨hx, not_le.1 b, c⟩))) (fun x hx => (mA.1 hx).1)
    (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | h; exacts [(z1 n).1, (mB.1 h).1])
    (fun x hx w hw => by rcases Finset.mem_insert.1 hw with rfl | h; exacts [(mA.1 hx).2.trans_lt (yz m), ab m x hx w h])
    (fun x hx w hw => by rcases Finset.mem_insert.1 hw with rfl | h; exacts [(mA.1 hx).2.trans_lt (yz n), ab n x hx w h]) k G
    fun w hw x hx r => by
      by_cases c : w = z m
      · subst c
        simp only [if_true]
        obtain ⟨e, he⟩ := k
        have ax : al ((f m).on (A m)) x := al_of_later (fun p hp => (mA.1 hp).2.trans_lt (yz m)) r
        refine ⟨e, he.le hx ax, ?_⟩
        have ex := (he.1 x hx).1
        rcases al_chain (he.2 x hx ax) (mA.2 ⟨y1 n, le_rfl⟩ : y n ∈ A n) ((f n).ra (y2 n)) (mA.1 ex).2 with e' | e'
        · rw [e']; exact y2 n
        · exact (f n).tr e' (y2 n)
      · simp only [c, if_false]
        have wB : w ∈ B m := (Finset.mem_insert.1 hw).resolve_left c
        exact hc w (.inr wB) x hx (al_of_later (fun p hp => ab m p hp w wB) r) wB r
  refine ⟨m, n, mn, g, mark_of_last (z1 m) (z1 n) (z2 m) (z2 n) g1 ?_⟩
  rw [g2 _ (Finset.mem_insert_self _ _)]; simp

/-- **Coverings can be marked.** -/
theorem mark (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) (u : U W1 W2) (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) :
    {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P}.PartiallyWellOrderedOn MCov := by
  classical
  by_contra bad
  obtain ⟨f, f1, f2, f3⟩ := min_bad (α := Wd (Lb S K1 K2)) MCov (fun P => P.X.card) _ bad
  have all := ((base_pwo (W1 := W1) (W2 := W2) h0).union (case_leaf f3 (all_pwo h0 h1 h2))).union
    ((case_base h0 h1 h2 (u S W0 h0)).union (case_chain h0 h1 h2 u f3))
  obtain ⟨m, n, mn, r⟩ := all.exists_lt (f := f) fun n => by
    by_cases b : ∀ x ∈ (f n).X, isB (f n) x
    · exact .inl (.inl ⟨f1 n, b⟩)
    push Not at b
    obtain ⟨x0, hx0, nx0⟩ := b
    have ne : (f n).X.Nonempty := ⟨x0, hx0⟩
    let z := (f n).X.max' ne
    have hz : Last (f n) z := ⟨Finset.max'_mem _ _, fun x hx => Finset.le_max' _ x hx⟩
    have small : ∀ Y ⊆ (f n).X, z ∉ Y → (∀ x ∈ Y, al ((f n).on Y) x → al (f n) x) → (f n).on Y ∈ {y : Wd (Lb S K1 K2) | y ∈ {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P} ∧ ∃ n, MCov y (f n) ∧ y.X.card < (f n).X.card} := fun Y hY no up =>
      ⟨(f1 n).on hY, n, ⟨id, fun x hx => ⟨hY hx, le_rfl, Iff.rfl, fun _ _ => ⟨id, id⟩⟩, up⟩, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hY, fun e => no (by
        have : Y = (f n).X := e
        rw [this]; exact hz.1)⟩)⟩
    by_cases a : (f n).A z
    swap
    · exact .inl (.inr ⟨z, hz, a, (f1 n).lab hz.1, small⟩)
    by_cases c : ∃ y ∈ (f n).X, (f n).r y z ∧ ¬isB (f n) y
    · exact .inr (.inr ⟨f1 n, z, hz, a, c, small⟩)
    · push Not at c
      refine .inr (.inl ⟨f1 n, z, hz, a, fun ⟨σ, e⟩ => ?_, c, (f1 n).on (Finset.erase_subset _ _)⟩)
      rcases (hz.2 x0 hx0).lt_or_eq with l | e'
      · exact nx0 (((f1 n).b z hz.1 σ e).2.2 x0 hx0 l).1
      · exact nx0 (e' ▸ ⟨σ, e⟩)
  exact f2 m n mn r

end Mark

/-! ### 6. When one kind of leaf is missing -/

section Miss
variable {S K1 K2 : Type} [Preorder S] [Preorder K1] [Preorder K2] {W0 : Set S} {W1 : Set K1} {W2 : Set K2}

/-- The label of a leaf of the first kind that is at least ν. -/
def bigL (ν : K1) (l : Lb S K1 K2) : Prop := ∃ κ, l = .inr (.inr (.inl κ)) ∧ ν ≤ κ

open Classical in
/-- The leaves with a label ≥ ν become leaves of the second kind; T is added to the label. -/
noncomputable def hatL {M : Type} (ν : K1) (l : Lb S K1 K2) (T : M) : Lb S K1 (K2 ⊕ (K1 × M)) :=
  match l with
  | .inl σ => .inl σ
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr (.inl κ)) => if ν ≤ κ then .inr (.inr (.inr (.inr (κ, T)))) else .inr (.inr (.inl κ))
  | .inr (.inr (.inr κ)) => .inr (.inr (.inr (.inl κ)))

theorem hatL_le {M : Type} [Preorder M] {ν : K1} {l l' : Lb S K1 K2} {T T' : M} (h : hatL ν l T ≤ hatL ν l' T') :
    l ≤ l' ∧ (bigL ν l ↔ bigL ν l') ∧ (bigL ν l → T ≤ T') := by
  rcases l with σ | u | κ | κ <;> rcases l' with σ' | u' | κ' | κ' <;> simp only [hatL, bigL] at h ⊢ <;> (try split_ifs at h) <;>
    simp_all [Prod.le_def]

omit [Preorder S] [Preorder K2] in
theorem hatL_b {M : Type} {ν : K1} {l : Lb S K1 K2} {T : M} {σ : S} : hatL ν l T = .inl σ ↔ l = .inl σ := by
  rcases l with σ | u | κ | κ <;> simp only [hatL] <;> (try split_ifs) <;> simp

omit [Preorder S] [Preorder K2] in
theorem hatL_p {M : Type} {ν : K1} {l : Lb S K1 K2} {T : M} (h : hatL ν l T = .inr (.inl ())) : l = .inr (.inl ()) := by
  rcases l with σ | ⟨⟨⟩⟩ | κ | κ
  · cases h
  · rfl
  · simp only [hatL] at h; split_ifs at h <;> simp at h
  · simp only [hatL] at h; simp at h

omit [Preorder S] [Preorder K2] in
theorem hatL_1 {M : Type} {ν : K1} {l : Lb S K1 K2} {T : M} {κ : K1} (h : hatL ν l T = .inr (.inr (.inl κ))) : l = .inr (.inr (.inl κ)) ∧ ¬ν ≤ κ := by
  rcases l with σ | u | κ' | κ' <;> simp only [hatL] at h <;> (try split_ifs at h with q) <;> simp at h
  subst h; exact ⟨rfl, q⟩

omit [Preorder S] [Preorder K2] in
theorem hatL_2 {M : Type} {ν : K1} {l : Lb S K1 K2} {T : M} {κ : K2 ⊕ (K1 × M)} (h : hatL ν l T = .inr (.inr (.inr κ))) :
    (∃ κ', l = .inr (.inr (.inl κ')) ∧ ν ≤ κ' ∧ κ = .inr (κ', T)) ∨ ∃ κ', l = .inr (.inr (.inr κ')) ∧ κ = .inl κ' := by
  rcases l with σ | u | κ' | κ' <;> simp only [hatL] at h <;> (try split_ifs at h with q) <;> simp at h
  · exact .inl ⟨κ', rfl, q, h.symm⟩
  · exact .inr ⟨κ', rfl, h.symm⟩

open Classical in
noncomputable def hat (ν : K1) (P : Wd (Lb S K1 K2)) : Wd (Lb S K1 (K2 ⊕ (K1 × MW (Lb S K1 K2)))) where
  X := P.X
  A := P.A
  r x y := P.r x y ∧ ¬(¬P.A y ∧ bigL ν (P.lab y))
  lab x := hatL ν (P.lab x) (P.on (low P (bs P) x))
  ra h := P.ra h.1
  lt h := P.lt h.1
  tr h h' := ⟨P.tr h.1 h'.1, h'.2⟩
  cv l l' a h := ⟨P.cv l l' a h.1, fun n => n.1 a⟩

/-- No leaf with a label ≥ ν is above a point outside the base. -/
def Miss1 (ν : K1) (P : Wd (Lb S K1 K2)) : Prop := ∀ z ∈ P.X, bigL ν (P.lab z) → ∀ y ∈ P.X, ¬isB P y → ¬P.r y z

/-- Words that are only a base, as a set of letters. -/
def BB (W0 : Set S) (W1 : Set K1) (W2 : Set K2) : Set (MW (Lb S K1 K2)) := {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∀ x ∈ P.X, isB P x}

omit [Preorder S] [Preorder K2] in
theorem hat_bas {ν : K1} {P : Wd (Lb S K1 K2)} (h : Bas W0 W1 W2 P) :
    Bas W0 (W1 \ {κ | ν ≤ κ}) (Sum.inl '' W2 ∪ Sum.inr '' (W1 ×ˢ BB W0 W1 W2)) (hat ν P) := by
  refine ⟨fun x hx σ e => ?_, fun x hx e => h.p x hx (hatL_p e), fun x hx κ e => ?_, fun x hx κ e => ?_⟩
  · obtain ⟨a, b, c⟩ := h.b x hx σ (hatL_b.1 e)
    refine ⟨a, b, fun y hy l => ?_⟩
    obtain ⟨⟨τ, d⟩, r⟩ := c y hy l
    exact ⟨⟨τ, hatL_b.2 d⟩, r, fun q => q.1 b⟩
  · obtain ⟨d, q⟩ := hatL_1 e
    exact ⟨(h.l1 x hx _ d).1, (h.l1 x hx _ d).2, q⟩
  · rcases hatL_2 e with ⟨κ', d, q, rfl⟩ | ⟨κ', d, rfl⟩
    · have h' := h.l1 x hx _ d
      have hT : (P.on (low P (bs P) x) : MW (Lb S K1 K2)) ∈ BB W0 W1 W2 := ⟨h.on (Y := low P (bs P) x) fun y hy => (mem_bs.1 (low_sub hy)).1, fun y hy => (mem_bs.1 (low_sub hy)).2⟩
      refine ⟨h'.1, .inr ⟨(κ', (P.on (low P (bs P) x) : MW (Lb S K1 K2))), ⟨h'.2, hT⟩, rfl⟩,
        fun y r => r.2 ⟨h'.1, κ', d, q⟩⟩
    · have h' := h.l2 x hx _ d
      exact ⟨h'.1, .inl ⟨_, h'.2.1, rfl⟩, fun y r => h'.2.2 y r.1⟩

theorem miss1_pwo (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) {ν : K1}
    (u : ∀ (K2' : Type) [Preorder K2'] (W2' : Set K2'), W2'.PartiallyWellOrderedOn (· ≤ ·) → U (W1 \ {κ | ν ≤ κ}) W2') :
    {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ Miss1 ν P}.PartiallyWellOrderedOn MCov := by
  classical
  have hB : (BB W0 W1 W2).PartiallyWellOrderedOn (· ≤ ·) := base_pwo h0
  let W2' : Set (K2 ⊕ (K1 × MW (Lb S K1 K2))) := Sum.inl '' W2 ∪ Sum.inr '' (W1 ×ˢ BB W0 W1 W2)
  have h2' : W2'.PartiallyWellOrderedOn (· ≤ ·) := (h2.image_of_monotone_on fun _ _ _ _ h => Sum.inl_le_inl_iff.2 h).union
    ((h1.prod hB).image_of_monotone_on fun _ _ _ _ h => Sum.inr_le_inr_iff.2 h)
  have hu := mark (h1.mono Set.sdiff_subset) h2' (u _ W2' h2') h0
  refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun f hf => ?_
  have hb := fun n => (hf n).1
  obtain ⟨m, n, mn, h, hh, hm⟩ := hu.exists_lt (f := fun n => hat ν (f n)) fun n => hat_bas (hb n)
  have lb : ∀ x ∈ (f m).X, (f m).lab x ≤ (f n).lab (h x) ∧ (bigL ν ((f m).lab x) ↔ bigL ν ((f n).lab (h x))) ∧
      (bigL ν ((f m).lab x) → MCov ((f m).on (low (f m) (bs (f m)) x)) ((f n).on (low (f n) (bs (f n)) (h x)))) := fun x hx => hatL_le (hh x hx).2.1
  have hX : ∀ x ∈ (f m).X, h x ∈ (f n).X := fun x hx => (hh x hx).1
  have hs : ∀ x ∈ bs (f m), h x ∈ bs (f n) := fun x hx => mem_bs.2 ⟨hX x (mem_bs.1 hx).1, (isB_iff (lb x (mem_bs.1 hx).1).1).1 (mem_bs.1 hx).2⟩
  have hn : ∀ x ∈ nb (f m), h x ∈ nb (f n) := fun x hx => mem_nb.2 ⟨hX x (mem_nb.1 hx).1, fun b => (mem_nb.1 hx).2 ((isB_iff (lb x (mem_nb.1 hx).1).1).2 b)⟩
  have hr : ∀ x ∈ (f m).X, ∀ y ∈ (f m).X, ¬bigL ν ((f m).lab y) → (f m).r x y → (f n).r (h x) (h y) := fun x hx y hy b r =>
    (((hh x hx).2.2.2 y hy).2 ⟨r, fun q => b q.2⟩).1
  have nbig : ∀ x ∈ bs (f m), ¬bigL ν ((f m).lab x) := fun x hx ⟨κ, e, _⟩ => by
    obtain ⟨σ, e'⟩ := (mem_bs.1 hx).2
    rw [e'] at e; cases e
  have K : MC ((f m).on (bs (f m))) ((f n).on (bs (f n))) h := ⟨fun x hx => by
      have hx' := (mem_bs.1 hx).1
      exact ⟨hs x hx, (lb x hx').1, (hh x hx').2.2.1, fun y hy => ⟨((hh x hx').2.2.2 y (mem_bs.1 hy).1).1, hr x hx' y (mem_bs.1 hy).1 (nbig y hy)⟩⟩,
    fun x hx _ => (hb n).al (Finset.Subset.refl _) (hs x hx)⟩
  have G : IsW ((f m).on (nb (f m))) ((f n).on (nb (f n))) h := fun x hx => by
    have hx' := (mem_nb.1 hx).1
    refine ⟨hn x hx, (lb x hx').1, (hh x hx').2.2.1, fun y hy => ⟨((hh x hx').2.2.2 y (mem_nb.1 hy).1).1, fun r => hr x hx' y (mem_nb.1 hy).1 (fun b => ?_) r⟩⟩
    exact (hf m).2 y (mem_nb.1 hy).1 b x hx' (mem_nb.1 hx).2 r
  obtain ⟨g, g1, g2, g3⟩ := master (P := f m) (Q := f n) (A := bs (f m)) (A' := bs (f n)) (fun x hx => by
      by_cases b : isB (f m) x
      · exact .inl (mem_bs.2 ⟨hx, b⟩)
      · exact .inr (mem_nb.2 ⟨hx, b⟩)) (fun x hx => (mem_bs.1 hx).1) (fun x hx => (mem_nb.1 hx).1) (fun x hx y hy => (hb m).lt hx hy) (fun x hx y hy => (hb n).lt hx hy) ⟨h, K⟩ G
    fun y hy x hx r => by
      have hy' := (mem_nb.1 hy).1
      by_cases b : bigL ν ((f m).lab y)
      · obtain ⟨e, he⟩ := (lb y hy').2.2 b
        exact ⟨e, ctx_low (fun x hx => (hb m).lt hx hy) (fun x hx => (hb n).lt hx (hn y hy)) he hx r⟩
      · exact ⟨h, K.le hx ((hb m).al (Finset.Subset.refl _) hx), hr x (mem_bs.1 hx).1 y hy' b r⟩
  refine ⟨m, n, mn, g, g1, fun x hx a => ?_⟩
  have ha : al (f n) (h x) := by
    have := hm x hx ⟨a.1, fun p hp ap l => ⟨a.2 p hp ap l, fun q => q.1 ap⟩⟩
    exact ⟨this.1, fun p hp ap l => (this.2 p hp ap l).1⟩
  by_cases b : isB (f m) x
  · have xb := mem_bs.2 ⟨hx, b⟩
    obtain ⟨c1, c2, c3⟩ := g3 x xb ((hb m).al (Finset.Subset.refl _) xb)
    rcases al_chain c2 (hs x xb) ha.1 (c3 h (K.le xb ((hb m).al (Finset.Subset.refl _) xb))) with e | e
    · rw [e]; exact ha
    · exact al_of_r ha e
  · rw [g2 x (mem_nb.2 ⟨hx, b⟩)]; exact ha

end Miss

/-! ### 7. Bounded repetition of all kinds -/

section Bounded
variable {S K1 K2 : Type} [Preorder S] [Preorder K1] [Preorder K2] {W0 : Set S} {W1 : Set K1} {W2 : Set K2}

/-- x is a point of the chain outside the base. -/
def In (P : Wd (Lb S K1 K2)) (x : ℕ) : Prop := P.A x ∧ ¬isB P x

/-- The leaf z comes after x and has a label ≥ ν; if ν is of the first kind, then z is above x. -/
def Meets (P : Wd (Lb S K1 K2)) (x : ℕ) (ν : K1 ⊕ K2) (z : ℕ) : Prop :=
  z ∈ P.X ∧ x < z ∧ ∃ κ, P.lab z = .inr (.inr κ) ∧ ν ≤ κ ∧ ∀ κ1, ν = .inl κ1 → P.r x z

/-- Each point of the chain has a number below n. It does not fall along r, and it grows when all labels in F are met on the way. -/
def TT (F : Set (K1 ⊕ K2)) (n : ℕ) (P : Wd (Lb S K1 K2)) : Prop := ∃ t : ℕ → ℕ, ∀ x ∈ P.X, In P x → t x < n ∧
  ∀ y ∈ P.X, In P y → P.r x y → t x ≤ t y ∧ ((∀ ν ∈ F, ∃ z, Meets P x ν z ∧ z < y) → t x < t y)

omit [Preorder S] in
theorem TT.on {F : Set (K1 ⊕ K2)} {n : ℕ} {P : Wd (Lb S K1 K2)} (h : TT F n P) {Y : Finset ℕ} (hY : Y ⊆ P.X) : TT F n (P.on Y) := by
  obtain ⟨t, h⟩ := h
  refine ⟨t, fun x hx a => ⟨(h x (hY hx) a).1, fun y hy b r => ?_⟩⟩
  have := (h x (hY hx) a).2 y (hY hy) b r
  exact ⟨this.1, fun q => this.2 fun ν hν => (q ν hν).imp fun z hz => ⟨⟨hY hz.1.1, hz.1.2⟩, hz.2⟩⟩

def V (W1 : Set K1) (W2 : Set K2) (F : Set (K1 ⊕ K2)) (n : ℕ) : Prop := ∀ (S : Type) [Preorder S] (W0 : Set S), W0.PartiallyWellOrderedOn (· ≤ ·) →
  {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ TT F n P}.PartiallyWellOrderedOn WCov

/-- A label is missing. -/
def Miss (ν : K1 ⊕ K2) (P : Wd (Lb S K1 K2)) : Prop :=
  match ν with
  | .inl ν => Miss1 ν P
  | .inr ν => ∀ z ∈ P.X, ∀ κ, P.lab z = .inr (.inr (.inr κ)) → ¬ν ≤ κ

omit [Preorder S] in
theorem Miss.on {ν : K1 ⊕ K2} {P : Wd (Lb S K1 K2)} (h : Miss ν P) {Y : Finset ℕ} (hY : Y ⊆ P.X) : Miss ν (P.on Y) := by
  rcases ν with ν | ν
  · exact fun z hz b y hy => h z (hY hz) b y (hY hy)
  · exact fun z hz => h z (hY hz)

/-- What is known by induction: the statement for fewer labels. -/
def IH (W1 : Set K1) (W2 : Set K2) : Prop := (∀ ν ∈ W1, ∀ (K2' : Type) [Preorder K2'] (W2' : Set K2'), W2'.PartiallyWellOrderedOn (· ≤ ·) → U (W1 \ {κ | ν ≤ κ}) W2') ∧
  ∀ ν ∈ W2, U W1 (W2 \ {κ | ν ≤ κ})

theorem miss_pwo (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) (ih : IH W1 W2)
    {ν : K1 ⊕ K2} (hν : ν ∈ Sum.inl '' W1 ∪ Sum.inr '' W2) : {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ Miss ν P}.PartiallyWellOrderedOn MCov := by
  rcases hν with ⟨ν, hν, rfl⟩ | ⟨ν, hν, rfl⟩
  · exact miss1_pwo h0 h1 h2 (ih.1 ν hν)
  · refine (mark h1 (h2.mono Set.sdiff_subset) (ih.2 ν hν) h0).mono fun P ⟨h, q⟩ => ⟨h.b, h.p, h.l1, fun x hx κ e => ?_⟩
    have := h.l2 x hx κ e
    exact ⟨this.1, ⟨this.2.1, q x hx κ e⟩, this.2.2⟩

/-- Words with a base and at most one more point, which is on the chain. -/
def One (W0 : Set S) (W1 : Set K1) (W2 : Set K2) : Set (Wd (Lb S K1 K2)) :=
  {P | Bas W0 W1 W2 P ∧ ∃ z, Last P z ∧ P.A z ∧ ¬isB P z ∧ (∀ y ∈ P.X, P.r y z → isB P y) ∧ P.on (P.X.erase z) ∈ BB W0 W1 W2}

/-- The words that can stand before the first moment at which all labels in F are met. -/
def Pre (W0 : Set S) (W1 : Set K1) (W2 : Set K2) (F : Set (K1 ⊕ K2)) : Set (Wd (Lb S K1 K2)) :=
  ({P | Bas W0 W1 W2 P ∧ ∀ x ∈ P.X, isB P x} ∪ One W0 W1 W2) ∪ ⋃ ν ∈ F, {P | Bas W0 W1 W2 P ∧ Miss ν P}

theorem pre_pwo (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) (ih : IH W1 W2)
    {F : Set (K1 ⊕ K2)} (hF : F.Finite) (hF' : F ⊆ Sum.inl '' W1 ∪ Sum.inr '' W2) : (Pre W0 W1 W2 F).PartiallyWellOrderedOn MCov := by
  refine ((base_pwo h0).union (case_base h0 h1 h2 ?_)).union ?_
  · refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun f hf => ?_
    obtain ⟨m, n, mn, r⟩ := (base_pwo (K1 := K1) (K2 := K2) (W1 := W1) (W2 := W2) h0).exists_lt (f := f) hf
    exact ⟨m, n, mn, r.w⟩
  · induction F, hF using Set.Finite.induction_on with
    | empty => simp
    | @insert a s _ _ ih' =>
      rw [Set.biUnion_insert]
      exact (miss_pwo h0 h1 h2 ih (hF' (Set.mem_insert _ _))).union (ih' ((Set.subset_insert _ _).trans hF'))

/-- A tree: all other points of the chain outside the base are above the first one. -/
def Tree (P : Wd (Lb S K1 K2)) (o : ℕ) : Prop := o ∈ P.X ∧ In P o ∧ (∀ x ∈ nb P, o ≤ x) ∧ ∀ x ∈ nb P, P.A x → x ≠ o → P.r o x

omit [Preorder S] in
theorem pre_mem {F : Set (K1 ⊕ K2)} {P : Wd (Lb S K1 K2)} (h : Bas W0 W1 W2 P) {o : ℕ} (T : Tree P o) {A : Finset ℕ} (hA : A ⊆ P.X)
    (q : ∀ x ∈ A, x ∈ nb P → x ≠ o → ∃ ν ∈ F, ∀ z, Meets P o ν z → x < z) : P.on A ∈ Pre W0 W1 W2 F := by
  classical
  obtain ⟨T1, T2, T3, T4⟩ := T
  have on := (mem_nb.2 ⟨T1, T2.2⟩ : o ∈ nb P)
  by_cases c : ∃ x ∈ A, x ∈ nb P ∧ x ≠ o
  · obtain ⟨x0, a, b, d⟩ := c
    have ne : A.Nonempty := ⟨x0, a⟩
    let a0 := A.max' ne
    have a0A : a0 ∈ A := Finset.max'_mem _ _
    have a0m : ∀ x ∈ A, x ≤ a0 := fun x hx => Finset.le_max' _ x hx
    have xo : o < x0 := lt_of_le_of_ne (T3 x0 b) (Ne.symm d)
    have a0n : a0 ∈ nb P := by
      refine mem_nb.2 ⟨hA a0A, fun b' => ?_⟩
      exact absurd (h.lt (mem_bs.2 ⟨hA a0A, b'⟩) b) (a0m x0 a).not_gt
    obtain ⟨ν, hν, hm⟩ := q a0 a0A a0n (by have := a0m x0 a; omega)
    refine .inr (Set.mem_biUnion hν ⟨h.on hA, ?_⟩)
    rcases ν with ν | ν
    · rintro z hz ⟨κ, e, l⟩ y hy ny r
      have rz : P.r o z := by
        by_cases yo : y = o
        · rwa [yo] at r
        · exact P.tr (T4 y (mem_nb.2 ⟨hA hy, ny⟩) (P.ra r) yo) r
      exact absurd (hm z ⟨hA hz, P.lt rz, _, e, Sum.inl_le_inl_iff.2 l, fun _ _ => rz⟩) (a0m z hz).not_gt
    · intro z hz κ e l
      have nz : z ∈ nb P := mem_nb.2 ⟨hA hz, fun ⟨σ, e'⟩ => by rw [show P.lab z = _ from e] at e'; cases e'⟩
      have zo : z ≠ o := fun e' => (h.l2 z (hA hz) κ e).1 (e' ▸ T2.1)
      exact absurd (hm z ⟨hA hz, lt_of_le_of_ne (T3 z nz) (Ne.symm zo), _, e, Sum.inr_le_inr_iff.2 l, fun _ e' => by cases e'⟩) (a0m z hz).not_gt
  · push Not at c
    refine .inl ?_
    have bb : ∀ x ∈ A, x ≠ o → isB P x := fun x hx n => by
      by_contra b; exact n (c x hx (mem_nb.2 ⟨hA hx, b⟩))
    by_cases oA : o ∈ A
    · have mx : ∀ x ∈ A, x ≤ o := fun x hx => by
        by_cases e : x = o
        · exact e.le
        · exact (h.lt (mem_bs.2 ⟨hA hx, bb x hx e⟩) on).le
      refine .inr ⟨h.on hA, o, ⟨oA, mx⟩, T2.1, T2.2, fun y hy r => bb y hy fun e => ?_, (h.on hA).on (Finset.erase_subset _ _), fun x hx => ?_⟩
      · rw [e] at r; exact absurd (P.lt r) (lt_irrefl _)
      · exact bb x (Finset.mem_erase.1 hx).2 (Finset.mem_erase.1 hx).1
    · exact .inl ⟨h.on hA, fun x hx => bb x hx fun e => oA (e ▸ hx)⟩

/-- **Trees**: first the part before all labels are met, then a part with a smaller bound on a new base. -/
theorem tree_pwo (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) (ih : IH W1 W2)
    {F : Set (K1 ⊕ K2)} (hF : F.Finite) (hF' : F ⊆ Sum.inl '' W1 ∪ Sum.inr '' W2) {n : ℕ} (v : V W1 W2 F n) :
    {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ TT F (n + 1) P ∧ ∃ o, Tree P o}.PartiallyWellOrderedOn WCov := by
  classical
  have pp := pre_pwo (W0 := W0) h0 h1 h2 ih hF hF'
  have hT' : @Set.PartiallyWellOrderedOn (MW (Lb S K1 K2)) (Pre W0 W1 W2 F) (· ≤ ·) := pp
  have hG : @Set.PartiallyWellOrderedOn (Wd (Lb (MW (Lb S K1 K2)) K1 K2)) {P | Bas (Pre W0 W1 W2 F) W1 W2 P ∧ TT F n P} (· ≤ ·) := v (MW (Lb S K1 K2)) (Pre W0 W1 W2 F) hT'
  refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun f hf => ?_
  choose hb ht o ho using hf
  let B : ℕ → Finset ℕ := fun n => (f n).X.filter fun x => x ∈ nb (f n) ∧ x ≠ o n ∧ ∀ ν ∈ F, ∃ z, Meets (f n) (o n) ν z ∧ z ≤ x
  let A : ℕ → Finset ℕ := fun n => (f n).X \ B n
  have mB : ∀ {n x}, x ∈ B n ↔ x ∈ (f n).X ∧ x ∈ nb (f n) ∧ x ≠ o n ∧ ∀ ν ∈ F, ∃ z, Meets (f n) (o n) ν z ∧ z ≤ x := Finset.mem_filter
  have mA : ∀ {n x}, x ∈ A n ↔ x ∈ (f n).X ∧ x ∉ B n := Finset.mem_sdiff
  have q : ∀ n, ∀ x ∈ A n, x ∈ nb (f n) → x ≠ o n → ∃ ν ∈ F, ∀ z, Meets (f n) (o n) ν z → x < z := fun n x hx b c => by
    by_contra d
    push Not at d
    exact (mA.1 hx).2 (mB.2 ⟨(mA.1 hx).1, b, c, d⟩)
  have on : ∀ n, o n ∈ nb (f n) := fun n => mem_nb.2 ⟨(ho n).1, (ho n).2.1.2⟩
  have ob : ∀ n, ∀ x ∈ B n, o n < x := fun n x hx => lt_of_le_of_ne ((ho n).2.2.1 x (mB.1 hx).2.1) (Ne.symm (mB.1 hx).2.2.1)
  have ab : ∀ n, ∀ x ∈ A n, ∀ w ∈ B n, x < w := fun n x hx w hw => by
    by_cases b : x ∈ nb (f n)
    · by_cases c : x = o n
      · rw [c]; exact ob n w hw
      · obtain ⟨ν, hν, h⟩ := q n x hx b c
        obtain ⟨z, hz, l⟩ := (mB.1 hw).2.2.2 ν hν
        exact (h z hz).trans_le l
    · refine (hb n).lt (mem_bs.2 ⟨(mA.1 hx).1, ?_⟩) (mB.1 hw).2.1
      by_contra c; exact b (mem_nb.2 ⟨(mA.1 hx).1, c⟩)
  have nB : ∀ n, ∀ w ∈ B n, ¬isB (f n) w := fun n w hw => (mem_nb.1 (mB.1 hw).2.1).2
  have pA : ∀ n (Y : Finset ℕ), Y ⊆ A n → (f n).on Y ∈ Pre W0 W1 W2 F := fun n Y hY =>
    pre_mem (hb n) (ho n) (hY.trans Finset.sdiff_subset) fun x hx => q n x (hY hx)
  have dis : ∀ n, ∀ w ∈ B n, w ∉ A n := fun n w hw h => (mA.1 h).2 hw
  have tG : ∀ k, TT F n (reb (f k) (A k) (B k)) := fun k => by
    obtain ⟨t, ht⟩ := ht k
    have io := ho k
    have key : ∀ x ∈ (reb (f k) (A k) (B k)).X, In (reb (f k) (A k) (B k)) x → x ∈ B k ∧ In (f k) x ∧ t (o k) < t x := fun x hx ⟨a, b⟩ => by
      rcases mem_reb.1 hx with c | c
      · exact absurd ⟨_, reb_lab c.1⟩ b
      · have ix : In (f k) x := ⟨a, nB k x c⟩
        refine ⟨c, ix, ((ht _ io.1 io.2.1).2 x (mB.1 c).1 ix (io.2.2.2 x (mB.1 c).2.1 a (mB.1 c).2.2.1)).2 fun ν hν => ?_⟩
        obtain ⟨z, hz, l⟩ := (mB.1 c).2.2.2 ν hν
        refine ⟨z, hz, lt_of_le_of_ne l fun e => ?_⟩
        obtain ⟨z1, _, κ, e', _⟩ := hz
        rcases κ with κ | κ
        · exact ((hb k).l1 z z1 κ e').1 (e ▸ a)
        · exact ((hb k).l2 z z1 κ e').1 (e ▸ a)
    refine ⟨fun x => t x - (t (o k) + 1), fun x hx ix => ?_⟩
    obtain ⟨x1, x2, x3⟩ := key x hx ix
    have hx' := ht x (mB.1 x1).1 x2
    refine ⟨show t x - (t (o k) + 1) < n by omega, fun y hy iy r => ?_⟩
    obtain ⟨y1, y2, y3⟩ := key y hy iy
    have hy' := hx'.2 y (mB.1 y1).1 y2 r
    refine ⟨show t x - (t (o k) + 1) ≤ t y - (t (o k) + 1) by omega, fun h => show t x - (t (o k) + 1) < t y - (t (o k) + 1) from ?_⟩
    have := hy'.2 fun ν hν => by
      obtain ⟨z, ⟨z1, z2, κ, e, z3, z4⟩, l⟩ := h ν hν
      have zB : z ∈ B k := by
        rcases mem_reb.1 z1 with c | c
        · rw [reb_lab c.1] at e; cases e
        · exact c
      obtain ⟨t', e1, e2⟩ := reb_lab' (B := B k) (dis k z zB) (nB k z zB)
      rw [e2] at e
      exact ⟨z, ⟨(mB.1 zB).1, z2, κ, by rw [e1, Sum.inr.inj e], z3, z4⟩, l⟩
    omega
  obtain ⟨m, k, mk, c, h, hh⟩ := (hT'.prod hG).exists_lt (f := fun n => ((f n).on (A n), reb (f n) (A n) (B n)))
    fun k => ⟨pA k _ (Finset.Subset.refl _), reb_bas (hb k) (fun x hx => (mB.1 hx).1) (ab k) (nB k) fun x _ _ => pA k _ (Finset.filter_subset _ _), tG k⟩
  obtain ⟨hB, hc⟩ := reb_cov (ab m) (ab k) (nB m) (nB k) hh
  have c : MCov ((f m).on (A m)) ((f k).on (A k)) := c
  obtain ⟨g, g1, _⟩ := master (P := f m) (Q := f k) (A := A m) (A' := A k) (fun x hx => by
      by_cases b : x ∈ B m
      · exact .inr b
      · exact .inl (mA.2 ⟨hx, b⟩)) (fun x hx => (mA.1 hx).1) (fun x hx => (mB.1 hx).1) (ab m) (ab k) c hB
    fun w hw x hx r => hc w (.inr hw) x hx (al_of_later (fun p hp => ab m p hp w hw) r) hw r
  exact ⟨m, k, mk, g, g1⟩

/-- **Two parts on one base** with no relation between them. The second part may use a beginning of the base only. -/
theorem join_base {P Q : Wd (Lb S K1 K2)} (hP : Bas W0 W1 W2 P) (hQ : Bas W0 W1 W2 Q) {Y R w Y' R' w' : Finset ℕ} (hn : ∀ x, x ∈ nb P ↔ x ∈ Y ∨ x ∈ R)
    (hn' : ∀ x, x ∈ nb Q ↔ x ∈ Y' ∨ x ∈ R') (l : ∀ y ∈ Y, ∀ z ∈ R, y < z) (l' : ∀ y ∈ Y', ∀ z ∈ R', y < z) (nr : ∀ y ∈ Y, ∀ z ∈ R, ¬P.r y z)
    (hw : ∀ x ∈ bs P, ∀ z ∈ R, P.r x z → le (bs P) x ⊆ w) (hws : w ⊆ bs P) (hw' : w' ⊆ bs Q)
    (a : WCov (P.on (bs P ∪ Y)) (Q.on (bs Q ∪ Y'))) (b : WCov (P.on (w ∪ R)) (Q.on (w' ∪ R'))) : WCov P Q := by
  classical
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have a1 : ∀ x ∈ bs P, a x ∈ bs Q := fun x hx => by
    have h := ha x (Finset.mem_union_left _ hx)
    have i := (isB_iff h.2.1).1 (mem_bs.1 hx).2
    rcases Finset.mem_union.1 h.1 with c | c
    · exact c
    · exact absurd i (mem_nb.1 ((hn' _).2 (.inl c))).2
  have a2 : ∀ x ∈ Y, a x ∈ Y' := fun x hx => by
    have h := ha x (Finset.mem_union_right _ hx)
    rcases Finset.mem_union.1 h.1 with c | c
    · exact absurd ((isB_iff h.2.1).2 (mem_bs.1 c).2) (mem_nb.1 ((hn _).2 (.inl hx))).2
    · exact c
  have b1 : ∀ x ∈ w, b x ∈ bs Q := fun x hx => by
    have h := hb x (Finset.mem_union_left _ hx)
    have i := (isB_iff h.2.1).1 (mem_bs.1 (hws hx)).2
    rcases Finset.mem_union.1 h.1 with c | c
    · exact hw' c
    · exact absurd i (mem_nb.1 ((hn' _).2 (.inr c))).2
  have b2 : ∀ x ∈ R, b x ∈ R' := fun x hx => by
    have h := hb x (Finset.mem_union_right _ hx)
    rcases Finset.mem_union.1 h.1 with c | c
    · exact absurd ((isB_iff h.2.1).2 (mem_bs.1 (hw' c)).2) (mem_nb.1 ((hn _).2 (.inr hx))).2
    · exact c
  have K : MC (P.on (bs P)) (Q.on (bs Q)) a := ⟨fun x hx => by
      have h := ha x (Finset.mem_union_left _ hx)
      exact ⟨a1 x hx, h.2.1, h.2.2.1, fun y hy => h.2.2.2 y (Finset.mem_union_left _ hy)⟩, fun x hx _ => hQ.al (Finset.Subset.refl _) (a1 x hx)⟩
  have dis : ∀ x ∈ R, x ∉ Y := fun x hx hy => absurd (l x hy x hx) (lt_irrefl _)
  have G : IsW (P.on (nb P)) (Q.on (nb Q)) fun x => if x ∈ Y then a x else b x := fun x hx => by
    by_cases c : x ∈ Y
    · have h := ha x (Finset.mem_union_right _ c)
      simp only [c, if_true]
      refine ⟨(hn' _).2 (.inl (a2 x c)), h.2.1, h.2.2.1, fun y hy => ?_⟩
      by_cases d : y ∈ Y
      · simp only [d, if_true]; exact h.2.2.2 y (Finset.mem_union_right _ d)
      · have d' := ((hn y).1 hy).resolve_left d
        simp only [d, if_false]
        exact ⟨fun _ => l' _ (a2 x c) _ (b2 y d'), fun r => absurd r (nr x c y d')⟩
    · have c' := ((hn x).1 hx).resolve_left c
      have h := hb x (Finset.mem_union_right _ c')
      simp only [c, if_false]
      refine ⟨(hn' _).2 (.inr (b2 x c')), h.2.1, h.2.2.1, fun y hy => ?_⟩
      by_cases d : y ∈ Y
      · have := l y d x c'
        exact ⟨fun l => absurd l this.not_gt, fun r => absurd (P.lt r) this.not_gt⟩
      · simp only [d, if_false]; exact h.2.2.2 y (Finset.mem_union_right _ (((hn y).1 hy).resolve_left d))
  obtain ⟨g, g1, _⟩ := master (P := P) (Q := Q) (A := bs P) (A' := bs Q) (fun x hx => by
      by_cases b : isB P x
      · exact .inl (mem_bs.2 ⟨hx, b⟩)
      · exact .inr (mem_nb.2 ⟨hx, b⟩)) (fun x hx => (mem_bs.1 hx).1) (fun x hx => (mem_nb.1 hx).1) (fun x hx y hy => hP.lt hx hy) (fun x hx y hy => hQ.lt hx hy) ⟨a, K⟩ G
    fun y hy x hx r => by
      by_cases d : y ∈ Y
      · simp only [d, if_true]
        exact ⟨a, K.le hx (hP.al (Finset.Subset.refl _) hx), ((ha x (Finset.mem_union_left _ hx)).2.2.2 y (Finset.mem_union_right _ d)).2 r⟩
      · have d' := ((hn y).1 hy).resolve_left d
        simp only [d, if_false]
        have sub := hw x hx y d' r
        refine ⟨b, ⟨fun u hu => ?_, fun u hu _ => hQ.al (Finset.Subset.refl _) (b1 u (sub hu))⟩, ((hb x (Finset.mem_union_left _ (sub (mem_le.2 ⟨hx, le_rfl⟩)))).2.2.2 y (Finset.mem_union_right _ d')).2 r⟩
        have h := hb u (Finset.mem_union_left _ (sub hu))
        exact ⟨b1 u (sub hu), h.2.1, h.2.2.1, fun v hv => h.2.2.2 v (Finset.mem_union_left _ (sub hv))⟩
  exact ⟨g, g1⟩

end Bounded

/-! ### 8. The induction -/

section Induction
variable {S K1 K2 : Type} [Preorder S] [Preorder K1] [Preorder K2] {W0 : Set S} {W1 : Set K1} {W2 : Set K2}

theorem empty_cov_id {L : Type} [LE L] {P Q : Wd L} {Z : Finset ℕ} (h : Z = ∅) : IsW (P.on Z) Q id :=
  fun x hx => absurd (h ▸ hx : x ∈ (∅ : Finset ℕ)) (Finset.notMem_empty x)

theorem lower {L : Type} [Preorder L] {T : Set (Wd L)} (h : T.PartiallyWellOrderedOn MCov) : T.PartiallyWellOrderedOn WCov :=
  Set.partiallyWellOrderedOn_iff_exists_lt.2 fun f hf => by
    obtain ⟨m, n, mn, r⟩ := h.exists_lt (f := f) hf
    exact ⟨m, n, mn, r.w⟩

/-- From trees to all words of a class. -/
theorem main_step (h0 : W0.PartiallyWellOrderedOn (· ≤ ·)) (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·))
    {𝒞 𝒯 : Set (Wd (Lb S K1 K2))} (cl : ∀ P ∈ 𝒞, ∀ Y ⊆ P.X, P.on Y ∈ 𝒞) (cb : ∀ P ∈ 𝒞, Bas W0 W1 W2 P) (t : 𝒯.PartiallyWellOrderedOn WCov)
    (tr : ∀ P ∈ 𝒞, ∀ o, Tree P o → P ∈ 𝒯) : 𝒞.PartiallyWellOrderedOn WCov := by
  classical
  by_contra bad
  obtain ⟨f, f1, f2, f3⟩ := min_bad (α := Wd (Lb S K1 K2)) WCov (fun P => P.X.card) _ bad
  have bp : {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∀ x ∈ P.X, isB P x}.PartiallyWellOrderedOn MCov := base_pwo h0
  have tl := (lower (case_leaf bp (all_pwo h0 h1 h2))).union t
  have D : {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∃ Y R : Finset ℕ, (∀ x, x ∈ nb P ↔ x ∈ Y ∨ x ∈ R) ∧ (∀ y ∈ Y, ∀ z ∈ R, y < z) ∧ (∀ y ∈ Y, ∀ z ∈ R, ¬P.r y z) ∧
      P.on (bs P ∪ Y) ∈ {P : Wd (Lb S K1 K2) | ∃ z, Last P z ∧ ¬P.A z ∧ P.lab z ∈ All W0 W1 W2 ∧ ∀ Y ⊆ P.X, z ∉ Y → (∀ x ∈ Y, al (P.on Y) x → al P x) →
        P.on Y ∈ {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∀ x ∈ P.X, isB P x}} ∪ 𝒯 ∧
      P.on (bs P ∪ R) ∈ {y | y ∈ 𝒞 ∧ ∃ n, WCov y (f n) ∧ y.X.card < (f n).X.card}}.PartiallyWellOrderedOn WCov := by
    refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun g hg => ?_
    choose hb Y R g1 g2 g3 g4 g5 using hg
    have tl' : @Set.PartiallyWellOrderedOn (Wd (Lb S K1 K2)) _ (· ≤ ·) := tl
    have f3' : @Set.PartiallyWellOrderedOn (Wd (Lb S K1 K2)) _ (· ≤ ·) := f3
    obtain ⟨m, n, mn, a, b⟩ := (tl'.prod f3').exists_lt (f := fun n => ((g n).on (bs (g n) ∪ Y n), (g n).on (bs (g n) ∪ R n))) fun n => ⟨g4 n, g5 n⟩
    exact ⟨m, n, mn, join_base (hb m) (hb n) (g1 m) (g1 n) (g2 m) (g2 n) (g3 m) (fun _ _ _ _ _ => Finset.filter_subset _ _) (Finset.Subset.refl _) (Finset.Subset.refl _) a b⟩
  obtain ⟨m, n, mn, r⟩ := ((lower bp).union D).exists_lt (f := f) fun n => by
    have hb := cb _ (f1 n)
    by_cases b : ∀ x ∈ (f n).X, isB (f n) x
    · exact .inl ⟨hb, b⟩
    push Not at b
    obtain ⟨x0, hx0, nx0⟩ := b
    have ne : (nb (f n)).Nonempty := ⟨x0, mem_nb.2 ⟨hx0, nx0⟩⟩
    obtain ⟨o, on, om⟩ : ∃ o ∈ nb (f n), ∀ x ∈ nb (f n), o ≤ x := ⟨_, Finset.min'_mem _ ne, fun x hx => Finset.min'_le _ x hx⟩
    have oX := (mem_nb.1 on).1
    have sb : bs (f n) ⊆ (f n).X := fun x hx => (mem_bs.1 hx).1
    have sn : nb (f n) ⊆ (f n).X := fun x hx => (mem_nb.1 hx).1
    have small : ∀ R ⊆ nb (f n), o ∉ R → (f n).on (bs (f n) ∪ R) ∈ {y | y ∈ 𝒞 ∧ ∃ n, WCov y (f n) ∧ y.X.card < (f n).X.card} := fun R hR no => by
      have sub : bs (f n) ∪ R ⊆ (f n).X := Finset.union_subset sb (hR.trans sn)
      refine ⟨cl _ (f1 n) _ sub, n, wcov_on _ sub, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun e => ?_⟩)⟩
      have e : bs (f n) ∪ R = (f n).X := e
      rcases Finset.mem_union.1 (e ▸ oX : o ∈ bs (f n) ∪ R) with c | c
      · exact (mem_nb.1 on).2 (mem_bs.1 c).2
      · exact no c
    refine .inr ⟨hb, ?_⟩
    by_cases a : (f n).A o
    swap
    · refine ⟨{o}, (nb (f n)).erase o, fun x => ?_, fun y hy z hz => ?_, fun y hy z _ r => ?_, .inl ⟨o, ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), fun x hx => ?_⟩, a, hb.lab oX, fun Y hY no _ => ⟨hb.on (hY.trans ?_), fun x hx => ?_⟩⟩,
        small _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _)⟩
      · rw [Finset.mem_singleton, Finset.mem_erase]
        by_cases e : x = o
        · simp [e, on]
        · simp [e]
      · rw [Finset.mem_singleton.1 hy]
        exact lt_of_le_of_ne (om z (Finset.mem_erase.1 hz).2) (Ne.symm (Finset.mem_erase.1 hz).1)
      · rw [Finset.mem_singleton.1 hy] at r; exact a ((f n).ra r)
      · rcases Finset.mem_union.1 hx with c | c
        · exact (hb.lt c on).le
        · exact (Finset.mem_singleton.1 c).le
      · exact Finset.union_subset sb (Finset.singleton_subset_iff.2 oX)
      · rcases Finset.mem_union.1 (hY hx) with c | c
        · exact (mem_bs.1 c).2
        · exact absurd (Finset.mem_singleton.1 c ▸ hx) no
    let R := (nb (f n)).filter fun x => ∃ e ∈ nb (f n), (f n).A e ∧ e ≠ o ∧ ¬(f n).r o e ∧ e ≤ x
    let Y := nb (f n) \ R
    have mR : ∀ {x}, x ∈ R ↔ x ∈ nb (f n) ∧ ∃ e ∈ nb (f n), (f n).A e ∧ e ≠ o ∧ ¬(f n).r o e ∧ e ≤ x := Finset.mem_filter
    have mY : ∀ {x}, x ∈ Y ↔ x ∈ nb (f n) ∧ x ∉ R := Finset.mem_sdiff
    have oR : o ∉ R := fun h => by
      obtain ⟨_, e, e1, _, e3, _, e5⟩ := mR.1 h
      have := om e e1; omega
    have yr : ∀ y ∈ Y, ∀ z ∈ R, y < z := fun y hy z hz => by
      obtain ⟨_, e, e1, e2, e3, e4, e5⟩ := mR.1 hz
      by_contra l
      exact (mY.1 hy).2 (mR.2 ⟨(mY.1 hy).1, e, e1, e2, e3, e4, e5.trans (not_lt.1 l)⟩)
    have sub : bs (f n) ∪ Y ⊆ (f n).X := Finset.union_subset sb (Finset.sdiff_subset.trans sn)
    refine ⟨Y, R, fun x => ?_, yr, fun y hy z hz r => ?_, .inr (tr _ (cl _ (f1 n) _ sub) o ⟨Finset.mem_union_right _ (mY.2 ⟨on, oR⟩), ⟨a, (mem_nb.1 on).2⟩, fun x hx => ?_, fun x hx ax xo => ?_⟩),
      small R (Finset.filter_subset _ _) oR⟩
    · rw [mY]
      by_cases c : x ∈ R
      · exact iff_of_true (mR.1 c).1 (.inr c)
      · simp [c]
    · obtain ⟨_, e, e1, e2, e3, e4, e5⟩ := mR.1 hz
      have ye : y < e := yr y hy e (mR.2 ⟨e1, e, e1, e2, e3, e4, le_rfl⟩)
      have re : (f n).r y e := by
        rcases e5.lt_or_eq with l | rfl
        · exact (f n).cv ye l e2 r
        · exact r
      by_cases yo : y = o
      · exact e4 (yo ▸ re)
      · refine e4 ((f n).tr ?_ re)
        by_contra c
        exact (mY.1 hy).2 (mR.2 ⟨(mY.1 hy).1, y, (mY.1 hy).1, (f n).ra r, yo, c, le_rfl⟩)
    · obtain ⟨x1, x2⟩ := mem_nb.1 hx
      exact om x (mem_nb.2 ⟨sub x1, x2⟩)
    · obtain ⟨x1, x2⟩ := mem_nb.1 hx
      have xn : x ∈ nb (f n) := mem_nb.2 ⟨sub x1, x2⟩
      have xY : x ∈ Y := (Finset.mem_union.1 x1).resolve_left fun c => x2 (mem_bs.1 c).2
      by_contra c
      exact (mY.1 xY).2 (mR.2 ⟨xn, x, xn, ax, xo, c, le_rfl⟩)
  exact f2 m n mn r

/-- **Bounded repetition.** -/
theorem v_all (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) (ih : IH W1 W2)
    {F : Set (K1 ⊕ K2)} (hF : F.Finite) (hF' : F ⊆ Sum.inl '' W1 ∪ Sum.inr '' W2) (n : ℕ) : V W1 W2 F n := by
  induction n with
  | zero =>
    intro S _ W0 h0
    refine main_step h0 h1 h2 (𝒯 := ∅) (fun P hP Y hY => ⟨hP.1.on hY, hP.2.on hY⟩) (fun P hP => hP.1) (by simp) fun P hP o T => ?_
    obtain ⟨t, ht⟩ := hP.2
    exact absurd (ht o T.1 T.2.1).1 (Nat.not_lt_zero _)
  | succ n v =>
    intro S _ W0 h0
    exact main_step h0 h1 h2 (fun P hP Y hY => ⟨hP.1.on hY, hP.2.on hY⟩) (fun P hP => hP.1) (tree_pwo h0 h1 h2 ih hF hF' v) fun P hP o T => ⟨hP.1, hP.2, o, T⟩

/-- x is the end of a chain with n steps, and on each step all labels in F are met. -/
inductive Cb (P : Wd (Lb S K1 K2)) (F : Set (K1 ⊕ K2)) : ℕ → ℕ → Prop
  | zero {x} : x ∈ P.X → In P x → Cb P F 0 x
  | succ {n x x'} : Cb P F n x → x' ∈ P.X → In P x' → P.r x x' → (∀ ν ∈ F, ∃ z, Meets P x ν z ∧ z < x') → Cb P F (n + 1) x'

omit [Preorder S] in
theorem Cb.mem {P : Wd (Lb S K1 K2)} {F : Set (K1 ⊕ K2)} {n x : ℕ} (h : Cb P F n x) : x ∈ P.X ∧ In P x := by
  cases h with
  | zero a b => exact ⟨a, b⟩
  | succ _ a b => exact ⟨a, b⟩

omit [Preorder S] in
theorem Cb.up {P : Wd (Lb S K1 K2)} {F : Set (K1 ⊕ K2)} {n x z : ℕ} (h : Cb P F n x) (hz : z ∈ P.X) (a : In P z) (r : P.r x z) : Cb P F n z := by
  cases h with
  | zero _ _ => exact .zero hz a
  | succ h _ _ r' q => exact .succ h hz a (P.tr r' r) fun ν hν => (q ν hν).imp fun _ h => ⟨h.1, h.2.trans (P.lt r)⟩

omit [Preorder S] in
theorem tt_of_not {P : Wd (Lb S K1 K2)} {F : Set (K1 ⊕ K2)} {N : ℕ} (h : ∀ x, ¬Cb P F N x) : TT F N P := by
  classical
  refine ⟨fun x => Nat.findGreatest (fun n => Cb P F n x) N, fun x hx a => ?_⟩
  have sp : ∀ z ∈ P.X, In P z → Cb P F (Nat.findGreatest (fun n => Cb P F n z) N) z := fun z hz b =>
    Nat.findGreatest_spec (P := fun n => Cb P F n z) (Nat.zero_le N) (.zero hz b)
  have lt : ∀ z ∈ P.X, In P z → Nat.findGreatest (fun n => Cb P F n z) N < N := fun z hz b =>
    lt_of_le_of_ne (Nat.findGreatest_le _) fun e => h z (by have := sp z hz b; rwa [e] at this)
  refine ⟨lt x hx a, fun y hy b r => ⟨Nat.le_findGreatest (lt x hx a).le ((sp x hx a).up hy b r), fun q => ?_⟩⟩
  exact Nat.lt_of_succ_le (Nat.le_findGreatest (P := fun n => Cb P F n y) (lt x hx a) (.succ (sp x hx a) hy b r q))

omit [Preorder S] [Preorder K1] [Preorder K2] in
theorem Bas.cases {P : Wd (Lb S K1 K2)} (h : Bas W0 W1 W2 P) {x : ℕ} (hx : x ∈ nb P) :
    (P.lab x = .inr (.inl ()) ∧ P.A x) ∨ ∃ κ, P.lab x = .inr (.inr κ) ∧ ¬P.A x := by
  obtain ⟨hx, n⟩ := mem_nb.1 hx
  rcases e : P.lab x with σ | ⟨⟨⟩⟩ | κ | κ
  · exact absurd ⟨σ, e⟩ n
  · exact .inl ⟨rfl, h.p x hx e⟩
  · exact .inr ⟨_, rfl, (h.l1 x hx κ e).1⟩
  · exact .inr ⟨_, rfl, (h.l2 x hx κ e).1⟩

/-- **A long repetition covers everything that has only labels from F.** Each image is a point of the chain, or a leaf above one, or a leaf of the second kind. -/
theorem cov_of_cb {P Q : Wd (Lb S K1 K2)} (hP : Bas W0 W1 W2 P) (hQ : Bas W0 W1 W2 Q) {F : Set (K1 ⊕ K2)} (hF : ∀ x ∈ P.X, ∀ κ, P.lab x = .inr (.inr κ) → κ ∈ F) :
    ∀ (n : ℕ) {x : ℕ}, Cb Q F n x → ∀ Z ⊆ nb P, Z.card ≤ n → ∃ f, IsW (P.on Z) Q f ∧
      ∀ v ∈ Z, f v ∈ nb Q ∧ f v < x ∧ (P.A v → Q.r (f v) x) ∧ ∀ κ, P.lab v = .inr (.inr (.inl κ)) → ∃ y ∈ Q.X, In Q y ∧ Q.r y (f v) := by
  classical
  intro n
  induction n with
  | zero =>
    intro x _ Z _ hZ
    rw [Nat.le_zero, Finset.card_eq_zero] at hZ
    exact ⟨id, empty_cov_id hZ, fun v hv => absurd (hZ ▸ hv) (Finset.notMem_empty v)⟩
  | succ n ih =>
    intro x' h Z hZ hc
    cases h with
    | @succ _ x _ h hx' ix' rx q =>
    by_cases e : Z = ∅
    · exact ⟨id, empty_cov_id e, fun v hv => absurd (e ▸ hv) (Finset.notMem_empty v)⟩
    have ne := Finset.nonempty_iff_ne_empty.2 e
    obtain ⟨w, wZ, wm⟩ : ∃ w ∈ Z, ∀ v ∈ Z, v ≤ w := ⟨_, Finset.max'_mem _ ne, fun v hv => Finset.le_max' _ v hv⟩
    obtain ⟨f, f1, f2⟩ := ih h (Z.erase w) ((Finset.erase_subset _ _).trans hZ) (by rw [Finset.card_erase_of_mem wZ]; omega)
    obtain ⟨xm, ix⟩ := h.mem
    -- the image of the last point
    obtain ⟨u, u0, u1, u2, u3, u4, u5, u6⟩ : ∃ u, u ∈ nb Q ∧ P.lab w ≤ Q.lab u ∧ (P.A w ↔ Q.A u) ∧ u < x' ∧ (P.A w → Q.r u x') ∧
        (∀ κ, P.lab w = .inr (.inr (.inl κ)) → ∃ y ∈ Q.X, In Q y ∧ Q.r y u) ∧
        ∀ v ∈ Z.erase w, f v < u ∧ (P.r v w → Q.r (f v) u) := by
      rcases hP.cases (hZ wZ) with ⟨l, a⟩ | ⟨κ, l, a⟩
      · have xn : x ∈ nb Q := mem_nb.2 ⟨xm, ix.2⟩
        refine ⟨x, xn, ?_, iff_of_true a ix.1, Q.lt rx, fun _ => rx, fun κ e => (by rw [l] at e; cases e), fun v hv => ⟨(f2 v hv).2.1, fun r => (f2 v hv).2.2.1 (P.ra r)⟩⟩
        rcases hQ.cases xn with ⟨l', _⟩ | ⟨_, _, a'⟩
        · rw [l, l']
        · exact absurd ix.1 a'
      · obtain ⟨z, ⟨z1, z2, κ', e, z3, z4⟩, z5⟩ := q κ (hF w (mem_nb.1 (hZ wZ)).1 κ l)
        have zn : z ∈ nb Q := mem_nb.2 ⟨z1, fun ⟨σ, e'⟩ => by rw [e'] at e; cases e⟩
        have za : ¬Q.A z := by
          rcases hQ.cases zn with ⟨l', _⟩ | ⟨_, _, a'⟩
          · rw [l'] at e; cases e
          · exact a'
        refine ⟨z, zn, by rw [l, e]; exact Sum.inr_le_inr_iff.2 (Sum.inr_le_inr_iff.2 z3), iff_of_false a za, z5, fun b => absurd b a, fun κ1 e1 => ⟨x, xm, ix, z4 κ1 ?_⟩,
          fun v hv => ⟨(f2 v hv).2.1.trans z2, fun r => ?_⟩⟩
        · rw [l] at e1; exact Sum.inr.inj (Sum.inr.inj e1)
        · rcases κ with κ | κ
          · exact Q.tr ((f2 v hv).2.2.1 (P.ra r)) (z4 κ rfl)
          · exact absurd r ((hP.l2 w (mem_nb.1 (hZ wZ)).1 κ l).2.2 v)
    refine ⟨fun v => if v = w then u else f v, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases c : v = w
      · subst c
        simp only [if_true]
        exact ⟨(mem_nb.1 u0).1, u1, u2, fun z hz => ⟨fun l => absurd l (wm z hz).not_gt, fun r => absurd (P.lt r) (wm z hz).not_gt⟩⟩
      · have hv' := Finset.mem_erase.2 ⟨c, hv⟩
        have := f1 v hv'
        simp only [c, if_false]
        refine ⟨this.1, this.2.1, this.2.2.1, fun z hz => ?_⟩
        by_cases c' : z = w
        · simp only [c', if_true]
          exact ⟨fun _ => (u6 v hv').1, (u6 v hv').2⟩
        · simp only [c', if_false]
          exact this.2.2.2 z (Finset.mem_erase.2 ⟨c', hz⟩)
    · by_cases c : v = w
      · subst c; simpa only [if_true] using ⟨u0, u3, u4, u5⟩
      · obtain ⟨a, b, d, e⟩ := f2 v (Finset.mem_erase.2 ⟨c, hv⟩)
        simp only [c, if_false]
        exact ⟨a, b.trans (Q.lt rx), fun a => Q.tr (d a) rx, e⟩

end Induction

/-! ### 9. No bound -/

section Unbounded
variable {K1 K2 : Type} [Preorder K1] [Preorder K2] {W1 : Set K1} {W2 : Set K2}

theorem u_step (h1 : W1.PartiallyWellOrderedOn (· ≤ ·)) (h2 : W2.PartiallyWellOrderedOn (· ≤ ·)) (ih : IH W1 W2) : U W1 W2 := by
  classical
  intro S _ W0 h0
  by_contra bad
  obtain ⟨f, f1, f2, f3⟩ := min_bad (α := Wd (Lb S K1 K2)) WCov (fun P => P.X.card) _ bad
  have sb : ∀ P : Wd (Lb S K1 K2), bs P ⊆ P.X := fun P x hx => (mem_bs.1 hx).1
  have sn : ∀ P : Wd (Lb S K1 K2), nb P ⊆ P.X := fun P x hx => (mem_nb.1 hx).1
  obtain ⟨g, hg⟩ := (base_pwo (K1 := K1) (K2 := K2) (W1 := W1) (W2 := W2) h0).exists_monotone_subseq (f := fun n => (f n).on (bs (f n))) fun n =>
    ⟨(f1 n).on (sb _), fun x hx => (mem_bs.1 hx).2⟩
  set P0 := f (g 0) with hP0
  have b0 : Bas W0 W1 W2 P0 := f1 (g 0)
  let F : Set (K1 ⊕ K2) := {ν | ∃ x ∈ P0.X, P0.lab x = .inr (.inr ν)}
  have hF : F.Finite := by
    refine (((P0.X.finite_toSet.image P0.lab).preimage (f := fun ν : K1 ⊕ K2 => (.inr (.inr ν) : Lb S K1 K2)) fun a _ b _ h => Sum.inr.inj (Sum.inr.inj h))).subset ?_
    rintro ν ⟨x, hx, e⟩
    exact ⟨x, hx, e⟩
  have hF' : F ⊆ Sum.inl '' W1 ∪ Sum.inr '' W2 := by
    rintro (ν | ν) ⟨x, hx, e⟩
    · exact .inl ⟨ν, (b0.l1 x hx ν e).2, rfl⟩
    · exact .inr ⟨ν, (b0.l2 x hx ν e).2.1, rfl⟩
  have v := v_all h1 h2 ih hF hF' (nb P0).card S W0 h0
  have D : {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ ∃ Y R w : Finset ℕ, (∀ x, x ∈ nb P ↔ x ∈ Y ∨ x ∈ R) ∧ (∀ y ∈ Y, ∀ z ∈ R, y < z) ∧ (∀ y ∈ Y, ∀ z ∈ R, ¬P.r y z) ∧
      (∀ x ∈ bs P, ∀ z ∈ R, P.r x z → le (bs P) x ⊆ w) ∧ w ⊆ bs P ∧ P.on (bs P ∪ Y) ∈ {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P ∧ TT F (nb P0).card P} ∧
      P.on (w ∪ R) ∈ {y | y ∈ {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P} ∧ ∃ n, WCov y (f n) ∧ y.X.card < (f n).X.card}}.PartiallyWellOrderedOn WCov := by
    refine Set.partiallyWellOrderedOn_iff_exists_lt.2 fun q hq => ?_
    choose hb Y R w g1 g2 g3 g4 g5 g6 g7 using hq
    have v' : @Set.PartiallyWellOrderedOn (Wd (Lb S K1 K2)) _ (· ≤ ·) := v
    have f3' : @Set.PartiallyWellOrderedOn (Wd (Lb S K1 K2)) _ (· ≤ ·) := f3
    obtain ⟨m, n, mn, a, b⟩ := (v'.prod f3').exists_lt (f := fun n => ((q n).on (bs (q n) ∪ Y n), (q n).on (w n ∪ R n))) fun n => ⟨g6 n, g7 n⟩
    exact ⟨m, n, mn, join_base (hb m) (hb n) (g1 m) (g1 n) (g2 m) (g2 n) (g3 m) (g4 m) (g5 m) (g5 n) a b⟩
  obtain ⟨i, j, ij, r⟩ := D.exists_lt (f := fun i => f (g (i + 1))) fun i => by
    have hb : Bas W0 W1 W2 (f (g (i + 1))) := f1 _
    have nc : ¬WCov P0 (f (g (i + 1))) := f2 _ _ (g.lt_iff_lt.2 i.succ_pos)
    obtain ⟨e, he⟩ : WCov (P0.on (bs P0)) ((f (g (i + 1))).on (bs (f (g (i + 1))))) := (hg 0 (i + 1) (Nat.zero_le _)).w
    have small : ∀ Y ⊆ (f (g (i + 1))).X, Y ≠ (f (g (i + 1))).X → (f (g (i + 1))).on Y ∈ {y | y ∈ {P : Wd (Lb S K1 K2) | Bas W0 W1 W2 P} ∧ ∃ n, WCov y (f n) ∧ y.X.card < (f n).X.card} :=
      fun Y hY ne => ⟨hb.on hY, _, wcov_on _ hY, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hY, ne⟩)⟩
    have hne : (f (g (i + 1))).X ≠ ∅ := fun h => f2 _ _ (Nat.lt_succ_self _) ⟨id, fun x hx => absurd (h ▸ hx) (Finset.notMem_empty x)⟩
    show f (g (i + 1)) ∈ _
    generalize f (g (i + 1)) = P at hb nc he small hne
    let R := (nb P).filter fun v => ∃ z ∈ nb P, P.A z ∧ (¬∀ x ∈ bs P0, P.r (e x) z) ∧ z ≤ v
    let Y := nb P \ R
    let w := (bs P).filter fun x => ∃ z ∈ R, P.r x z
    have mR : ∀ {x}, x ∈ R ↔ x ∈ nb P ∧ ∃ z ∈ nb P, P.A z ∧ (¬∀ x ∈ bs P0, P.r (e x) z) ∧ z ≤ x := Finset.mem_filter
    have mY : ∀ {x}, x ∈ Y ↔ x ∈ nb P ∧ x ∉ R := Finset.mem_sdiff
    have mw : ∀ {x}, x ∈ w ↔ x ∈ bs P ∧ ∃ z ∈ R, P.r x z := Finset.mem_filter
    have hi : ∀ z ∈ Y, P.A z → ∀ x ∈ bs P0, P.r (e x) z := fun z hz a => by
      by_contra c
      exact (mY.1 hz).2 (mR.2 ⟨(mY.1 hz).1, z, (mY.1 hz).1, a, c, le_rfl⟩)
    have sY : bs P ∪ Y ⊆ P.X := Finset.union_subset (sb P) (Finset.sdiff_subset.trans (sn P))
    have eb : ∀ x ∈ bs P0, e x ∈ bs P := fun x hx => (he x hx).1
    have yr : ∀ y ∈ Y, ∀ z ∈ R, y < z := fun y hy z hz => by
      obtain ⟨_, u, u1, u2, u3, u4⟩ := mR.1 hz
      by_contra l
      exact (mY.1 hy).2 (mR.2 ⟨(mY.1 hy).1, u, u1, u2, u3, u4.trans (not_lt.1 l)⟩)
    refine ⟨hb, Y, R, w, fun x => ?_, yr, fun y hy z hz r => ?_, fun x hx z hz r y hy => ?_, Finset.filter_subset _ _, ⟨hb.on sY, tt_of_not fun x hx => ?_⟩,
      small _ (Finset.union_subset ((Finset.filter_subset _ _).trans (sb P)) ((Finset.filter_subset _ _).trans (sn P))) fun q => ?_⟩
    · rw [mY]
      by_cases c : x ∈ R
      · exact iff_of_true (mR.1 c).1 (.inr c)
      · simp [c]
    · -- no relation from Y to R
      obtain ⟨_, u, u1, u2, u3, u4⟩ := mR.1 hz
      have yu : y < u := yr y hy u (mR.2 ⟨u1, u, u1, u2, u3, le_rfl⟩)
      have ru : P.r y u := by
        rcases u4.lt_or_eq with l | rfl
        · exact P.cv yu l u2 r
        · exact r
      exact u3 fun x hx => P.tr (hi y hy (P.ra r) x hx) ru
    · obtain ⟨y1, y2⟩ := mem_le.1 hy
      refine mw.2 ⟨y1, z, hz, ?_⟩
      rcases y2.lt_or_eq with l | rfl
      · obtain ⟨x1, σ, d⟩ := mem_bs.1 hx
        exact P.tr ((hb.b x x1 σ d).2.2 y (mem_bs.1 y1).1 l).2 r
      · exact r
    · -- a long repetition would cover P0
      have hb' := hb.on sY
      obtain ⟨h, hh, hq⟩ := cov_of_cb b0 hb' (F := F) (fun x hx κ d => ⟨x, hx, d⟩) _ hx (nb P0) (Finset.Subset.refl _) le_rfl
      have inY : ∀ z ∈ (P.on (bs P ∪ Y)).X, In (P.on (bs P ∪ Y)) z → ∀ x ∈ bs P0, P.r (e x) z := fun z hz ⟨a, b⟩ =>
        hi z ((Finset.mem_union.1 hz).resolve_left fun c => b (mem_bs.1 c).2) a
      refine nc ⟨fun v => if v ∈ bs P0 then e v else h v, fun v hv => ?_⟩
      by_cases c : v ∈ bs P0
      · have ev := he v c
        simp only [c, if_true]
        refine ⟨(mem_bs.1 ev.1).1, ev.2.1, ev.2.2.1, fun y hy => ?_⟩
        by_cases d : y ∈ bs P0
        · simp only [d, if_true]; exact ev.2.2.2 y d
        · have yn : y ∈ nb P0 := mem_nb.2 ⟨hy, fun b => d (mem_bs.2 ⟨hy, b⟩)⟩
          obtain ⟨q1, _, _, q4⟩ := hq y yn
          obtain ⟨q5, q6⟩ := mem_nb.1 q1
          simp only [d, if_false]
          refine ⟨fun _ => hb.lt ev.1 (mem_nb.2 ⟨sY q5, q6⟩), fun r => ?_⟩
          rcases b0.cases yn with ⟨_, a⟩ | ⟨κ | κ, l, _⟩
          · exact inY _ q5 ⟨(hh y yn).2.2.1.1 a, q6⟩ v c
          · obtain ⟨u, u1, u2, u3⟩ := q4 κ l
            exact P.tr (inY u u1 u2 v c) u3
          · exact absurd r ((b0.l2 y hy κ l).2.2 v)
      · have vn : v ∈ nb P0 := mem_nb.2 ⟨hv, fun b => c (mem_bs.2 ⟨hv, b⟩)⟩
        have hv' := hh v vn
        simp only [c, if_false]
        refine ⟨sY hv'.1, hv'.2.1, hv'.2.2.1, fun y hy => ?_⟩
        by_cases d : y ∈ bs P0
        · have := b0.lt d vn
          exact ⟨fun l => absurd l this.not_gt, fun r => absurd (P0.lt r) this.not_gt⟩
        · simp only [d, if_false]
          exact hv'.2.2.2 y (mem_nb.2 ⟨hy, fun b => d (mem_bs.2 ⟨hy, b⟩)⟩)
    · -- the second part is smaller
      by_cases ne : R.Nonempty
      · obtain ⟨v, hv⟩ := ne
        have ex : ∃ z, z ∈ nb P ∧ P.A z ∧ ¬∀ x ∈ bs P0, P.r (e x) z := by
          obtain ⟨_, z, a, b, c, _⟩ := mR.1 hv
          exact ⟨z, a, b, c⟩
        obtain ⟨z1, z2, z3⟩ := Nat.find_spec ex
        have z4 : ∀ z, z ∈ nb P → P.A z → (¬∀ x ∈ bs P0, P.r (e x) z) → Nat.find ex ≤ z := fun z a b c => Nat.find_min' ex ⟨a, b, c⟩
        generalize Nat.find ex = z0 at z1 z2 z3 z4
        push Not at z3
        obtain ⟨x0, hx0, n0⟩ := z3
        have : e x0 ∈ w ∪ R := q ▸ sb P (eb x0 hx0)
        rcases Finset.mem_union.1 this with c | c
        · obtain ⟨_, u, hu, r⟩ := mw.1 c
          obtain ⟨_, z, a, b, d, l⟩ := mR.1 hu
          rcases ((z4 z a b d).trans l).lt_or_eq with l | rfl
          · exact n0 (P.cv (hb.lt (eb x0 hx0) z1) l z2 r)
          · exact n0 r
        · exact (mem_nb.1 (mR.1 c).1).2 (mem_bs.1 (eb x0 hx0)).2
      · rw [Finset.not_nonempty_iff_eq_empty] at ne
        have we : w ∪ R = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
          rcases Finset.mem_union.1 hx with c | c
          · obtain ⟨_, z, hz, _⟩ := mw.1 c
            exact absurd (ne ▸ hz) (Finset.notMem_empty z)
          · exact absurd (ne ▸ c) (Finset.notMem_empty x)
        exact hne (q.symm.trans we)
  exact f2 _ _ (g.lt_iff_lt.2 (Nat.succ_lt_succ ij)) r

/-- Induction on the subsets of a well-quasi-order that come by removing what is above an element. -/
theorem down_ind {K : Type} [Preorder K] {W : Set K} (hW : W.PartiallyWellOrderedOn (· ≤ ·)) (Φ : Set K → Prop)
    (h : ∀ W' ⊆ W, (∀ ν ∈ W', Φ (W' \ {κ | ν ≤ κ})) → Φ W') : Φ W := by
  by_contra bad
  have st : ∀ V : {V : Set K // V ⊆ W ∧ ¬Φ V}, ∃ ν ∈ V.1, ¬Φ (V.1 \ {κ | ν ≤ κ}) := fun V => by
    by_contra c
    push Not at c
    exact V.2.2 (h V.1 V.2.1 c)
  choose ν hν hΦ using st
  let s : ℕ → {V : Set K // V ⊆ W ∧ ¬Φ V} := fun n => Nat.rec ⟨W, subset_rfl, bad⟩ (fun _ V => ⟨V.1 \ {κ | ν V ≤ κ}, Set.sdiff_subset.trans V.2.1, hΦ V⟩) n
  have ss : ∀ n, (s (n + 1)).1 = (s n).1 \ {κ | ν (s n) ≤ κ} := fun _ => rfl
  have mono : ∀ m n, m ≤ n → (s n).1 ⊆ (s m).1 := fun m n l => by
    induction n, l using Nat.le_induction with
    | base => exact subset_rfl
    | succ n _ ih => rw [ss]; exact Set.sdiff_subset.trans ih
  obtain ⟨m, n, mn, r⟩ := hW.exists_lt (f := fun n => ν (s n)) fun n => (s n).2.1 (hν _)
  have := mono (m + 1) n mn (hν (s n))
  rw [ss] at this
  exact this.2 r

theorem u_all : ∀ {K1 : Type} [Preorder K1] {W1 : Set K1}, W1.PartiallyWellOrderedOn (· ≤ ·) → ∀ (K2 : Type) [Preorder K2] (W2 : Set K2),
    W2.PartiallyWellOrderedOn (· ≤ ·) → U W1 W2 := by
  intro K1 _ W1 h1
  refine down_ind h1 (fun W1 => ∀ (K2 : Type) [Preorder K2] (W2 : Set K2), W2.PartiallyWellOrderedOn (· ≤ ·) → U W1 W2) fun W1' s1 i1 K2 _ W2 h2 => ?_
  exact down_ind h2 (fun W2 => U W1' W2) fun W2' s2 i2 => u_step (h1.mono s1) (h2.mono s2) ⟨i1, i2⟩

/-- **One ≤₁-chain with leaves of any kinds, no bound.** The leaves have labels from any well-quasi-order; the points of the chain have no labels. -/
theorem leaf_label_wqo {K : Type} [Preorder K] (hK : WellQuasiOrdered (α := K) (· ≤ ·)) (f : ℕ → Wd K) :
    ∃ i j, i < j ∧ ∃ g : ℕ → ℕ, ∀ x ∈ (f i).X, g x ∈ (f j).X ∧ ((f i).A x ↔ (f j).A (g x)) ∧ (¬(f i).A x → (f i).lab x ≤ (f j).lab (g x)) ∧
      ∀ y ∈ (f i).X, (x < y → g x < g y) ∧ ((f i).r x y → (f j).r (g x) (g y)) := by
  classical
  let q : ℕ → Wd (Lb Empty K Empty) := fun n => (f n).re fun x => if (f n).A x then .inr (.inl ()) else .inr (.inr (.inl ((f n).lab x)))
  have ql : ∀ n x, (q n).lab x = if (f n).A x then .inr (.inl ()) else .inr (.inr (.inl ((f n).lab x))) := fun _ _ => rfl
  obtain ⟨i, j, ij, g, hg⟩ := (u_all (Set.partiallyWellOrderedOn_univ_iff.2 hK) Empty Set.univ (Set.toFinite _).partiallyWellOrderedOn Empty Set.univ
    (Set.toFinite _).partiallyWellOrderedOn).exists_lt (f := q) fun n => by
      refine ⟨fun _ _ σ => σ.elim, fun x hx e => ?_, fun x hx κ e => ⟨fun a => ?_, trivial⟩, fun _ _ κ => κ.elim⟩
      · by_contra a
        have a : ¬(f n).A x := a
        rw [ql, if_neg a] at e; cases e
      · have a : (f n).A x := a
        rw [ql, if_pos a] at e; cases e
  refine ⟨i, j, ij, g, fun x hx => ?_⟩
  obtain ⟨a, b, c, d⟩ := hg x hx
  refine ⟨a, c, fun n => ?_, d⟩
  have n' : ¬(f j).A (g x) := fun h => n (c.2 h)
  rw [ql, ql, if_neg n, if_neg n'] at b
  exact Sum.inl_le_inl_iff.1 (Sum.inr_le_inr_iff.1 (Sum.inr_le_inr_iff.1 b))

end Unbounded

/-! ### 10. The coded patterns of order 2 -/

section Codes
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnRespectingForestWQO
open LogicUnity.CrossRepo.RnOrderNPatternWQO (LabeledCodeCoversN)

/-- The points with a form one ≤₁-chain, the other points (leaves) are ≤₁-maximal. The leaves may lie anywhere. -/
def Spine (c : ℕ) (a : ℕ → Prop) : Prop :=
  ∀ i j, i < j → j < size c → (a i → a j → rel c 1 i j) ∧ (¬a i → ¬rel c 1 i j)

/-- A leaf after the whole chain. -/
def Rt (c : ℕ) (a : ℕ → Prop) (x : ℕ) : Prop := ∀ p < size c, a p → p < x

open Classical in
/-- One more than the last point of the chain ≤₁-below x, or 0. -/
noncomputable def top (c : ℕ) (a : ℕ → Prop) (x : ℕ) : ℕ := ((Finset.range (size c)).filter fun i => a i ∧ rel c 1 i x).sup (· + 1)

open Classical in
/-- New places: a leaf after the whole chain goes directly after the last point of the chain below it, and later leaves go first. -/
noncomputable def place (c : ℕ) (a : ℕ → Prop) (x : ℕ) : ℕ :=
  if ¬a x ∧ Rt c a x then top c a x * (size c + 1) + (size c - x) else (x + 1) * (size c + 1)

section Place
variable {c : ℕ} {a : ℕ → Prop}

theorem lt_top {p x : ℕ} : p < top c a x ↔ ∃ i < size c, a i ∧ rel c 1 i x ∧ p ≤ i := by
  classical
  rw [top, Finset.lt_sup_iff]
  constructor
  · rintro ⟨i, hi, l⟩
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hi
    exact ⟨i, Finset.mem_range.1 h1, h2, h3, Nat.lt_succ_iff.1 l⟩
  · rintro ⟨i, h1, h2, h3, l⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2, h3⟩, Nat.lt_succ_of_le l⟩

theorem place_n {x : ℕ} (h : ¬(¬a x ∧ Rt c a x)) : place c a x = (x + 1) * (size c + 1) := if_neg h
theorem place_r {x : ℕ} (h : ¬a x) (h' : Rt c a x) : place c a x = top c a x * (size c + 1) + (size c - x) := if_pos ⟨h, h'⟩

theorem place_nn {x y : ℕ} (hx : ¬(¬a x ∧ Rt c a x)) (hy : ¬(¬a y ∧ Rt c a y)) : place c a x < place c a y ↔ x < y := by
  rw [place_n hx, place_n hy]
  exact ⟨fun h => by have := lt_of_mul_lt_mul_right h (Nat.zero_le _); omega, fun h => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩

/-- A point of the chain and a leaf. -/
theorem place_al (hc : pattern 2 c) (h : Spine c a) {x y : ℕ} (hx : x < size c) (hy : y < size c) (ax : a x) (ay : ¬a y) :
    place c a x < place c a y ↔ rel c 1 x y := by
  have hc1 := pat2_to_pat1 hc
  have ne : x ≠ y := fun e => ay (e ▸ ax)
  by_cases r : Rt c a y
  · rw [place_n fun h => h.1 ax, place_r ay r]
    constructor
    · intro l
      by_contra n
      have : top c a y ≤ x := by
        by_contra l'
        obtain ⟨i, i1, i2, i3, i4⟩ := lt_top.1 (not_le.1 l')
        rcases i4.lt_or_eq with l | rfl
        · exact n (pat1_trans hc1 hx i1 hy ((h x i l i1).1 ax i2) i3)
        · exact n i3
      have := Nat.mul_le_mul_right (size c + 1) this
      rw [Nat.succ_mul] at l
      omega
    · intro r'
      have : x + 1 ≤ top c a y := Nat.succ_le_of_lt (lt_top.2 ⟨x, hx, ax, r', le_rfl⟩)
      have := Nat.mul_le_mul_right (size c + 1) this
      omega
  · rw [place_nn (fun h => h.1 ax) fun h => r h.2]
    constructor
    · intro l
      unfold Rt at r
      push Not at r
      obtain ⟨p, p1, p2, p3⟩ := r
      exact pat1_convex hc1 hx hy p1 l.le p3 ((h x p (l.trans_le p3) p1).1 ax p2)
    · intro r'
      exact lt_of_le_of_ne (pat1_le hc1 hx hy r') ne

/-- Two leaves after the chain. -/
theorem place_rr (hc : pattern 2 c) {x y : ℕ} (hy : y < size c) (l : x < y) (ax : ¬a x) (ay : ¬a y) (rx : Rt c a x) (ry : Rt c a y) :
    place c a y < place c a x := by
  have hc1 := pat2_to_pat1 hc
  rw [place_r ax rx, place_r ay ry]
  have : top c a y ≤ top c a x := by
    by_contra n
    obtain ⟨i, i1, i2, i3, i4⟩ := lt_top.1 (not_le.1 n)
    exact absurd (lt_top.2 ⟨i, i1, i2, pat1_convex hc1 i1 (l.trans hy) hy (rx i i1 i2).le l.le i3, i4⟩) (lt_irrefl _)
  have := Nat.mul_le_mul_right (size c + 1) this
  omega

theorem place_nr {x y : ℕ} (hy : y < size c) (hx : ¬(¬a x ∧ Rt c a x)) (ay : ¬a y) (ry : Rt c a y) : place c a x ≠ place c a y := by
  rw [place_n hx, place_r ay ry]
  intro e
  rcases Nat.lt_or_ge x (top c a y) with l | l
  · have := Nat.mul_le_mul_right (size c + 1) (Nat.succ_le_of_lt l)
    rw [Nat.succ_eq_add_one] at this
    omega
  · have := Nat.mul_le_mul_right (size c + 1) (Nat.succ_le_succ l)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.succ_mul] at this
    omega

theorem place_inj (hc : pattern 2 c) {x y : ℕ} (hx : x < size c) (hy : y < size c) (e : place c a x = place c a y) : x = y := by
  by_cases nx : ¬a x ∧ Rt c a x <;> by_cases ny : ¬a y ∧ Rt c a y
  · rcases lt_trichotomy x y with l | l | l
    · exact absurd e (place_rr hc hy l nx.1 ny.1 nx.2 ny.2).ne'
    · exact l
    · exact absurd e (place_rr hc hx l ny.1 nx.1 ny.2 nx.2).ne
  · exact absurd e.symm (place_nr hx ny nx.1 nx.2)
  · exact absurd e (place_nr hy nx ny.1 ny.2)
  · rcases lt_trichotomy x y with l | l | l
    · exact absurd e ((place_nn nx ny).2 l).ne
    · exact l
    · exact absurd e ((place_nn ny nx).2 l).ne'

theorem a_of_r2 (hc : pattern 2 c) (h : Spine c a) {x y : ℕ} (hx : x < size c) (hy : y < size c) (n : x ≠ y) (r : rel c 2 x y) :
    a x ∧ place c a x < place c a y := by
  have r1 := r1_of_r2 hc hx hy n r
  have ax : a x := by_contra fun e => (h x y r1.1 hy).2 e r1.2
  refine ⟨ax, ?_⟩
  by_cases ay : a y
  · exact (place_nn (fun h => h.1 ax) fun h => h.1 ay).2 r1.1
  · exact (place_al hc h hx hy ax ay).2 r1.2

open Classical in
noncomputable def spineWd {K : Type} (c : ℕ) (hc : pattern 2 c) (a : ℕ → Prop) (h : Spine c a) (lab : ℕ → K) : Wd ((Prop × Prop) × K) where
  X := (Finset.range (size c)).image (place c a)
  A u := ∃ x < size c, a x ∧ place c a x = u
  r u v := ∃ x < size c, ∃ y < size c, x ≠ y ∧ rel c 2 x y ∧ place c a x = u ∧ place c a y = v
  lab u := if e : ∃ x < size c, place c a x = u then ((Rt c a e.choose, ¬Rt c a e.choose), lab e.choose) else ((True, True), lab 0)
  ra := by
    rintro _ _ ⟨x, hx, y, hy, n, r, rfl, rfl⟩
    exact ⟨x, hx, (a_of_r2 hc h hx hy n r).1, rfl⟩
  lt := by
    rintro _ _ ⟨x, hx, y, hy, n, r, rfl, rfl⟩
    exact (a_of_r2 hc h hx hy n r).2
  tr := by
    rintro _ _ _ ⟨x, hx, y, hy, n, r, rfl, rfl⟩ ⟨y', hy', z, hz, n', r', e, rfl⟩
    obtain rfl := place_inj hc hy' hy e
    have h1 := (r1_of_r2 hc hx hy n r).1
    have h2 := (r1_of_r2 hc hy hz n' r').1
    exact ⟨x, hx, z, hz, by omega, pat2_trans hc hx hy hz r r', rfl, rfl⟩
  cv := by
    rintro _ _ _ l l' ⟨y, hy, ay, rfl⟩ ⟨x, hx, z, hz, n, r, rfl, rfl⟩
    have ax := (a_of_r2 hc h hx hz n r).1
    have xy := (place_nn (fun h => h.1 ax) fun h => h.1 ay).1 l
    have yz : rel c 1 y z := by
      by_cases az : a z
      · exact (h y z ((place_nn (fun h => h.1 ay) fun h => h.1 az).1 l') hz).1 ay az
      · exact (place_al hc h hy hz ay az).1 l'
    exact ⟨x, hx, y, hy, xy.ne, pat2_respect hc hx hy hz ((h x y xy hy).1 ax ay) yz r, rfl, rfl⟩

theorem spineWd_lab {K : Type} (hc : pattern 2 c) (h : Spine c a) (lab : ℕ → K) {x : ℕ} (hx : x < size c) :
    (spineWd c hc a h lab).lab (place c a x) = ((Rt c a x, ¬Rt c a x), lab x) := by
  have e : ∃ y < size c, place c a y = place c a x := ⟨x, hx, rfl⟩
  have : e.choose = x := place_inj hc e.choose_spec.1 hx e.choose_spec.2
  show (if e : ∃ y < size c, place c a y = place c a x then ((Rt c a e.choose, ¬Rt c a e.choose), lab e.choose) else ((True, True), lab 0)) = _
  rw [dif_pos e, this]

end Place

/-- **One ≤₁-chain with leaves on both sides**, any forest for ≤₂, no bound, labels of the leaves from any well-quasi-order. -/
theorem spine_code_wqo {K : Type} [Preorder K] (hK : WellQuasiOrdered (α := K) (· ≤ ·)) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (a : ℕ → ℕ → Prop)
    (h : ∀ n, Spine (c n) (a n)) (lab : ℕ → ℕ → K) :
    ∃ i j, i < j ∧ ∃ g : Fin (size (c i)) → Fin (size (c j)), StrictMono g ∧ (∀ x : Fin (size (c i)), a i x ↔ a j (g x)) ∧ (∀ x : Fin (size (c i)), ¬a i x → lab i x ≤ lab j (g x)) ∧
      ∀ k, 1 ≤ k → k ≤ 2 → ∀ x y : Fin (size (c i)), rel (c i) k x y → rel (c j) k (g x) (g y) := by
  have hp : WellQuasiOrdered (α := (Prop × Prop) × K) (· ≤ ·) := by
    have := ((Set.toFinite (Set.univ : Set (Prop × Prop))).partiallyWellOrderedOn (r := (· ≤ ·))).prod (Set.partiallyWellOrderedOn_univ_iff.2 hK)
    rw [Set.univ_prod_univ] at this
    exact Set.partiallyWellOrderedOn_univ_iff.1 this
  obtain ⟨i, j, ij, f, hf⟩ := leaf_label_wqo hp fun n => spineWd (c n) (hc n) (a n) (h n) (lab n)
  have mX : ∀ n x, x < size (c n) → place (c n) (a n) x ∈ (spineWd (c n) (hc n) (a n) (h n) (lab n)).X := fun n x hx => Finset.mem_image.2 ⟨x, Finset.mem_range.2 hx, rfl⟩
  have hf := fun x (hx : x < size (c i)) => hf (place (c i) (a i) x) (mX i x hx)
  have ex : ∀ x, ∃ y, x < size (c i) → y < size (c j) ∧ place (c j) (a j) y = f (place (c i) (a i) x) := fun x => by
    by_cases hx : x < size (c i)
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (hf x hx).1
      exact ⟨y, fun _ => ⟨Finset.mem_range.1 hy, e⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using ex
  have ka : ∀ n x, x < size (c n) → ((spineWd (c n) (hc n) (a n) (h n) (lab n)).A (place (c n) (a n) x) ↔ a n x) := fun n x hx =>
    ⟨fun ⟨y, hy, ay, e⟩ => place_inj (hc n) hy hx e ▸ ay, fun ax => ⟨x, hx, ax, rfl⟩⟩
  have la : ∀ x, x < size (c i) → (a i x ↔ a j (g x)) := fun x hx => by
    have := (hf x hx).2.1
    rwa [← (hg x hx).2, ka i x hx, ka j _ (hg x hx).1] at this
  have ll : ∀ x, x < size (c i) → ¬a i x → (Rt (c i) (a i) x ↔ Rt (c j) (a j) (g x)) ∧ lab i x ≤ lab j (g x) := fun x hx ax => by
    have := (hf x hx).2.2.1 fun h => ax ((ka i x hx).1 h)
    rw [← (hg x hx).2, spineWd_lab (hc i) (h i) (lab i) hx, spineWd_lab (hc j) (h j) (lab j) (hg x hx).1] at this
    exact ⟨⟨this.1.1, fun q => by_contra fun n => this.1.2 n q⟩, this.2⟩
  have od : ∀ x y, x < size (c i) → y < size (c i) → place (c i) (a i) x < place (c i) (a i) y → place (c j) (a j) (g x) < place (c j) (a j) (g y) :=
    fun x y hx hy l => by
      rw [(hg x hx).2, (hg y hy).2]
      exact ((hf x hx).2.2.2 _ (mX i y hy)).1 l
  have nl : ∀ x, x < size (c i) → ((¬a i x ∧ Rt (c i) (a i) x) ↔ (¬a j (g x) ∧ Rt (c j) (a j) (g x))) := fun x hx => by
    by_cases ax : a i x
    · exact iff_of_false (fun h => h.1 ax) fun h => h.1 ((la x hx).1 ax)
    · have ax' : ¬a j (g x) := fun h => ax ((la x hx).2 h)
      simp only [ax, ax', not_false_iff, true_and]
      exact (ll x hx ax).1
  have mono : ∀ x y, x < y → y < size (c i) → g x < g y := fun x y l hy => by
    have hx := l.trans hy
    by_cases nx : ¬a i x ∧ Rt (c i) (a i) x <;> by_cases ny : ¬a i y ∧ Rt (c i) (a i) y
    · have nx' := (nl x hx).1 nx
      have ny' := (nl y hy).1 ny
      have o := od y x hy hx (place_rr (hc i) hy l nx.1 ny.1 nx.2 ny.2)
      by_contra n
      rcases (not_lt.1 n).lt_or_eq with n | e
      · exact absurd o (place_rr (hc j) (hg x hx).1 n ny'.1 nx'.1 ny'.2 nx'.2).not_gt
      · rw [e] at o; exact absurd o (lt_irrefl _)
    · -- x after the chain and y not: impossible
      exfalso
      by_cases ay : a i y
      · exact absurd (nx.2 y hy ay) l.not_gt
      · refine ny ⟨ay, fun p hp ap => (nx.2 p hp ap).trans l⟩
    · have nx' := fun q => nx ((nl x hx).2 q)
      have ny' := (nl y hy).1 ny
      by_cases ax : a j (g x)
      · exact ny'.2 _ (hg x hx).1 ax
      · have : ¬Rt (c j) (a j) (g x) := fun q => nx' ⟨ax, q⟩
        unfold Rt at this
        push Not at this
        obtain ⟨p, p1, p2, p3⟩ := this
        exact p3.trans_lt (ny'.2 p p1 p2)
    · exact (place_nn (fun q => nx ((nl x hx).2 q)) fun q => ny ((nl y hy).2 q)).1 (od x y hx hy ((place_nn nx ny).2 l))
  refine ⟨i, j, ij, fun x => ⟨g x, (hg x x.2).1⟩, fun x y l => mono x y l y.2, fun x => la x.1 x.2, fun x ax => (ll x x.2 ax).2, fun k k1 k2 x y r => ?_⟩
  by_cases e : x = y
  · subst e; exact rel_refl (hc j) (hg x x.2).1 k1 k2
  have ne : (x : ℕ) ≠ y := fun h => e (Fin.ext h)
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · have l := lt_of_le_of_ne (pat1_le (pat2_to_pat1 (hc i)) x.2 y.2 r) ne
    have ax : a i x := by_contra fun n => (h i x y l y.2).2 n r
    by_cases ay : a i y
    · exact (h j _ _ (mono x y l y.2) (hg y y.2).1).1 ((la x x.2).1 ax) ((la y y.2).1 ay)
    · exact (place_al (hc j) (h j) (hg x x.2).1 (hg y y.2).1 ((la x x.2).1 ax) fun e => ay ((la y y.2).2 e)).1
        (od x y x.2 y.2 ((place_al (hc i) (h i) x.2 y.2 ax ay).2 r))
  · obtain ⟨x', hx', y', hy', _, r', e1, e2⟩ := ((hf x x.2).2.2.2 _ (mX i y y.2)).2 ⟨x, x.2, y, y.2, ne, r, rfl, rfl⟩
    rw [place_inj (hc j) hx' (hg x x.2).1 (e1.trans (hg x x.2).2.symm), place_inj (hc j) hy' (hg y y.2).1 (e2.trans (hg y y.2).2.symm)] at r'
    exact r'

/-- The same for finitely many labels, kept exactly: label 0 on the chain, the labels 1, …, l on the leaves. -/
theorem spine_finite_wqo (l : ℕ) (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (lab : ℕ → ℕ → Fin (l + 1)) (h : ∀ n, Spine (c n) fun x => lab n x = 0) :
    ∃ i j, i < j ∧ LabeledCodeCoversN 2 (l + 1) (c i) (c j) (fun x => lab i x) (fun x => lab j x) := by
  obtain ⟨i, j, ij, g, g1, g2, g3, g4⟩ := @spine_code_wqo _ (RoadLabelledPatterns.Exact (l + 1)) (RoadLabelledPatterns.exact_wqo (l + 1)) c hc _ h lab
  refine ⟨i, j, ij, g, g1, fun x => ?_, g4⟩
  by_cases e : lab i x = 0
  · exact ((g2 x).1 e).trans e.symm
  · exact (g3 x e).symm

end Codes

#print axioms u_all
#print axioms leaf_label_wqo
#print axioms spine_code_wqo
#print axioms spine_finite_wqo

end LogicUnity.CrossRepo.RoadLabelledLeaves

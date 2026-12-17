import LogicUnity.CrossRepo.JointPinsChart

/-! Earlier starts are ordered by strength, for joint pins of every width.

Let a row send its first pin `b = y 0` to `a = x 0`, and let `t` lie between `b` and its roof.  A
family of rows is given by points `u, v` below `a` and reads `(u, b ; v, b, t)`: its last pin is `b`
and its roof is `t`.  If a family holds at `(b,t)` and another does not, some `s` below the bound
separates them at `(a,s)`.  This gives a disjunctive law, and for rows of width one it shows that no
laws of the form "these rows imply that row" describe the tables that occur. -/
namespace LogicUnity.CrossRepo.JointPins

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Lower entries `u 0, …, u m, b`. -/
def lowEnd (m : ℕ) (u : ℕ → Ω) (b : Ω) (i : ℕ) : Ω := if i ≤ m then u i else b
/-- Upper entries `v 0, …, v (m-1), b, t`. -/
def highEnd (m : ℕ) (v : ℕ → Ω) (b t : Ω) (i : ℕ) : Ω :=
  if i < m then v i else if i = m then b else t

/-- The family of rows with last pin `b` and roof `t`. -/
def Fam (m : ℕ) (u v : ℕ → Ω) (b t : Ω) : Prop := E (m + 1) (lowEnd m u b) (highEnd m v b t)

variable {n m m' : ℕ} {x y u v u' v' : ℕ → Ω} {t : Ω}

/-- **Domination transfers from the image to the original.** -/
theorem fam_upper (h : E n x y) (bt : y 0 < t) (td : t < y n)
    (hu : ∀ i ≤ m, u i < x 0) (hv : ∀ i < m, v i < x 0)
    (hu' : ∀ i ≤ m', u' i < x 0) (hv' : ∀ i < m', v' i < x 0)
    (pos : Fam m u v (y 0) t)
    (dom : ∀ s, x 0 < s → s < x n → Fam m u v (x 0) s → Fam m' u' v' (x 0) s) :
    Fam m' u' v' (y 0) t := by
  classical
  have x0y0 := h.shape.le 0 (Nat.zero_le _)
  let K : Finset Ω := {y 0, t} ∪ ((Finset.range (m + 1)).image u ∪ (Finset.range m).image v)
  have step (F : Finset Ω) (low : ∀ p ∈ F, p < t) : ∃ f s, Response n x y E E (F ∪ K) f ∧
      f (y 0) = x 0 ∧ f t = s ∧ Fam m' u' v' (x 0) s := by
    obtain ⟨f, r⟩ := h.respond (F ∪ K) (by
      intro p hp
      simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range] at hp
      rcases hp with hp | (rfl | rfl) | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact (low p hp).trans td
      · exact bt.trans td
      · exact td
      · exact ((hu i (by omega)).trans_le x0y0).trans (bt.trans td)
      · exact ((hv i hi).trans_le x0y0).trans (bt.trans td))
    have kb : y 0 ∈ F ∪ K := by simp [K]
    have kt : t ∈ F ∪ K := by simp [K]
    have ku (i) (hi : i ≤ m) : u i ∈ F ∪ K := by
      simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact .inr (.inr (.inl ⟨i, by omega, rfl⟩))
    have kv (i) (hi : i < m) : v i ∈ F ∪ K := by
      simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact .inr (.inr (.inr ⟨i, hi, rfl⟩))
    have fb : f (y 0) = x 0 := r.pin 0 (Nat.zero_le _) kb
    refine ⟨f, f t, r, fb, rfl, dom _ ?_ (r.bound t kt) ?_⟩
    · rw [← fb]; exact r.mono _ kb _ kt bt
    · refine (r.keep (m + 1) _ _ pos fun i hi => ⟨?_, ?_⟩).congr (fun i hi => ?_) fun i hi => ?_
      · unfold lowEnd; split_ifs with c
        exacts [ku i c, kb]
      · unfold highEnd; split_ifs with c d
        exacts [kv i c, kb, kt]
      · simp only [Function.comp_apply, lowEnd]; split_ifs with c
        exacts [r.fix _ (ku i c) (hu i c), fb]
      · simp only [Function.comp_apply, highEnd]; split_ifs with c d
        exacts [r.fix _ (kv i c) (hv i c), fb, rfl]
  have sh : Shape (m' + 1) (lowEnd m' u' (y 0)) (highEnd m' v' (y 0) t) := by
    obtain ⟨-, s, -, -, -, g⟩ := step ∅ (by simp)
    have S := g.shape
    refine ⟨fun i j ij jm => ?_, fun i j ij jm => ?_, fun i hi => ?_⟩
    · have := S.left i j ij jm
      unfold lowEnd at this ⊢
      split_ifs at this ⊢ <;> first | exact this | exact this.trans_le x0y0 | omega
    · have q := S.right i j ij jm
      unfold highEnd at q ⊢
      split_ifs at q ⊢ <;> first
        | exact q | exact q.trans_le x0y0 | exact bt | omega
        | exact ((hv' _ (by assumption)).trans_le x0y0).trans bt
    · have q := S.le i hi
      unfold lowEnd highEnd at q ⊢
      split_ifs at q ⊢ <;> first
        | exact q | exact ((hu' _ (by assumption)).trans_le x0y0).le
        | exact ((hu' _ (by assumption)).trans_le x0y0).le.trans bt.le | exact bt.le | omega
  refine unfold_E.mpr ⟨sh, fun F low => ?_⟩
  have roof : highEnd m' v' (y 0) t (m' + 1) = t := by simp [highEnd]
  rw [roof] at low
  obtain ⟨f, s, r, fb, ft, g⟩ := step F low
  have inc (p) (hp : p ∈ F) : p ∈ F ∪ K := Finset.mem_union_left _ hp
  have im (p) (hp : p ∈ F) := Finset.mem_image_of_mem f hp
  have kt : t ∈ F ∪ K := by simp [K]
  obtain ⟨e, q⟩ := g.respond (F.image f) (by
    intro p hp
    obtain ⟨p, hF, rfl⟩ := Finset.mem_image.mp hp
    have : highEnd m' v' (x 0) s (m' + 1) = s := by simp [highEnd]
    rw [this, ← ft]
    exact r.mono p (inc p hF) t kt (low p hF))
  have l0 (b : Ω) : lowEnd m' u' b 0 = u' 0 := by simp [lowEnd]
  refine ⟨e ∘ f, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp z hz l => q.mono _ (im p hp) _ (im z hz) (r.mono p (inc p hp) z (inc z hz) l)
  · intro p hp l
    rw [l0] at l
    have e1 := r.fix p (inc p hp) (l.trans (hu' 0 (Nat.zero_le _)))
    have e2 := q.fix (f p) (im p hp) (by rwa [e1, l0])
    simpa only [Function.comp_apply, e1] using e2
  · intro i hi hy
    have e2 := q.pin i hi
    unfold lowEnd highEnd at hy e2 ⊢
    split_ifs at hy e2 ⊢ with c d c' <;> try omega
    · have e1 := r.fix _ (inc _ hy) (hv' i c)
      simpa only [Function.comp_apply, e1] using e2 (e1 ▸ im _ hy)
    · simpa only [Function.comp_apply, fb] using e2 (fb ▸ im _ hy)
    · exact absurd (low _ hy) (lt_irrefl _)
  · intro p hp
    have e2 := q.bound _ (im p hp)
    have l1 (b : Ω) : lowEnd m' u' b (m' + 1) = b := by simp [lowEnd]
    rw [l1] at e2 ⊢
    exact e2.trans_le x0y0
  · exact fun k a b old inF => q.keep k _ _
      (r.keep k a b old fun i hi => ⟨inc _ (inF i hi).1, inc _ (inF i hi).2⟩)
      fun i hi => ⟨im _ (inF i hi).1, im _ (inF i hi).2⟩

/-- **Separation.** -/
theorem fam_separate (h : E n x y) (bt : y 0 < t) (td : t < y n)
    (hu : ∀ i ≤ m, u i < x 0) (hv : ∀ i < m, v i < x 0)
    (hu' : ∀ i ≤ m', u' i < x 0) (hv' : ∀ i < m', v' i < x 0)
    (pos : Fam m u v (y 0) t) (neg : ¬ Fam m' u' v' (y 0) t) :
    ∃ s, x 0 < s ∧ s < x n ∧ Fam m u v (x 0) s ∧ ¬ Fam m' u' v' (x 0) s := by
  by_contra no
  push Not at no
  exact neg (fam_upper h bt td hu hv hu' hv' pos no)

theorem Fam.lower {b s : Ω} (h : Fam m u v b t) (bs : b < s) (st : s ≤ t) : Fam m u v b s := by
  have gap : ∀ i < m + 1, highEnd m v b t i < s := by
    intro i hi
    have q := h.shape.right
    by_cases c : i = m
    · subst c; simpa [highEnd] using bs
    · have := q i m (by omega) (by omega)
      have e : highEnd m v b t m = b := by simp [highEnd]
      exact (this.trans_eq e).trans bs
  have low : lowEnd m u b (m + 1) = b := by simp [lowEnd]
  have roof : highEnd m v b t (m + 1) = t := by simp [highEnd]
  refine (E.weaken h (e := b) (c := s) (by rw [low]) bs.le (by rwa [roof]) gap
    (.inl (by omega))).congr (fun i hi => ?_) fun i hi => ?_
  · by_cases c : i = m + 1
    · subst c; simp [low]
    · rw [Function.update_of_ne c]
  · by_cases c : i = m + 1
    · subst c; simp [highEnd]
    · rw [Function.update_of_ne c]; unfold highEnd
      split_ifs <;> first | rfl | omega

/-- **The disjunctive law, for every width.** -/
theorem fam_either (h : E n x y) (bt : y 0 < t) (td : t < y n)
    (hu : ∀ i ≤ m, u i < x 0) (hv : ∀ i < m, v i < x 0)
    (hu' : ∀ i ≤ m', u' i < x 0) (hv' : ∀ i < m', v' i < x 0) {s : Ω} (as : x 0 < s)
    (pos : Fam m u v (y 0) t) (left : Fam m' u' v' (x 0) s) :
    Fam m u v (x 0) s ∨ Fam m' u' v' (y 0) t := by
  by_contra no
  push Not at no
  obtain ⟨w, aw, -, p, q⟩ := fam_separate h bt td hu hv hu' hv' pos no.2
  rcases le_total w s with l | l
  · exact q (left.lower aw l)
  · exact no.1 (p.lower as l)

/-! ### Width one: no list of positive laws -/

def Tri (a b c : Ω) : Prop := Fam 0 (fun _ => a) (fun _ => a) b c

theorem Tri.lt {a b c : Ω} (h : Tri a b c) : a < b ∧ b < c :=
  ⟨by simpa [lowEnd] using h.shape.left 0 1 (by omega) le_rfl,
    by simpa [highEnd] using h.shape.right 0 1 (by omega) le_rfl⟩

theorem Tri.down {a b c d : Ω} (h : Tri a b d) (bc : b < c) (cd : c ≤ d) : Tri a b c :=
  Fam.lower h bc cd

theorem Tri.respond {a b c : Ω} (h : Tri a b c) (F : Finset Ω) (low : ∀ p ∈ F, p < c) :
    ∃ f : Ω → Ω, (∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q) ∧ (∀ p ∈ F, p < a → f p = p) ∧
      (b ∈ F → f b = a) ∧ (∀ p ∈ F, f p < b) ∧
      ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (f ∘ u) (f ∘ v) := by
  obtain ⟨f, r⟩ := E.respond h F (by simpa [highEnd] using low)
  exact ⟨f, r.mono, by simpa [lowEnd] using r.fix,
    by simpa [highEnd, lowEnd] using r.pin 0 (by omega), by simpa [lowEnd] using r.bound, r.keep⟩

theorem Tri.move {a b c : Ω} {f : Ω → Ω} {F : Finset Ω}
    (keep : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (f ∘ u) (f ∘ v))
    (h : Tri a b c) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) : Tri (f a) (f b) (f c) := by
  refine (keep _ _ _ h fun i _ => ⟨?_, ?_⟩).congr (fun i _ => ?_) fun i _ => ?_
  · unfold lowEnd; split_ifs <;> assumption
  · unfold highEnd; split_ifs <;> assumption
  · simp only [Function.comp_apply, lowEnd]; split_ifs <;> rfl
  · simp only [Function.comp_apply, highEnd]; split_ifs <;> rfl

theorem Tri.below {a b c : Ω} (h : Tri a b c) : ∃ z, z < a := by
  classical
  obtain ⟨f, m, -, p, -, -⟩ := h.respond {a, b} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [h.lt.1.trans h.lt.2, h.lt.2])
  exact ⟨f a, (m a (by simp) b (by simp) h.lt.1).trans_eq (p (by simp))⟩

/-- A triple whose roof is not the next point puts a start with middle `a` above any `p < a`. -/
theorem Tri.mid {a b c d p : Ω} (h : Tri a b d) (bc : b < c) (cd : c < d) (pa : p < a) :
    ∃ z w, p < z ∧ z < a ∧ a < w ∧ Tri z a w := by
  classical
  have k := h.down bc cd.le
  obtain ⟨f, m, fx, pn, -, kp⟩ := h.respond {p, a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [pa.trans (h.lt.1.trans h.lt.2), h.lt.1.trans h.lt.2, h.lt.2, cd])
  have t := Tri.move kp k (by simp) (by simp) (by simp)
  have q := m p (by simp) a (by simp) pa
  rw [fx p (by simp) pa] at q
  rw [pn (by simp)] at t
  exact ⟨_, _, q, t.lt.1, t.lt.2, t⟩

/-- Triples whose roof is the next point compose. -/
theorem Tri.next_trans {z a a' b c : Ω} (aa : a ⋖ a') (bc : b ⋖ c) (h : Tri z a a')
    (k : Tri a b c) : Tri z b c := by
  classical
  have za := h.lt.1
  have ab := k.lt.1
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j ij j1
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa [lowEnd] using za.trans ab
  · intro i j ij j1
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa [highEnd] using bc.lt
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa [lowEnd, highEnd] using (za.trans ab).le
    · simpa [lowEnd, highEnd] using bc.lt.le
  have low : ∀ p ∈ F, p < c := by simpa [highEnd] using low
  have le (p) (hp : p ∈ insert b F) : p ≤ b := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    exacts [le_rfl, bc.le_of_lt (low p hp)]
  obtain ⟨f, fm, ff, fp, -, fk⟩ := k.respond (insert b F) fun p hp => (le p hp).trans_lt bc.lt
  have fb : f b = a := fp (by simp)
  have sub (p) (hp : p ∈ F) : p ∈ insert b F := Finset.mem_insert_of_mem hp
  have top (p) (hp : p ∈ F) : f p ≤ a := by
    rcases (le p (sub p hp)).eq_or_lt with rfl | l
    · exact fb.le
    · exact ((fm p (sub p hp) b (by simp) l).trans_eq fb).le
  have im (p) (hp : p ∈ F) := Finset.mem_image_of_mem f hp
  obtain ⟨g, gm, gf, gp, gb, gk⟩ := h.respond (F.image f) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (top p hp).trans_lt aa.lt)
  refine ⟨g ∘ f, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp q hq l => gm _ (im p hp) _ (im q hq) (fm p (sub p hp) q (sub q hq) l)
  · intro p hp l
    have l : p < z := by simpa [lowEnd] using l
    have e := ff p (sub p hp) (l.trans za)
    have q := gf (f p) (im p hp) (by rwa [e])
    simpa only [Function.comp_apply, e] using q
  · intro i hi hy
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have hy : b ∈ F := by simpa [highEnd] using hy
      have q := gp (fb ▸ im b hy)
      simpa [highEnd, lowEnd, fb] using q
    · have hy : c ∈ F := by simpa [highEnd] using hy
      exact absurd (low c hy) (lt_irrefl _)
  · intro p hp
    have : lowEnd 0 (fun _ => z) b (0 + 1) = b := by simp [lowEnd]
    rw [this]; exact (gb _ (im p hp)).trans ab
  · exact fun m u v old inF => gk m _ _
      (fk m u v old fun i hi => ⟨sub _ (inF i hi).1, sub _ (inF i hi).2⟩)
      fun i hi => ⟨im _ (inF i hi).1, im _ (inF i hi).2⟩

theorem tri_either {z w a b t d s : Ω} (row : Tri a b d) (td : t < d) (za : z < a)
    (pos : Tri z b t) (left : Tri w a s) : Tri z a s ∨ Tri w b t := by
  have k := fam_either (m := 0) (m' := 0) (u := fun _ => z) (v := fun _ => z) (u' := fun _ => w)
    (v' := fun _ => w) (t := t) (s := s) row
    (by simpa [highEnd] using pos.lt.2) (by simpa [highEnd] using td)
    (by intro _ _; simpa [lowEnd] using za) (by omega)
    (by intro _ _; simpa [lowEnd] using left.lt.1) (by omega)
    (by simpa [lowEnd] using left.lt.2)
  simpa [Tri, highEnd, lowEnd] using k (by simpa [Tri, highEnd] using pos)
    (by simpa [Tri, lowEnd] using left)

/-- A table of width-one rows on seven points that occurs in `Ω`. -/
def Occurs7 (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] (R : Fin 7 → Fin 7 → Fin 7 → Prop) :
    Prop := ∃ v : Fin 7 → Ω, StrictMono v ∧ ∀ i j k, R i j k ↔ Tri (v i) (v j) (v k)

private theorem next_of_lt {a b : Ω} (h : a < b) : ∃ z, a ⋖ z ∧ z ≤ b := by
  obtain ⟨z, az, m⟩ := wellFounded_lt.has_min {w | a < w} ⟨b, h⟩
  exact ⟨z, ⟨az, fun w aw wz => m w aw wz⟩, not_lt.mp (m b h)⟩

omit [WellFoundedLT Ω] in
private theorem inc7 {a b c d e f g : Ω} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e)
    (h5 : e < f) (h6 : f < g) : StrictMono ![a, b, c, d, e, f, g] := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  exacts [h1, h2, h3, h4, h5, h6]

/-- **No intersection-closed condition describes the width-one tables of `E`**, given nine points
all of whose triples are rows. -/
theorem no_positive_laws (X : ℕ → Ω) (inc : ∀ i j, i < j → j ≤ 8 → X i < X j)
    (all : ∀ i j k, i < j → j < k → k ≤ 8 → Tri (X i) (X j) (X k))
    (C : (Fin 7 → Fin 7 → Fin 7 → Prop) → Prop)
    (inter : ∀ R S, C R → C S → C (fun i j k => R i j k ∧ S i j k)) :
    ¬ ∀ R, Occurs7 Ω R ↔ C R := by
  intro rec
  have lt (i j) (ij : i < j) (hj : j ≤ 8) := inc i j ij hj
  obtain ⟨i, ai, ir⟩ := next_of_lt (lt 2 3 (by omega) (by omega))
  obtain ⟨j, bj, js⟩ := next_of_lt (lt 5 6 (by omega) (by omega))
  have iu := ir.trans_lt (lt 3 4 (by omega) (by omega))
  have jt := js.trans_lt (lt 6 7 (by omega) (by omega))
  have pi' : Tri (X 0) (X 2) i := (all 0 2 4 (by omega) (by omega) (by omega)).down ai.lt iu.le
  have qi : Tri (X 1) (X 2) i := (all 1 2 4 (by omega) (by omega) (by omega)).down ai.lt iu.le
  have row := all 2 5 8 (by omega) (by omega) (by omega)
  have between {z p e c : Ω} (hz : Tri z (X 2) i) (w : Tri z c e) (more : ∃ s, c < s ∧ s < e)
      (pz : p < z) : ∃ z', p < z' ∧ z' < z ∧ Tri z' (X 2) i := by
    obtain ⟨s, cs, se⟩ := more
    obtain ⟨z', y, pz', zz, zy, k⟩ := w.mid cs se pz
    obtain ⟨q, zq, qy⟩ := next_of_lt zy
    exact ⟨z', pz', zz, (k.down zq.lt qy).next_trans zq ai hz⟩
  obtain ⟨y, hy, my⟩ := wellFounded_lt.has_min {z | Tri z (X 2) i} ⟨X 0, pi'⟩
  have yq : y < X 1 := (not_lt.mp (my _ pi')).trans_lt (lt 0 1 (by omega) (by omega))
  have ny : ¬ Tri y (X 2) (X 4) := fun w => by
    obtain ⟨z, zy⟩ := Tri.below hy
    obtain ⟨z', -, l, k⟩ := between hy w ⟨i, ai.lt, iu⟩ zy
    exact my z' k l
  obtain ⟨x, ⟨px, hx⟩, mx⟩ := wellFounded_lt.has_min {z | X 0 < z ∧ Tri z (X 2) i}
    ⟨X 1, lt 0 1 (by omega) (by omega), qi⟩
  have xa : x < X 2 := hx.lt.1
  have nx : ¬ Tri x (X 5) (X 7) := fun w => by
    obtain ⟨z', l1, l2, k⟩ := between hx w
      ⟨X 6, lt 5 6 (by omega) (by omega), lt 6 7 (by omega) (by omega)⟩ px
    exact mx z' ⟨l1, k⟩ l2
  let A : Fin 7 → Ω := ![y, X 1, X 2, X 4, X 5, j, X 8]
  let B : Fin 7 → Ω := ![X 0, x, X 2, i, X 5, X 7, X 8]
  have hA : Occurs7 Ω fun a b c => Tri (A a) (A b) (A c) := ⟨A, inc7 yq (lt 1 2 (by omega) (by omega))
    (lt 2 4 (by omega) (by omega)) (lt 4 5 (by omega) (by omega)) bj.lt
    (jt.trans (lt 7 8 (by omega) (by omega))), fun _ _ _ => Iff.rfl⟩
  have hB : Occurs7 Ω fun a b c => Tri (B a) (B b) (B c) := ⟨B, inc7 px xa ai.lt
    (iu.trans (lt 4 5 (by omega) (by omega))) (lt 5 7 (by omega) (by omega))
    (lt 7 8 (by omega) (by omega)), fun _ _ _ => Iff.rfl⟩
  obtain ⟨v, mono, eq⟩ := (rec _).mpr (inter _ _ ((rec _).mp hA) ((rec _).mp hB))
  have l := (eq 1 2 3).mp ⟨all 1 2 4 (by omega) (by omega) (by omega), hx⟩
  have m := (eq 0 4 5).mp ⟨hy.next_trans ai bj (row.down bj.lt
    (jt.trans (lt 7 8 (by omega) (by omega))).le), all 0 5 7 (by omega) (by omega) (by omega)⟩
  have r := (eq 2 4 6).mp ⟨row, row⟩
  rcases tri_either r (mono (by decide : (5 : Fin 7) < 6)) (mono (by decide : (0 : Fin 7) < 2)) m l
    with h | h
  · exact ny ((eq 0 2 3).mpr h).1
  · exact nx ((eq 1 4 5).mpr h).2

/-- The hypothesis holds on a homogeneous chart. -/
theorem tri_of_chart {N : ℕ} {X : ℕ → Ω} (H : SubtleReflection.HomogFor types N X) {i j k : ℕ}
    (ij : i < j) (jk : j < k) (kN : k ≤ N) : Tri (X i) (X j) (X k) := by
  refine (chart H (n := 1) (I := fun r => if r = 0 then i else j)
    (J := fun r => if r = 0 then j else k) ?_ ?_ ?_ (by simpa using kN)).congr ?_ ?_
  · intro r s rs s1; obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 1 := by omega
    simpa using ij
  · intro r s rs s1; obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 1 := by omega
    simpa using jk
  · intro r _; split_ifs <;> omega
  · intro r hr; obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals simp [lowEnd]
  · intro r hr; obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals simp [highEnd]

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.fam_separate
#print axioms LogicUnity.CrossRepo.JointPins.fam_either
#print axioms LogicUnity.CrossRepo.JointPins.no_positive_laws

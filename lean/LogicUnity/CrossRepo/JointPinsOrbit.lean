import LogicUnity.CrossRepo.JointPins

/-! One embedding gives joint-pin rows of every width on its critical orbit.

`Mover j κ` collects what is used of an elementary embedding: it keeps rows, it fixes everything
below `κ` and moves `κ`, and finite positive facts below `j c` about points `j a` come back to facts
below `c` about the points `a`. -/
namespace LogicUnity.CrossRepo.JointPins

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

structure Mover (j : Ω → Ω) (κ : Ω) : Prop where
  mono : StrictMono j
  fix : ∀ a < κ, j a = a
  moves : κ < j κ
  keep : ∀ n x y, E n x y → E n (j ∘ x) (j ∘ y)
  back : ∀ c (F : Finset Ω), (∀ p ∈ F, p < j c) → ∃ h : Ω → Ω,
    (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧ (∀ a, j a ∈ F → h (j a) = a) ∧ (∀ p ∈ F, h p < c) ∧
      ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (h ∘ u) (h ∘ v)

variable {j : Ω → Ω} {κ : Ω}

/-- **Soundness.** An embedding gives the row from any increasing list to its image, as long as the
list starts at or below the critical point. -/
theorem Mover.row (J : Mover j κ) {n : ℕ} {x : ℕ → Ω} (inc : ∀ i k, i < k → k ≤ n → x i < x k)
    (start : x 0 ≤ κ) : E n x (j ∘ x) := by
  refine unfold_E.mpr ⟨⟨inc, fun i k ik kn => J.mono (inc i k ik kn),
    fun i _ => J.mono.le_apply⟩, fun F low => ?_⟩
  obtain ⟨h, a, b, c, d⟩ := J.back (x n) F low
  refine ⟨h, a, fun p hp l => ?_, fun i _ hi => b _ hi, c, d⟩
  have e := J.fix p (l.trans_le start)
  have := b p (by rwa [e])
  rwa [e] at this

/-- Embeddings compose; the critical point is the smaller one. -/
theorem Mover.comp {k : Ω → Ω} {μ : Ω} (J : Mover j κ) (K : Mover k μ) (le : κ ≤ μ) :
    Mover (j ∘ k) κ := by
  classical
  refine ⟨J.mono.comp K.mono, fun a h => ?_, ?_, fun n x y h => J.keep n _ _ (K.keep n _ _ h),
    fun c F low => ?_⟩
  · rw [Function.comp_apply, K.fix a (h.trans_le le), J.fix a h]
  · exact J.moves.trans_le (J.mono.monotone K.mono.le_apply)
  · obtain ⟨h, hm, hb, hc, hk⟩ := J.back (k c) F low
    have im (p) (hp : p ∈ F) := Finset.mem_image_of_mem h hp
    obtain ⟨g, gm, gb, gc, gk⟩ := K.back c (F.image h) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hc p hp)
    refine ⟨g ∘ h, fun p hp q hq l => gm _ (im p hp) _ (im q hq) (hm p hp q hq l), fun a ha => ?_,
      fun p hp => gc _ (im p hp), fun m u v old inF => gk m _ _ (hk m u v old inF)
        fun i hi => ⟨im _ (inF i hi).1, im _ (inF i hi).2⟩⟩
    have e := hb (k a) ha
    have q := gb a (e ▸ im _ ha)
    change g (h (j (k a))) = a
    rwa [e]

def orbit (j : Ω → Ω) (κ : Ω) (i : ℕ) : Ω := j^[i] κ

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem orbit_succ (i : ℕ) : orbit j κ (i + 1) = j (orbit j κ i) :=
  Function.iterate_succ_apply' j i κ

theorem Mover.orbit_mono (J : Mover j κ) : StrictMono (orbit j κ) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  induction i with
  | zero => exact J.moves
  | succ i ih => rw [orbit_succ, orbit_succ (i + 1)]; exact J.mono ih

/-- Points on which both lists agree can be put in front of a row. -/
theorem E.params {n r : ℕ} {x y : ℕ → Ω} (rn : r ≤ n) (same : ∀ i < r, x i = y i)
    (inc : ∀ i k, i < k → k ≤ n → x i < x k)
    (h : E (n - r) (fun i => x (r + i)) (fun i => y (r + i))) : E n x y := by
  suffices H : ∀ s ≤ r, E (n - (r - s)) (fun i => x (r - s + i)) (fun i => y (r - s + i)) by
    simpa using H r le_rfl
  intro s
  induction s with
  | zero => intro _; simpa using h
  | succ s ih =>
    intro sr
    have p := (ih (by omega)).param (p := x (r - (s + 1))) (inc _ _ (by omega) (by omega))
    have e : n - (r - s) + 1 = n - (r - (s + 1)) := by omega
    rw [e] at p
    refine p.congr (fun i _ => ?_) fun i _ => ?_
    · cases i with
      | zero => simp [cons]
      | succ i => simp only [cons]; congr 1; omega
    · cases i with
      | zero => simp only [cons, Nat.add_zero]; exact same _ (by omega)
      | succ i => simp only [cons]; congr 1; omega

/-- Move every orbit point from the `r`-th entry on by one place. -/
theorem Mover.raise (J : Mover j κ) {n r : ℕ} {I : ℕ → ℕ}
    (inc : ∀ i k, i < k → k ≤ n → I i < I k) (rn : r ≤ n) :
    E n (orbit j κ ∘ I) (orbit j κ ∘ fun i => if i < r then I i else I i + 1) := by
  have om := J.orbit_mono
  refine E.params rn (fun i hi => by simp [hi]) (fun i k ik kn => om (inc i k ik kn)) ?_
  let x (i : ℕ) : Ω := orbit j κ (I (r + i) - I r)
  have ge (i) (hi : i ≤ n - r) : I r ≤ I (r + i) := by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    exacts [le_rfl, (inc _ _ (by omega) (by omega)).le]
  have base : E (n - r) x (j ∘ x) := J.row
    (fun i k ik kn => om (by
      have := inc (r + i) (r + k) (by omega) (by omega)
      have := ge i (by omega)
      omega)) (by simp [x, orbit])
  have far : ∀ m, E (n - r) (j^[m] ∘ x) (j^[m] ∘ (j ∘ x)) := by
    intro m
    induction m with
    | zero => exact base
    | succ m ih =>
      exact (J.keep _ _ _ ih).congr (fun i _ => (Function.iterate_succ_apply' j m _).symm)
        fun i _ => (Function.iterate_succ_apply' j m _).symm
  refine (far (I r)).congr (fun i hi => ?_) fun i hi => ?_
  · simp only [x, orbit, Function.comp_apply, ← Function.iterate_add_apply]
    rw [Nat.add_sub_cancel' (ge i hi)]
  · simp only [x, orbit, Function.comp_apply, ← Function.iterate_succ_apply' j,
      ← Function.iterate_add_apply]
    rw [if_neg (by omega), show I r + (I (r + i) - I r).succ = I (r + i) + 1 by
      have := ge i hi; omega]

/-- **All rows of the orbit whose points move by nondecreasing amounts**, at every width. -/
theorem Mover.orbit_rows (J : Mover j κ) {n : ℕ} {K : ℕ → ℕ} :
    ∀ (D : ℕ) {I : ℕ → ℕ}, (∀ i k, i < k → k ≤ n → I i < I k) → (∀ i ≤ n, I i ≤ K i) →
      (∀ i k, i ≤ k → k ≤ n → K i - I i ≤ K k - I k) → K n - I n = D →
      E n (orbit j κ ∘ I) (orbit j κ ∘ K) := by
  intro D
  induction D with
  | zero =>
    intro I inc le grow e
    refine (E.refl (n := n) (x := orbit j κ ∘ I)
      fun i k ik kn => J.orbit_mono (inc i k ik kn)).congr (fun _ _ => rfl) fun i hi => ?_
    have := grow i n hi le_rfl
    have := le i hi
    simp only [Function.comp_apply]; congr 1; omega
  | succ D ih =>
    intro I inc le grow e
    classical
    have ex : ∃ r, r ≤ n ∧ I r < K r := ⟨n, le_rfl, by omega⟩
    obtain ⟨rn, rlt⟩ := Nat.find_spec ex
    set r := Nat.find ex
    have before (i) (hi : i < r) : I i = K i := by
      have := Nat.find_min ex hi
      push Not at this
      exact le_antisymm (le i (by omega)) (this (by omega))
    have after (i) (ri : r ≤ i) (hi : i ≤ n) : I i < K i := by
      have := grow r i ri hi
      have := le i hi
      omega
    refine (J.raise inc rn).comp (ih (fun i k ik kn => ?_) (fun i hi => ?_) (fun i k ik kn => ?_) ?_)
    · have := inc i k ik kn
      split_ifs <;> omega
    · split_ifs with c
      exacts [le i hi, after i (by omega) hi]
    · have g := grow i k ik kn
      split_ifs with c d
      · exact g
      · rw [before i c]; omega
      · omega
      · omega
    · rw [if_neg (by omega)]; omega

/-- **The orbit is a path for any number of joint pins.** -/
theorem Mover.path (J : Mover j κ) (k N : ℕ) : Path k N (orbit j κ) :=
  ⟨fun _ _ ik _ => J.orbit_mono ik, fun i _ =>
    J.orbit_rows (I := fun r => i + r) (K := fun r => i + 1 + r) 1
      (by intros; omega) (by intros; omega) (by intros; omega) (by omega)⟩

/-- So the critical point is never the least start of a path with `k` pins. -/
theorem Mover.not_least (J : Mover j κ) (k N : ℕ) (kN : k + 2 ≤ N) :
    ∃ Y : ℕ → Ω, Path k N Y ∧ Y 0 < κ :=
  (J.path k N).smaller kN ((J.path (k + 1) (k + 2)).2 0 (by omega))

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.Mover.row
#print axioms LogicUnity.CrossRepo.JointPins.Mover.orbit_rows
#print axioms LogicUnity.CrossRepo.JointPins.Mover.not_least

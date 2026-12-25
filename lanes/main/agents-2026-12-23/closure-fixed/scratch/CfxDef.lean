import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpAct

/-!
# The second closure for moving maps: the points that are fixed with y

* `Fixed y z`: z ≤ y, and each mover that fixes y fixes z. `fixed_iff`: this says y = z + n for a natural number n.
* `determined_iff`: for a finite set S these are the points that are fixed by each mover that fixes S point by point.
* `ClF S`: **S is closed under this.** `clF_hull`: finite sets have finite hulls. `clF_new`: 0, ω·2 is closed in this sense and not under `Stop`. `clF_tuple`: a finite `Cl`-closed set is
  `ClF`-closed iff its first point is 0 or a limit.
* `clB_hull`: finite sets have finite hulls for both closures together.
* `Keeps g`: g keeps and reflects which finite partial maps belong to a mover. `scales_of`: with `Keeps`, a map that takes closed pairs to closed pairs is an embedding of `mrp`.
-/

namespace LogicUnity.CrossRepo.MainBenchCfx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}}

/-- z does not move if y does not move. -/
def Fixed (y z : Iio α) : Prop := z ≤ y ∧ ∀ σ : Iio α → Ordinal.{u}, Mover σ → σ y = y → σ z = z

/-- **It says that y = z + n for a natural number n.** -/
theorem fixed_iff {y z : Iio α} : Fixed y z ↔ ∃ n : ℕ, (z : Ordinal.{u}) + n = y := by
  constructor
  · rintro ⟨h, H⟩
    rcases h.lt_or_eq with h | rfl
    · have e : (z : Ordinal.{u}) + (y - z) = y := Ordinal.add_sub_cancel_of_le h.le
      rcases lt_or_ge ((y : Ordinal.{u}) - z) ω with l | l
      · obtain ⟨n, hn⟩ := lt_omega0.mp l
        exact ⟨n, by rw [← hn]; exact e⟩
      · obtain ⟨σ, hσ, e1, e2⟩ := (move_two h (z := z + 1) (z' := y)).mpr ⟨le_self_add, by rw [add_assoc, one_add_of_omega0_le l, e]⟩
        have := H σ hσ e2
        rw [e1] at this
        exact absurd this (lt_add_of_pos_right _ one_pos).ne'
    · exact ⟨0, by simp⟩
  · rintro ⟨n, hn⟩
    refine ⟨Subtype.coe_le_coe.mp (hn ▸ le_self_add), fun σ hσ e => ?_⟩
    have h : z ≤ y := Subtype.coe_le_coe.mp (hn ▸ le_self_add)
    have d : (y : Ordinal.{u}) - z = n := by rw [← hn, Ordinal.add_sub_cancel]
    have g := mover_gap hσ h
    rw [d, e, ← hn] at g
    exact le_antisymm ((Ordinal.add_le_add_iff_right n).mp g) (mover_ge hσ z)

/-- Closed under this. -/
def ClF (S : Set (Iio α)) : Prop := ∀ y ∈ S, ∀ z, Fixed y z → z ∈ S

theorem below_fin (y : Ordinal.{u}) : {z : Ordinal.{u} | ∃ n : ℕ, z + n = y}.Finite := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    by_cases c : ∃ y', y = y' + 1
    · obtain ⟨y', rfl⟩ := c
      refine ((ih y' (lt_add_of_pos_right _ one_pos)).insert (y' + 1)).subset ?_
      rintro z ⟨n, hn⟩
      cases n with
      | zero => exact .inl (by simpa using hn)
      | succ n =>
        refine .inr ⟨n, ?_⟩
        rw [Nat.cast_succ, ← add_assoc] at hn
        have := (Ordinal.add_le_add_iff_right 1 (a := z + n) (b := y')).mp (by simpa using hn.le)
        exact le_antisymm this ((Ordinal.add_le_add_iff_right 1).mp (by simpa using hn.ge))
    · refine (Set.finite_singleton y).subset ?_
      rintro z ⟨n, hn⟩
      cases n with
      | zero => simpa using hn
      | succ n => exact absurd ⟨z + n, by rw [← hn, Nat.cast_succ, add_assoc]⟩ c

/-- **Finite sets have finite closed sets around them.** -/
theorem clF_hull (F : Set (Iio α)) (hF : F.Finite) : ∃ S : Set (Iio α), S.Finite ∧ ClF S ∧ F ⊆ S ∧ ∀ S', ClF S' → F ⊆ S' → S ⊆ S' := by
  refine ⟨{z | ∃ y ∈ F, Fixed y z}, ?_, ?_, fun y hy => ⟨y, hy, fixed_iff.mpr ⟨0, by simp⟩⟩, fun S' h1 h2 z ⟨y, hy, k⟩ => h1 y (h2 hy) z k⟩
  · have : {z | ∃ y ∈ F, Fixed y z} = ⋃ y ∈ F, {z : Iio α | Fixed y z} := by ext z; simp
    rw [this]
    refine hF.biUnion fun y _ => Set.Finite.of_finite_image (f := Subtype.val) ((below_fin y).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨z, hz, rfl⟩; exact fixed_iff.mp hz
  · rintro z ⟨y, hy, k⟩ w hw
    obtain ⟨n, hn⟩ := fixed_iff.mp k
    obtain ⟨m, hm⟩ := fixed_iff.mp hw
    exact ⟨y, hy, fixed_iff.mpr ⟨m + n, by rw [Nat.cast_add, ← add_assoc, hm, hn]⟩⟩

/-- The set 0, ω·2 is closed in this sense and not under `Stop`. -/
theorem clF_new {x y : Iio α} (hx : (x : Ordinal.{u}) = 0) (hy : (y : Ordinal.{u}) = ω + ω) : ClF ({x, y} : Set (Iio α)) ∧ ¬ Cl ({x, y} : Set (Iio α)) := by
  have l : x < y := Subtype.coe_lt_coe.mp (by rw [hx, hy]; exact omega0_pos.trans_le le_self_add)
  constructor
  · rintro w hw z k
    obtain ⟨n, hn⟩ := fixed_iff.mp k
    rcases hw with rfl | rfl
    · rw [hx] at hn
      exact .inl (Subtype.ext ((nonpos_iff_eq_zero.mp (hn ▸ le_self_add)).trans hx.symm))
    · cases n with
      | zero => exact .inr (Subtype.ext (by simpa using hn))
      | succ n =>
        have lim : Order.IsSuccLimit ((ω : Ordinal.{u}) + ω) := isSuccLimit_add _ isSuccLimit_omega0
        rw [hy] at hn
        have : (z : Ordinal.{u}) + n < ω + ω := by rw [← hn, Nat.cast_succ, ← add_assoc]; exact lt_add_of_pos_right _ one_pos
        have := lim.succ_lt this
        rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_succ, hn] at this
        exact absurd this (lt_irrefl _)
  · intro c
    have := c x (.inl rfl) y (.inr rfl) l ⟨stp x y, (stp_le l).trans_lt y.2⟩ ((stop_iff l).mpr rfl)
    have s : stp (x : Ordinal.{u}) y = ω := by
      have lg : log ω ((ω : Ordinal.{u}) + ω) = 1 := by
        have ne : (ω : Ordinal.{u}) + ω ≠ 0 := (omega0_pos.trans_le le_self_add).ne'
        refine le_antisymm (Order.lt_succ_iff.mp ((lt_opow_iff_log_lt one_lt_omega0 ne).mp ?_)) ((opow_le_iff_le_log one_lt_omega0 ne).mp (by rw [opow_one]; exact le_self_add))
        have : (ω : Ordinal.{u}) < ω ^ (Order.succ (1 : Ordinal.{u})) := by
          conv_lhs => rw [← opow_one ω]
          exact (opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_succ _)
        exact isPrincipal_add_omega0_opow _ this this
      rw [stp, hx, hy, Ordinal.sub_zero, lg, opow_one, zero_add]
    rcases this with e | e
    · have q : stp (x : Ordinal.{u}) y = x := congrArg Subtype.val e
      rw [s, hx] at q; exact omega0_pos.ne' q
    · have q : stp (x : Ordinal.{u}) y = y := congrArg Subtype.val e
      rw [s, hy] at q; exact (lt_add_of_pos_right ω omega0_pos).ne q

/-- **The points determined by a finite set**: they are fixed by each mover that fixes the set point by point. -/
theorem determined_iff {S : Set (Iio α)} (hS : S.Finite) (z : Iio α) :
    (∀ σ : Iio α → Ordinal.{u}, Mover σ → (∀ y ∈ S, σ y = y) → σ z = z) ↔ ∃ y ∈ S, Fixed y z := by
  constructor
  · intro H
    by_contra c
    push Not at c
    have := hS.to_subtype
    obtain ⟨σ, hσ, K⟩ := (move_iff (κ := Option S) (fun k => k.elim z Subtype.val) (fun k => k.elim ((z : Ordinal.{u}) + 1) fun y => (y.1 : Ordinal.{u}))).mpr (by
      rintro (_ | ⟨y, hy⟩)
      · refine ⟨le_self_add, ?_⟩
        rintro (_ | ⟨y, hy⟩) l
        · change (z : Ordinal.{u}) + 1 + (z - z) ≤ z + 1; rw [Ordinal.sub_self, add_zero]
        · change (z : Ordinal.{u}) + 1 + (y - z) ≤ y
          have l : z ≤ y := l
          have e : (z : Ordinal.{u}) + (y - z) = y := Ordinal.add_sub_cancel_of_le l
          have b : (ω : Ordinal.{u}) ≤ y - z := by
            by_contra q
            obtain ⟨n, hn⟩ := lt_omega0.mp (not_le.mp q)
            exact c y hy (fixed_iff.mpr ⟨n, by rw [← hn]; exact e⟩)
          rw [add_assoc, one_add_of_omega0_le b, e]
      · refine ⟨le_rfl, ?_⟩
        rintro (_ | ⟨y', hy'⟩) l
        · change (y : Ordinal.{u}) + (z - y) ≤ z + 1
          rw [Ordinal.add_sub_cancel_of_le (show (y : Ordinal.{u}) ≤ z from l)]; exact le_self_add
        · exact (Ordinal.add_sub_cancel_of_le (show (y : Ordinal.{u}) ≤ y' from l)).le)
    have h1 := K none
    have h2 := H σ hσ fun y hy => K (some ⟨y, hy⟩)
    have h1 : σ z = z + 1 := h1
    rw [h2] at h1
    exact (lt_add_of_pos_right (z : Ordinal.{u}) one_pos).ne h1
  · rintro ⟨y, hy, k⟩ σ hσ H
    exact k.2 σ hσ (H y hy)

/-- 0 or a limit: no natural number can be taken away. -/
def Lz (o : Ordinal.{u}) : Prop := ∀ (z : Ordinal.{u}) (n : ℕ), z + n = o → n = 0

theorem lz_zero : Lz (0 : Ordinal.{u}) := fun z n h => by
  have : (n : Ordinal.{u}) ≤ 0 := h ▸ le_add_self
  exact_mod_cast nonpos_iff_eq_zero.mp this

theorem lz_pow (x : Ordinal.{u}) {ε : Ordinal.{u}} (h : ε ≠ 0) : Lz (x + ω ^ ε) := fun z n e => by
  cases n with
  | zero => rfl
  | succ n =>
    have lim : Order.IsSuccLimit (x + ω ^ ε) := isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 h)
    have l : z + n < x + ω ^ ε := by rw [← e, Nat.cast_succ, ← add_assoc]; exact lt_add_of_pos_right _ one_pos
    have := lim.succ_lt l
    rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_succ, e] at this
    exact absurd this (lt_irrefl _)

/-- Points between z and y are fixed with y if z is. -/
theorem Fixed.mid {y z w : Iio α} (h : Fixed y z) (a : z ≤ w) (b : w ≤ y) : Fixed y w := by
  obtain ⟨n, hn⟩ := fixed_iff.mp h
  have e : (z : Ordinal.{u}) + (w - z) = w := Ordinal.add_sub_cancel_of_le a
  have e' : (w : Ordinal.{u}) + (y - w) = y := Ordinal.add_sub_cancel_of_le b
  have s : (n : Ordinal.{u}) = (w - z) + (y - w) := by
    rw [← add_right_inj (z : Ordinal.{u}), hn, ← add_assoc, e, e']
  obtain ⟨m, hm⟩ := lt_omega0.mp ((s ▸ le_add_self : (y : Ordinal.{u}) - w ≤ n).trans_lt (natCast_lt_omega0 n))
  exact fixed_iff.mpr ⟨m, by rw [← hm]; exact e'⟩

/-- A set that is closed under both. -/
def ClB (S : Set (Iio α)) : Prop := Cl S ∧ ClF S

/-- **A finite closed set is closed under `Fixed` iff its first point is 0 or a limit.** -/
theorem clF_tuple {n : ℕ} {x : Fin n → Iio α} (hx : StrictMono x) (c : Cl (Set.range x)) : ClF (Set.range x) ↔ ∀ h : 0 < n, Lz (x ⟨0, h⟩ : Ordinal.{u}) := by
  constructor
  · intro H h z k e
    obtain ⟨⟨i, hi⟩, ei⟩ := H _ ⟨⟨0, h⟩, rfl⟩ ⟨z, (e ▸ le_self_add : z ≤ x ⟨0, h⟩).trans_lt (x _).2⟩ (fixed_iff.mpr ⟨k, e⟩)
    have a : x ⟨0, h⟩ ≤ x ⟨i, hi⟩ := hx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i))
    rw [ei] at a
    have a : (x ⟨0, h⟩ : Ordinal.{u}) ≤ z := a
    rw [← e] at a
    have : (k : Ordinal.{u}) ≤ 0 := (add_le_add_iff_left z).mp (by rwa [add_zero])
    exact_mod_cast nonpos_iff_eq_zero.mp this
  · intro H
    have key : ∀ j (hj : j < n) (z : Iio α) (k : ℕ), (z : Ordinal.{u}) + k = x ⟨j, hj⟩ → z ∈ Set.range x := by
      intro j
      induction j with
      | zero => intro hj z k e; exact ⟨⟨0, hj⟩, Subtype.ext (by have := H hj z k e; subst this; simpa using e.symm)⟩
      | succ j ih =>
        intro hj z k e
        obtain ⟨ε, q⟩ := tight_iff.mp ((cl_tuple hx).mp c j hj)
        by_cases z0 : ε = 0
        · cases k with
          | zero => exact ⟨_, Subtype.ext (by simpa using e.symm)⟩
          | succ k =>
            rw [q, z0, opow_zero, Nat.cast_succ, ← add_assoc] at e
            exact ih (by omega) z k (le_antisymm ((Ordinal.add_le_add_iff_right 1).mp (by simpa using e.le)) ((Ordinal.add_le_add_iff_right 1).mp (by simpa using e.ge)))
        · have := lz_pow (x ⟨j, by omega⟩ : Ordinal.{u}) z0 z k (by rw [e, q])
          subst this
          exact ⟨_, Subtype.ext (by simpa using e.symm)⟩
    rintro _ ⟨⟨j, hj⟩, rfl⟩ z k
    obtain ⟨m, hm⟩ := fixed_iff.mp k
    exact key j hj z m hm

/-- **Finite sets have finite hulls for both closures together.** -/
theorem clB_hull (F : Set (Iio α)) (hF : F.Finite) : ∃ S : Set (Iio α), S.Finite ∧ ClB S ∧ F ⊆ S ∧ ∀ S', ClB S' → F ⊆ S' → S ⊆ S' := by
  obtain ⟨F', f1, f2, f3, f4⟩ := clF_hull F hF
  obtain ⟨S, s1, s2, s3, s4⟩ := exists_hull F' f1
  refine ⟨S, s1, ⟨s2, ?_⟩, f3.trans s3, fun S' h1 h2 => s4 S' h1.1 (f4 S' h1.2 h2)⟩
  obtain ⟨n, x, hx, rfl⟩ := exists_tuple s1
  refine (clF_tuple hx s2).mpr fun h z k e => ?_
  -- the first point is in F'
  have m : x ⟨0, h⟩ ∈ F' := by
    have up := s4 {w | ∃ y ∈ F', y ≤ w} (fun a ⟨y, hy, l⟩ b _ ab w hw => ⟨y, hy, l.trans hw.1.1⟩) (fun y hy => ⟨y, hy, le_rfl⟩) ⟨⟨0, h⟩, rfl⟩
    obtain ⟨y, hy, l⟩ := up
    obtain ⟨⟨i, hi⟩, rfl⟩ := s3 hy
    have : x ⟨0, h⟩ = x ⟨i, hi⟩ := le_antisymm (hx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i))) l
    rwa [this]
  have lz : z < α := (e ▸ le_self_add : z ≤ x ⟨0, h⟩).trans_lt (x _).2
  obtain ⟨⟨i, hi⟩, ei⟩ := s3 (f2 _ m ⟨z, lz⟩ (fixed_iff.mpr ⟨k, e⟩))
  have a : x ⟨0, h⟩ ≤ x ⟨i, hi⟩ := hx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i))
  rw [ei] at a
  have a : (x ⟨0, h⟩ : Ordinal.{u}) ≤ z := a
  rw [← e] at a
  have : (k : Ordinal.{u}) ≤ 0 := (add_le_add_iff_left z).mp (by rwa [add_zero])
  exact_mod_cast nonpos_iff_eq_zero.mp this

/-! ### Maps that keep the facts about movers -/

/-- g keeps and reflects which finite partial maps from points to points belong to a mover. -/
def Keeps (g : Iio α → Iio β) : Prop := ∀ (n : ℕ) (x y : Fin n → Iio α),
  (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ c, σ (x c) = y c) ↔ ∃ σ : Iio β → Ordinal.{u}, Mover σ ∧ ∀ c, σ (g (x c)) = g (y c)

theorem Keeps.le {g : Iio α → Iio β} (k : Keeps g) (x y : Iio α) : x ≤ y ↔ g x ≤ g y := by
  have := k 1 (fun _ => x) (fun _ => y)
  rw [move_iff, move_iff] at this
  simpa [Ordinal.sub_self] using this

theorem Keeps.dist {g : Iio α → Iio β} (k : Keeps g) {x x' y y' : Iio α} (h : x < x') (l : x ≤ y) :
    (y : Ordinal.{u}) + (x' - x) ≤ y' ↔ (g y : Ordinal.{u}) + (g x' - g x) ≤ g y' := by
  have mono : StrictMono g := fun _ _ ab => lt_of_not_ge fun q => absurd ((k.le _ _).mpr q) (not_le.mpr ab)
  have := k 2 ![x, x'] ![y, y']
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [move_two h, move_two (mono h)] at this
  constructor
  · intro q; exact (this.mp ⟨l, q⟩).2
  · intro q; exact (this.mpr ⟨(k.le _ _).mp l, q⟩).2

theorem keeps_mono {g : Iio α → Iio β} (k : Keeps g) : StrictMono g := fun _ _ ab => lt_of_not_ge fun q => absurd ((k.le _ _).mpr q) (not_le.mpr ab)

/-- A pair is closed iff it is tight. -/
theorem cl_pair {x y : Iio α} (h : x < y) : Cl ({x, y} : Set (Iio α)) ↔ ∃ ε : Ordinal.{u}, (y : Ordinal.{u}) = x + ω ^ ε := by
  have m : StrictMono ![x, y] := by
    intro i j ij; fin_cases i <;> fin_cases j <;> simp_all
  have := cl_tuple m
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at this
  rw [this, ← tight_iff]
  constructor
  · intro H; exact H 0 (by omega)
  · intro H i hi; obtain rfl : i = 0 := by omega
    exact H

/-- **The embeddings without powers of ω**: g keeps and reflects movers and takes closed pairs to closed pairs. -/
theorem scales_of {g : Iio α → Iio β} (k : Keeps g) (c : ∀ x y : Iio α, x < y → Cl ({x, y} : Set (Iio α)) → Cl ({g x, g y} : Set (Iio β))) : Scales g := by
  classical
  have mono := keeps_mono k
  -- the steps
  have st (x : Iio α) (ε : Ordinal.{u}) (H : (x : Ordinal.{u}) + ω ^ ε < α) : ∃ e : Ordinal.{u}, (g ⟨x + ω ^ ε, H⟩ : Ordinal.{u}) = g x + ω ^ e := by
    have l : x < ⟨x + ω ^ ε, H⟩ := Subtype.coe_lt_coe.mp (lt_add_pw _ _)
    exact (cl_pair (mono l)).mp (c _ _ l ((cl_pair l).mpr ⟨ε, rfl⟩))
  have inj {a b : Ordinal.{u}} : (ω : Ordinal.{u}) ^ a ≤ ω ^ b ↔ a ≤ b := opow_le_opow_iff_right one_lt_omega0
  have z0 {ε : Ordinal.{u}} (H : ω ^ ε < α) : (0 : Ordinal.{u}) < α := (pw_pos ε).trans H
  -- the exponents at 0
  let h (ε : Ordinal.{u}) : Ordinal.{u} := if H : ω ^ ε < α then (st ⟨0, z0 H⟩ ε (by simpa using H)).choose else 0
  have h0 {ε : Ordinal.{u}} (H : ω ^ ε < α) : (g ⟨ω ^ ε, H⟩ : Ordinal.{u}) = g ⟨0, z0 H⟩ + ω ^ h ε := by
    have := (st ⟨0, z0 H⟩ ε (by simpa using H)).choose_spec
    simp only [h, H, dif_pos]
    rw [← this]; congr 2; exact Subtype.ext (zero_add _).symm
  have pos {ε : Ordinal.{u}} (H : ω ^ ε < α) : (⟨0, z0 H⟩ : Iio α) < ⟨ω ^ ε, H⟩ := Subtype.mk_lt_mk.mpr (pw_pos ε)
  refine ⟨h, fun ε hε ε' hε' l => ?_, fun x ε H => ?_⟩
  · have hε : ω ^ ε < α := hε
    have hε' : ω ^ ε' < α := hε'
    have d := (k.dist (pos hε') (le_refl (⟨0, z0 hε⟩ : Iio α)) (y' := ⟨ω ^ ε, hε⟩)).not
    simp only [Ordinal.sub_zero, zero_add] at d
    rw [h0 hε, h0 hε', Ordinal.add_sub_cancel, add_le_add_iff_left, inj, inj] at d
    exact not_le.mp (d.mp (not_le.mpr l))
  · have small : ω ^ ε < α := step_small H
    obtain ⟨e, he⟩ := st x ε H
    rw [he]; congr 2
    by_cases c1 : (x : Ordinal.{u}) < ω ^ ε
    · -- x + ω^ε = ω^ε
      have e1 : (x : Ordinal.{u}) + ω ^ ε = ω ^ ε := pw_absorb c1 le_rfl
      have e2 : (g ⟨x + ω ^ ε, H⟩ : Ordinal.{u}) = g ⟨ω ^ ε, small⟩ := by congr 2; exact Subtype.ext e1
      rw [he, h0 small] at e2
      have l0 : (g ⟨0, z0 small⟩ : Ordinal.{u}) ≤ g x := mono.monotone (Subtype.mk_le_mk.mpr zero_le)
      have l1 : (g x : Ordinal.{u}) < g ⟨ω ^ ε, small⟩ := mono (Subtype.mk_lt_mk.mpr c1)
      obtain ⟨d, hd⟩ := exists_add_of_le l0
      rw [h0 small, hd] at l1
      have dl := (add_lt_add_iff_left _).mp l1
      rw [hd, add_assoc] at e2
      have e2 := add_left_cancel e2
      refine le_antisymm (inj.mp (e2 ▸ le_add_self)) (not_lt.mp fun q => ?_)
      have := isPrincipal_add_omega0_opow (h ε) dl ((opow_lt_opow_iff_right one_lt_omega0).mpr q)
      exact absurd e2 this.ne
    · have c1 := not_lt.mp c1
      -- 0, ω^ε, ω^ε·2
      have H2 : ω ^ ε + ω ^ ε < α := (add_le_add_left c1 _).trans_lt H
      obtain ⟨e', he'⟩ := st ⟨ω ^ ε, small⟩ ε H2
      have g2 : (g ⟨ω ^ ε + ω ^ ε, H2⟩ : Ordinal.{u}) = g ⟨0, z0 small⟩ + (ω ^ h ε + ω ^ e') := by rw [he', h0 small, add_assoc]
      have x0 : (⟨0, z0 small⟩ : Iio α) ≤ x := Subtype.mk_le_mk.mpr zero_le
      have xw : (⟨ω ^ ε, small⟩ : Iio α) ≤ x := c1
      have d1 := (k.dist (pos small) x0 (y' := ⟨x + ω ^ ε, H⟩)).mp (by simp)
      rw [he, h0 small, Ordinal.add_sub_cancel, add_le_add_iff_left, inj] at d1
      have d2 := (k.dist (x := ⟨ω ^ ε, small⟩) (x' := ⟨ω ^ ε + ω ^ ε, H2⟩) (Subtype.mk_lt_mk.mpr (lt_add_pw _ _)) xw (y' := ⟨x + ω ^ ε, H⟩)).mp (by simp [Ordinal.add_sub_cancel])
      rw [he, he', Ordinal.add_sub_cancel, add_le_add_iff_left, inj] at d2
      have d3 := (k.dist (x := ⟨0, z0 small⟩) (x' := ⟨ω ^ ε + ω ^ ε, H2⟩) (Subtype.mk_lt_mk.mpr ((pw_pos ε).trans_le le_self_add)) x0 (y' := ⟨x + ω ^ ε, H⟩)).not.mp (by
        simp only [Ordinal.sub_zero, not_le]
        exact (add_lt_add_iff_left _).mpr (lt_add_of_pos_right _ (pw_pos ε)))
      rw [he, g2, Ordinal.add_sub_cancel, add_le_add_iff_left] at d3
      refine le_antisymm (not_lt.mp fun q => d3 ?_) d1
      rcases d2.lt_or_eq with r | r
      · exact (isPrincipal_add_omega0_opow e ((opow_lt_opow_iff_right one_lt_omega0).mpr q) ((opow_lt_opow_iff_right one_lt_omega0).mpr r)).le
      · rw [r]; exact (pw_absorb ((opow_lt_opow_iff_right one_lt_omega0).mpr q) le_rfl).le

end LogicUnity.CrossRepo.MainBenchCfx

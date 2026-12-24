import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpSub
/-! audit-movers, part A: the closure of `mover-rep` and other closures; what characterizes the embeddings. Scratch, not a library module. -/
namespace AuditMovers
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
set_option autoImplicit false
universe u v
variable {α β : Ordinal.{u}}

/-- Maps of α into itself give the same movers that fix y, for points z ≤ y. -/
theorem self_iff {x y z : Iio α} (hz : z ≤ y) (h : x < y) :
    (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ y = y) ↔ ∃ τ : Iio α → Iio α, StrictMono τ ∧ τ x = z ∧ τ y = y := by
  classical
  constructor
  · rintro ⟨σ, hσ, e1, e2⟩
    have b (w : Iio α) (hw : w ≤ y) : σ w ≤ y := e2 ▸ hσ.monotone hw
    refine ⟨fun w => if hw : w ≤ y then ⟨σ w, (b w hw).trans_lt y.2⟩ else w, fun w w' l => ?_, ?_, ?_⟩
    · by_cases c' : w' ≤ y
      · have c : w ≤ y := l.le.trans c'
        simp only [c, c', dif_pos]; exact Subtype.mk_lt_mk.mpr (hσ l)
      · by_cases c : w ≤ y
        · simp only [c, c', dif_pos, dif_neg, not_false_eq_true]
          exact Subtype.coe_lt_coe.mp ((b w c).trans_lt (Subtype.coe_lt_coe.mpr (not_le.mp c')))
        · simp only [c, c', dif_neg, not_false_eq_true]; exact l
    · simp only [h.le, dif_pos]; exact Subtype.ext e1
    · simp only [le_refl, dif_pos]; exact Subtype.ext e2
  · rintro ⟨τ, hτ, rfl, e⟩
    exact ⟨fun w => τ w, fun w w' l => hτ l, rfl, congrArg Subtype.val e⟩

/-- `Stop` with maps α → α. -/
theorem stop_self {x y z : Iio α} (h : x < y) : Stop x y z ↔ IsLeast {z : Iio α | x ≤ z ∧ z ≤ y ∧ ¬ ∃ τ : Iio α → Iio α, StrictMono τ ∧ τ x = z ∧ τ y = y} z := by
  have : {z : Iio α | x ≤ z ∧ z ≤ y ∧ ¬ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ y = y} =
      {z : Iio α | x ≤ z ∧ z ≤ y ∧ ¬ ∃ τ : Iio α → Iio α, StrictMono τ ∧ τ x = z ∧ τ y = y} := by
    ext z; exact and_congr_right fun _ => and_congr_right fun h2 => not_congr (self_iff h2 h)
  rw [Stop, this]

/-- The other closure: if x goes to x', add the first point where y can go. -/
def ClI (S : Set (Iio α)) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, x < y → x ≤ x' → ∀ z : Iio α,
  IsLeast {w : Ordinal.{u} | ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = x' ∧ σ y = w} z → z ∈ S

/-- **For α closed under addition its finite closed sets have at most one point.** -/
theorem clI_small (ha : IsPrincipal (· + ·) α) {S : Set (Iio α)} (f : S.Finite) (c : ClI S) : S.Subsingleton := by
  intro x hx y hy
  by_contra ne
  wlog l : x < y generalizing x y
  · exact this hy hx (Ne.symm ne) (lt_of_le_of_ne (not_lt.mp l) (Ne.symm ne))
  obtain ⟨m, hm, mx⟩ := f.exists_maximal ⟨x, hx⟩
  have mx' {w} (hw : w ∈ S) : w ≤ m := by
    rcases le_total w m with q | q; exacts [q, mx hw q]
  have lt : (m : Ordinal.{u}) + (y - x) < α := ha m.2 ((Ordinal.sub_le_self _ _).trans_lt y.2)
  have := c x hx y hy m hm l (mx' hx) ⟨_, lt⟩ ⟨(move_two l).mpr ⟨mx' hx, le_rfl⟩, fun w hw => ((move_two l).mp hw).2⟩
  have := mx' this
  have p : (0 : Ordinal.{u}) < y - x := pos_iff_ne_zero.mpr (sub_pos' l)
  exact absurd (Subtype.coe_le_coe.mpr this) (not_le.mpr (lt_add_of_pos_right _ p))

/-! ### A third closure: the points that are fixed with y -/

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

/-- g keeps and reflects which finite partial maps from points to points belong to a mover. -/
def Keeps (g : Iio α → Iio β) : Prop := ∀ (n : ℕ) (x y : Fin n → Iio α),
  (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ c, σ (x c) = y c) ↔ ∃ σ : Iio β → Ordinal.{u}, Mover σ ∧ ∀ c, σ (g (x c)) = g (y c)

theorem Keeps.le {g : Iio α → Iio β} (k : Keeps g) (x y : Iio α) : x ≤ y ↔ g x ≤ g y := by
  have := k 1 (fun _ => x) (fun _ => y)
  rw [move_iff, move_iff] at this
  simpa [Ordinal.sub_self] using this

theorem Keeps.dist {g : Iio α → Iio β} (k : Keeps g) {x x' y y' : Iio α} (h : x < x') (l : x ≤ y) :
    (y : Ordinal.{u}) + (x' - x) ≤ y' ↔ (g y : Ordinal.{u}) + (g x' - g x) ≤ g y' := by
  have mono : StrictMono g := fun a b ab => lt_of_not_ge fun q => absurd ((k.le _ _).mpr q) (not_le.mpr ab)
  have := k 2 ![x, x'] ![y, y']
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [move_two h, move_two (mono h)] at this
  constructor
  · intro q; exact (this.mp ⟨l, q⟩).2
  · intro q; exact (this.mpr ⟨(k.le _ _).mp l, q⟩).2

theorem keeps_mono {g : Iio α → Iio β} (k : Keeps g) : StrictMono g := fun a b ab => lt_of_not_ge fun q => absurd ((k.le _ _).mpr q) (not_le.mpr ab)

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

/-- **Embeddings, in words that do not mention powers of ω**: g keeps and reflects which finite partial maps belong to a mover, and takes finite closed sets to closed sets. -/
theorem scales_char (g : Iio α → Iio β) : Scales g ↔ Keeps g ∧ ∀ S : Set (Iio α), S.Finite → Cl S → Cl (g '' S) := by
  constructor
  · intro hg
    refine ⟨fun n x y => emb_moves hg x y, fun S hS cS => ?_⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
    obtain ⟨G, hc⟩ := diag_copy hx cS
    rw [← Set.range_comp]
    exact copy_cl G (scales_copy hg G hc)
  · rintro ⟨k, c⟩
    refine scales_of k fun x y _ h => ?_
    have := c _ (Set.toFinite _) h
    rwa [Set.image_pair] at this

/-- From ω to ω the embeddings are the translations. -/
theorem scales_om {g : Iio (ω : Ordinal.{u}) → Iio (ω : Ordinal.{u})} (hg : Scales g) (n : ℕ) :
    (g ⟨n, natCast_lt_omega0 n⟩ : Ordinal.{u}) = g ⟨0, omega0_pos⟩ + n := by
  obtain ⟨h, -, H⟩ := hg
  have s (n : ℕ) : (g ⟨(n+1 : ℕ), natCast_lt_omega0 _⟩ : Ordinal.{u}) = g ⟨n, natCast_lt_omega0 n⟩ + ω ^ h 0 := by
    have := H ⟨n, natCast_lt_omega0 n⟩ 0 (by rw [opow_zero]; exact_mod_cast natCast_lt_omega0 (n+1))
    rw [← this]; congr 2; exact Subtype.ext (by simp)
  have one : ω ^ h 0 = (1 : Ordinal.{u}) := by
    by_contra c
    have h1 : h 0 ≠ 0 := fun q => c (by rw [q, opow_zero])
    have : (ω : Ordinal.{u}) ≤ ω ^ h 0 := by
      conv_lhs => rw [← opow_one ω]
      exact (opow_le_opow_iff_right one_lt_omega0).mpr (Order.one_le_iff_ne_zero.mpr h1)
    exact absurd ((this.trans le_add_self).trans_eq (s 0).symm) (not_le.mpr (g _).2)
  induction n with
  | zero => simp
  | succ n ih => rw [s n, ih, one, add_assoc]; push_cast; rfl

/-- The map n ↦ 2n. -/
noncomputable def dbl (x : Iio (ω : Ordinal.{u})) : Iio (ω : Ordinal.{u}) := ⟨x + x, isPrincipal_add_omega0 x.2 x.2⟩

theorem dbl_keeps : Keeps dbl.{u} := by
  intro n x y
  rw [move_iff, move_iff]
  choose a ha using fun c => lt_omega0.mp (x c).2
  choose b hb using fun c => lt_omega0.mp (y c).2
  refine forall_congr' fun c => and_congr ?_ (forall_congr' fun c' => ?_)
  · simp only [dbl, ha, hb]; norm_cast; omega
  · rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe]
    simp only [dbl, ha, hb]; norm_cast; omega

theorem dbl_not_scales : ¬ Scales dbl.{u} := fun h => by
  have := scales_om h 1
  simp only [dbl] at this
  norm_cast at this

#print axioms stop_self
#print axioms clI_small
#print axioms fixed_iff
#print axioms clF_hull
#print axioms clF_new
#print axioms scales_of
#print axioms scales_char
#print axioms scales_om
#print axioms dbl_keeps
#print axioms dbl_not_scales
end AuditMovers

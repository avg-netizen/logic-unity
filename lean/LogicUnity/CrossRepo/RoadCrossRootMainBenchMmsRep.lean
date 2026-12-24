import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmsHul

/-!
# The new closed sets and the calculus `rep S`, S = ω·ξ

R is one of the two classes: `GoE` (the maps respect ω·ξ at all points) or `GoL` (not asked where ω·x = x).

* `more_points`: {0, 1, ω} is closed for `rep S` and not for R: 2 is missing. With `closed_clS`: the new finite closed sets are some, not all, of the closed sets of `rep S`, so the hulls are larger.
* `not_kept`: **the embeddings of `rep S` do not keep the new closed sets**: one pattern has the copies {0, 1, ω^ω}, which is closed, and {0, 1, ω^(ω+1)}, which is not.
* `no_calculus`: so no property of sets that the embeddings of `rep S` keep holds exactly for the finite closed sets. In particular they are not the copies of a set of patterns of `rep S`.
* `low_unique`: **in worlds up to ω^(ω+1) a pattern of `rep S` has at most one copy**, the same in all these worlds. This is the region where all hulls for `GoE` are finite.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)

set_option autoImplicit false
universe u

variable {α β : Ordinal.{u}}

theorem pw_one_lt : (1 : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by simp

/-- **2 is missing in {0, 1, ω}.** -/
theorem more_points (h : ω < α) : ClS (fun x : Ordinal.{u} => ω * x) {x : Iio α | (x : Ordinal.{u}) = 0 ∨ (x : Ordinal.{u}) = 1 ∨ (x : Ordinal.{u}) = ω} ∧
    ¬ ClM GoE {x : Iio α | (x : Ordinal.{u}) = 0 ∨ (x : Ordinal.{u}) = 1 ∨ (x : Ordinal.{u}) = ω} ∧ ¬ ClM GoL {x : Iio α | (x : Ordinal.{u}) = 0 ∨ (x : Ordinal.{u}) = 1 ∨ (x : Ordinal.{u}) = ω} := by
  have a1 : (1 : Ordinal.{u}) < α := one_lt_omega0.trans h
  have two : (1 : Ordinal.{u}) + 1 < ω := by exact_mod_cast natCast_lt_omega0 (1 + 1)
  have key {R : Iio α → Iio α → Iio α → Prop} (up : ∀ x y z, R x y z → GoL x y z) (self : ∀ x y, R x y x) : ¬ ClM R {x : Iio α | (x : Ordinal.{u}) = 0 ∨ (x : Ordinal.{u}) = 1 ∨ (x : Ordinal.{u}) = ω} := by
    intro cA
    obtain ⟨s, hs, h1, h2⟩ := stop_mem self cA.2 (x := ⟨1, a1⟩) (y := ⟨ω, h⟩) (w := ⟨1 + 1, two.trans h⟩) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Subtype.coe_lt_coe.mp one_lt_omega0)
      (show (1 : Ordinal.{u}) ≤ 1 + 1 from le_self_add) (show (1 : Ordinal.{u}) + 1 ≤ ω from two.le)
      fun k => no_go_held (x := ⟨1, a1⟩) (y := ⟨ω, h⟩) (Hld.div (by change Hld ω (ω * 1); rw [mul_one]; exact held_self _)) _ rfl (up _ _ _ k)
    have h1 : (1 : Ordinal.{u}) < s := h1
    have h2 : (s : Ordinal.{u}) ≤ 1 + 1 := h2
    rcases hs with k | k | k <;> rw [k] at h1 h2
    · exact absurd h1 (not_lt.mpr zero_le)
    · exact lt_irrefl _ h1
    · exact absurd two (not_lt.mpr h2)
  refine ⟨?_, key (fun _ _ _ h => h.goL) go_self, key (fun _ _ _ h => h) fun x y => (go_self x y).goL⟩
  have ge {z : Ordinal.{u}} (h : z ≠ 0) : ω ≤ ω * z := by
    calc ω = ω * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right (Order.one_le_iff_ne_zero.mpr h) _
  refine ⟨cl_iff.mpr ?_, fun x hx => Or.inl hx, ?_⟩
  · intro x hx y hy l
    have l' : (x : Ordinal.{u}) < y := l
    change stp x y = 0 ∨ stp x y = 1 ∨ stp x y = ω
    rcases hy with k | k | k <;> rcases hx with q | q | q <;> rw [k, q] at l' ⊢
    · exact absurd l' (lt_irrefl _)
    · exact absurd l' (not_lt.mpr zero_le)
    · exact absurd l' (not_lt.mpr zero_le)
    · right; left; have := stp_pw (0 : Ordinal.{u}) 0; simpa using this
    · exact absurd l' (lt_irrefl _)
    · exact absurd l' one_lt_omega0.not_gt
    · right; right; have := stp_pw (0 : Ordinal.{u}) 1; simpa using this
    · right; right; have := stp_pw (1 : Ordinal.{u}) 1; simpa using this
    · exact absurd l' (lt_irrefl _)
  · intro x y e hy
    have e : ω * (x : Ordinal.{u}) = y := e
    by_cases x0 : (x : Ordinal.{u}) = 0
    · exact Or.inl x0
    · rcases hy with k | k | k <;> rw [k] at e
      · exact absurd (ge x0) (not_le.mpr (by rw [e]; exact omega0_pos))
      · exact absurd (ge x0) (not_le.mpr (by rw [e]; exact one_lt_omega0))
      · exact Or.inr (Or.inl ((mul_right_inj' omega0_ne_zero).mp (e.trans (mul_one _).symm)))

/-- The points 0, 1, y. -/
def Tri (α y : Ordinal.{u}) : Set (Iio α) := {x | (x : Ordinal.{u}) = 0 ∨ (x : Ordinal.{u}) = 1 ∨ (x : Ordinal.{u}) = y}

theorem tri_fin (α y : Ordinal.{u}) : (Tri α y).Finite := by
  have : Tri α y = Subtype.val ⁻¹' ({0, 1, y} : Set Ordinal.{u}) := by ext x; simp [Tri]
  rw [this]; exact Set.Finite.preimage Subtype.val_injective.injOn (Set.toFinite _)

/-- **{0, 1, ω^ω} is closed**, for both classes. -/
theorem tri_good : ClM GoE (Tri α (ω ^ (ω : Ordinal.{u}))) ∧ ClM GoL (Tri α (ω ^ (ω : Ordinal.{u}))) := by
  have W : ω * ω ^ (ω : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) := pw_fix le_rfl
  have low {s : Iio α} (h : (s : Ordinal.{u}) ≤ 1) : s ∈ Tri α (ω ^ (ω : Ordinal.{u})) := by
    rcases h.eq_or_lt with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Order.lt_one_iff.mp h)
  have key {R : Iio α → Iio α → Iio α → Prop} (dn : ∀ x y z, GoE x y z → R x y z) (up : ∀ x y z, R x y z → GoL x y z)
      (zero : ∀ x y s : Iio α, (x : Ordinal.{u}) = 0 → (y : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) → StopBy R x y s → s ∈ Tri α (ω ^ (ω : Ordinal.{u}))) : ClM R (Tri α (ω ^ (ω : Ordinal.{u}))) := by
    refine ⟨fun x hx => Or.inl hx, fun x hx y hy l s hs => ?_⟩
    have l' : (x : Ordinal.{u}) < y := l
    rcases hy with k | k | k
    · rw [k] at l'; exact absurd l' (not_lt.mpr zero_le)
    · exact low (le_trans hs.1.2.1 k.le)
    rcases hx with q | q | q
    · exact zero x y s q k hs
    · have n : ¬ Hld (y : Ordinal.{u}) x := fun h => by
        rw [k, q] at h
        exact pw_one_lt.ne (held_zero W h pw_one_lt.le)
      rcases stop_far dn up (fun a e => om_succ 0 a (by rw [e, q, zero_add])) n hs with h | h
      · rw [k] at h
        exact Or.inr (Or.inr (held_zero W h (k ▸ hs.1.2.1)))
      · refine Or.inr (Or.inr (h.trans (le_antisymm (nxt_le W (by rw [q]; exact pw_one_lt.le)) ?_)))
        obtain ⟨c, hc⟩ := fix_iff.mp (nxt_fix (x : Ordinal.{u}))
        have c0 : c ≠ 0 := by
          rintro rfl
          have := le_nxt (x : Ordinal.{u})
          rw [hc, mul_zero, q] at this; exact absurd zero_lt_one (not_lt.mpr this)
        rw [hc]
        calc ω ^ (ω : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_right (Order.one_le_iff_ne_zero.mpr c0) _
    · rw [k, q] at l'; exact absurd l' (lt_irrefl _)
  constructor
  · refine key (fun _ _ _ h => h) (fun _ _ _ h => h.goL) fun x y s q k hs => ?_
    have l : x < y := Subtype.coe_lt_coe.mp (by rw [q, k]; exact pw_pos _)
    have := stop_succ (R := GoE) go_self l hs fun w hw => no_go_succ (q := 0) (by rw [mul_zero, q]) hw
    exact Or.inr (Or.inl (by rw [this, q, zero_add]))
  · refine key (fun _ _ _ h => h.goL) (fun _ _ _ h => h) fun x y s q k hs => ?_
    by_contra no
    have sy : (s : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := lt_of_le_of_ne (k ▸ hs.1.2.1) fun e => no (Or.inr (Or.inr e))
    refine hs.1.2.2 (loop_go (t := ω ^ (ω : Ordinal.{u})) (by rw [q, mul_zero]) W (by rw [q]; exact pw_pos _) k.ge hs.1.1 ?_)
    have := stp_pw (0 : Ordinal.{u}) ω
    rw [zero_add] at this; rw [q, this]; exact sy

/-- **{0, 1, ω^(ω+1)} is not closed**, for both classes: ω^ω is missing. -/
theorem tri_bad (h : ω ^ (ω + 1 : Ordinal.{u}) < α) : ¬ ClM GoE (Tri α (ω ^ (ω + 1 : Ordinal.{u}))) ∧ ¬ ClM GoL (Tri α (ω ^ (ω + 1 : Ordinal.{u}))) := by
  have lt : ω ^ (ω : Ordinal.{u}) < ω ^ (ω + 1 : Ordinal.{u}) := (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right _ zero_lt_one)
  have key {R : Iio α → Iio α → Iio α → Prop} (up : ∀ x y z, R x y z → GoL x y z) (self : ∀ x y, R x y x) : ¬ ClM R (Tri α (ω ^ (ω + 1 : Ordinal.{u}))) := by
    intro cA
    obtain ⟨s, hs, h1, h2⟩ := stop_mem self cA.2 (x := ⟨1, pw_one_lt.trans (lt.trans h)⟩) (y := ⟨_, h⟩) (w := ⟨_, lt.trans h⟩) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Subtype.coe_lt_coe.mp (pw_one_lt.trans lt))
      (Subtype.coe_le_coe.mp pw_one_lt.le) (Subtype.coe_le_coe.mp lt.le) fun k => no_go_fixed (by change ω * (1 : Ordinal.{u}) ≠ 1; rw [mul_one]; exact one_lt_omega0.ne') (pw_fix le_rfl) (Subtype.coe_lt_coe.mp pw_one_lt) (up _ _ _ k)
    have h1 : (1 : Ordinal.{u}) < s := h1
    have h2 : (s : Ordinal.{u}) ≤ ω ^ (ω : Ordinal.{u}) := h2
    rcases hs with k | k | k <;> rw [k] at h1 h2
    · exact absurd h1 (not_lt.mpr zero_le)
    · exact lt_irrefl _ h1
    · exact absurd lt (not_lt.mpr h2)
  exact ⟨key (fun _ _ _ h => h.goL) go_self, key (fun _ _ _ h => h) fun x y => (go_self x y).goL⟩

/-- An embedding of `rep S` that takes {0, 1, ω^ω} to {0, 1, ω^(ω+1)}. -/
theorem tri_move : ∃ (α β : Ordinal.{u}) (g : Iio α → Iio β), EmbS (fun x : Ordinal.{u} => ω * x) α β g ∧ ω ^ (ω : Ordinal.{u}) < α ∧ ω ^ (ω + 1 : Ordinal.{u}) < β ∧ g '' Tri α (ω ^ (ω : Ordinal.{u})) = Tri β (ω ^ (ω + 1 : Ordinal.{u})) := by
  classical
  let K : Ordinal.{u} → Ordinal.{u} := fun e => if e < ω then e else e + 1
  have k1 {e : Ordinal.{u}} (h : e < ω) : K e = e := if_pos h
  have k2 {e : Ordinal.{u}} (h : ω ≤ e) : K e = e + 1 := if_neg (not_lt.mpr h)
  have hK : StrictMono K := by
    intro a b l
    rcases lt_or_ge b ω with h | h
    · rw [k1 h, k1 (l.trans h)]; exact l
    · rw [k2 h]
      rcases lt_or_ge a ω with h' | h'
      · rw [k1 h']; exact l.trans (lt_add_of_pos_right _ zero_lt_one)
      · rw [k2 h']; exact Order.succ_lt_succ l
  let α : Ordinal.{u} := ω ^ (ω : Ordinal.{u}) + 1
  have hα : ω ^ (ω : Ordinal.{u}) < α := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨β, w, -⟩ := two_worlds α α (lift K) (lift K)
  have v0 : lift K 0 = 0 := lift_zero hK
  have v1 : lift K 1 = 1 := by
    have := lift_pw hK 0
    rwa [k1 omega0_pos, opow_zero] at this
  have v2 : lift K (ω ^ (ω : Ordinal.{u})) = ω ^ (ω + 1 : Ordinal.{u}) := by rw [lift_pw hK, k2 le_rfl]
  refine ⟨α, β, _, lift_embM hK (fun _ => k1) w, hα, by rw [← v2]; exact w ⟨_, hα⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx | hx | hx, rfl⟩
    · left; change lift K x = 0; rw [hx, v0]
    · right; left; change lift K x = 1; rw [hx, v1]
    · right; right; change lift K x = _; rw [hx, v2]
  · rintro (h | h | h)
    · exact ⟨⟨0, zero_le.trans_lt hα⟩, Or.inl rfl, Subtype.ext (v0.trans h.symm)⟩
    · exact ⟨⟨1, pw_one_lt.trans hα⟩, Or.inr (Or.inl rfl), Subtype.ext (v1.trans h.symm)⟩
    · exact ⟨⟨_, hα⟩, Or.inr (Or.inr rfl), Subtype.ext (v2.trans h.symm)⟩

/-- **The embeddings of `rep S` do not keep the new closed sets**: two copies of one pattern, the first closed for both classes, the second for none. -/
theorem not_kept : ∃ (α β : Ordinal.{u}) (P : (rep fun x : Ordinal.{u} => ω * x).Pat) (c : Fin P.1.1.1 → Iio α) (d : Fin P.1.1.1 → Iio β), CopyE (fun x : Ordinal.{u} => ω * x) P.1 c ∧ CopyE (fun x : Ordinal.{u} => ω * x) P.1 d ∧
    (ClM GoE (Set.range c) ∧ ClM GoL (Set.range c)) ∧ ¬ ClM GoE (Set.range d) ∧ ¬ ClM GoL (Set.range d) := by
  obtain ⟨α, β, g, hg, -, hβ, e⟩ := tri_move.{u}
  have cl := closed_clS (R := GoE) (fun _ _ _ h => h.goL) go_self (tri_fin α _) tri_good.1
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, r⟩ := (rep_closed mulS _).mp ⟨tri_fin α (ω ^ (ω : Ordinal.{u})), Or.inr cl⟩
  have r : Set.range c = Tri α (ω ^ (ω : Ordinal.{u})) := r
  refine ⟨α, β, P, c, g ∘ c, hc, (rep_recover mulS α β g).mpr hg P c hc, r ▸ tri_good, ?_⟩
  rw [Set.range_comp, r, e]; exact tri_bad hβ

/-- **No calculus with the embeddings of `rep S`** has the finite closed sets as its copies: no property of sets that these embeddings keep holds for exactly the finite closed sets. -/
theorem no_calculus (Q : ∀ α : Ordinal.{u}, Set (Iio α) → Prop) (inv : ∀ (α β : Ordinal.{u}) (g : Iio α → Iio β), EmbS (fun x : Ordinal.{u} => ω * x) α β g → ∀ A, Q α A → Q β (g '' A)) :
    (¬ ∀ α A, A.Finite → (Q α A ↔ ClM GoE A)) ∧ ¬ ∀ α A, A.Finite → (Q α A ↔ ClM GoL A) := by
  obtain ⟨α, β, g, hg, -, hβ, e⟩ := tri_move.{u}
  constructor <;> intro H
  · have := inv α β g hg _ ((H α _ (tri_fin α _)).mpr tri_good.1)
    rw [e] at this; exact (tri_bad hβ).1 ((H β _ (tri_fin β _)).mp this)
  · have := inv α β g hg _ ((H α _ (tri_fin α _)).mpr tri_good.2)
    rw [e] at this; exact (tri_bad hβ).2 ((H β _ (tri_fin β _)).mp this)

/-! ### Below ω^(ω+1) nothing moves -/

/-- Two copies of a pattern have one type. -/
theorem copy_type {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {P : Nam} {c : Fin P.1.1 → Iio α} {d : Fin P.1.1 → Iio β} (hc : CopyE S P c) (hd : CopyE S P d) : TypeEqS S c d := by
  have sc : StrictMono c := hc.1.1.1.1
  have sd : StrictMono d := hd.1.1.1.1
  refine ⟨⟨fun i j => by rw [sc.lt_iff_lt, sd.lt_iff_lt], fun i => (copy_zero hc.1 i).trans (copy_zero hd.1 i).symm, fun i j k l h h' => (hc.1.1.1.2.1 i j k l h h').symm.trans (hd.1.1.1.2.1 i j k l h h'), fun i j => ?_⟩,
    fun i j => (copyE_iff hS hc i j).trans (copyE_iff hS hd i j).symm, fun i => ?_⟩
  · by_cases h : i < j
    · exact (hc.1.1.1.2.2 i j h).symm.trans (hd.1.1.1.2.2 i j h)
    · exact iff_of_false (fun t => h (sc.lt_iff_lt.mp t.1)) fun t => h (sd.lt_iff_lt.mp t.1)
  · have v {γ : Ordinal.{u}} {c : Fin P.1.1 → Iio γ} (hc : CopyE S P c) : (∃ z, S z = c i) ↔ ∃ j, gr P.2 j i := ⟨hc.2 i, fun ⟨j, r⟩ => ⟨_, hc.1.2 j i r⟩⟩
    exact (v hc).trans (v hd).symm

/-- **In worlds up to ω^(ω+1) a pattern of `rep S`, S = ω·ξ, has at most one copy**, in all these worlds together. -/
theorem low_unique (hα : α ≤ ω ^ (ω + 1 : Ordinal.{u})) (hβ : β ≤ ω ^ (ω + 1 : Ordinal.{u})) {P : Nam} (g : GoodN P) {c : Fin P.1.1 → Iio α} {d : Fin P.1.1 → Iio β}
    (hc : CopyE (fun x : Ordinal.{u} => ω * x) P c) (hd : CopyE (fun x : Ordinal.{u} => ω * x) P d) (i : Fin P.1.1) : (c i : Ordinal.{u}) = d i := by
  have T := copy_type mulS hc hd
  have cl := copyE_closed mulS g (Nat.zero_lt_of_lt i.2) hc
  obtain ⟨ε, sc⟩ := (cl_steps hc.1.1.1.1).mp cl.1
  obtain ⟨η, sd, le⟩ := type_steps sc T.toTypeEq
  have F := exp_fix sc sd le T (cl_named sc cl)
  have small {γ : Ordinal.{u}} (hγ : γ ≤ ω ^ (ω + 1 : Ordinal.{u})) {x : Iio γ} {a e : Ordinal.{u}} (h : (x : Ordinal.{u}) = a + ω ^ e) : e ≤ ω := by
    have : ω ^ e < ω ^ (ω + 1 : Ordinal.{u}) := (le_add_self.trans_eq h.symm).trans_lt (lt_of_lt_of_le x.2 hγ)
    exact Order.lt_succ_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp this)
  have same : ∀ j (h : j + 1 < P.1.1), ε j = η j := by
    intro j h
    obtain ⟨a, b⟩ := F _ j (by omega) rfl
    rcases lt_or_ge (ε j) ω with k | k
    · exact (b k).symm
    · rw [le_antisymm (small hα (sc j h)) k, le_antisymm (small hβ (sd j h)) (a.mp k)]
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rw [hc.1.1.2 ⟨0, hi⟩ rfl, hd.1.1.2 ⟨0, hi⟩ rfl]
  | succ i ih => rw [sc i hi, sd i hi, ih (by omega), same i hi]

end LogicUnity.CrossRepo.MainBenchMrp

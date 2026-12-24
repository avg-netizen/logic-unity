import EnxLevel

/-!
# Representation, and the new ceiling

* `from_leastN`: each copy is the image of the least copy under an embedding of ω^(ω·ω). `embN_fst`: the embeddings keep and reflect `Fst`.
* `enx_rep`: **the representation theorem**: the copies are exactly the finite closed sets; two of them have one pattern iff they are isomorphic for `Easier`, `Tight`, `Fst`; every pattern occurs in
  each α ≥ ω^(ω·ω).
* `from_belowN`, `ceilingN`, `ceilingN_level`: **the ceiling is ω^(ω·ω)**: a property of finite tuples that the embeddings keep and reflect is given by patterns with places, and occurs below ω^(ω·ω) if
  it occurs. `min_partsN`: its minimal tuples come from one finite list, for all worlds.
* `Inv.ofB`, `inv_fst`: which properties are of this kind. `nlim_not_inv`: "the next limit exponent" is not.
-/

namespace LogicUnity.CrossRepo.MainBenchEnx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainBenchCfx (Fst Inv EmbB embB_of lz_zero)
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}} {m : ℕ}

/-! ### Each copy comes from the least one -/

open Classical in
/-- The limits of a copy: ξ (a+1) is the exponent that has the least value ω·(a+1), if there is one, and ξ a + ω if not. -/
noncomputable def xi (D : Dn) (ε : ℕ → Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => 0
  | a+1 => if q : ∃ s < D.1.1 - 1, nv D (rk D s) = (a+1, 0) then ε q.choose else xi D ε a + ω

theorem nv_inj (D : Dn) {k l : ℕ} (h : nv D k = nv D l) : k = l := (nv_mono.{0} D).injective (congrArg ov h)

theorem xi_eq {D : Dn} (G : GoodN D) {x : Fin D.1.1 → Iio α} {ε : ℕ → Ordinal.{u}} (h : Exps D x ε) : ∀ k, ∀ s < D.1.1 - 1, rk D s = k → ε s = xi D ε (nv D k).1 + (nv D k).2 := by
  obtain ⟨-, K, M, dn⟩ := h
  have lt {s t : ℕ} (hs : s < D.1.1 - 1) (ht : t < D.1.1 - 1) : ε s < ε t ↔ rk D s < rk D t := by rw [← not_le, K t ht s hs, not_le]
  have lim {s a : ℕ} (hs : s < D.1.1 - 1) (e : nv D (rk D s) = (a+1, 0)) : ε s = xi D ε (a+1) + ((0 : ℕ) : Ordinal.{u}) := by
    have q : ∃ s < D.1.1 - 1, nv D (rk D s) = (a+1, 0) := ⟨s, hs, e⟩
    obtain ⟨h1, h2⟩ := q.choose_spec
    have r := nv_inj D (h2.trans e.symm)
    rw [xi, dif_pos q, Nat.cast_zero, add_zero]
    exact le_antisymm ((K s hs _ h1).mpr r.ge) ((K _ h1 s hs).mpr r.le)
  intro k
  induction k with
  | zero =>
    intro s hs e
    by_cases c : Mkd D 0
    · have m := (mkd_iff G hs).mp (e ▸ c)
      rw [nv, if_pos c]
      rcases (M s hs).mp m with q | ⟨δ, q⟩
      · rw [q, xi]; simp
      · obtain ⟨t, ht, q'⟩ := dn s hs δ q
        have := (lt ht hs).mp (by rw [q, q']; exact lt_add_of_pos_right _ one_pos)
        omega
    · have e' : nv D 0 = (0+1, 0) := by rw [nv, if_neg c]
      rw [e']; exact lim hs (by rw [e, e'])
  | succ k ih =>
    intro s hs e
    obtain ⟨t, ht, q⟩ := rk_pred G hs e
    have it := ih t ht q
    have l : ε t < ε s := (lt ht hs).mpr (by omega)
    by_cases c : Mkd D (k+1)
    · have m := (mkd_iff G hs).mp (e ▸ c)
      rw [nv, if_pos c]
      rcases (M s hs).mp m with r | ⟨δ, r⟩
      · rw [r] at l; exact absurd l (not_lt.mpr zero_le)
      · obtain ⟨u, hu, r'⟩ := dn s hs δ r
        have a := (lt hu hs).mp (by rw [r, r']; exact lt_add_of_pos_right _ one_pos)
        have a := (K u hu t ht).mpr (by omega)
        rw [r, ← Order.succ_eq_add_one, Order.lt_succ_iff] at l
        rw [r, ← r', le_antisymm a (r' ▸ l), it, Nat.cast_add, Nat.cast_one, add_assoc]
    · have e' : nv D (k+1) = ((nv D k).1 + 1, 0) := by rw [nv, if_neg c]
      rw [e']; exact lim hs (by rw [e, e'])

theorem xi_step {D : Dn} (G : GoodN D) {x : Fin D.1.1 → Iio α} {ε : ℕ → Ordinal.{u}} (h : Exps D x ε) (a : ℕ) : xi D ε a + ω ≤ xi D ε (a+1) ∧ ¬ Mk (xi D ε (a+1)) := by
  by_cases q : ∃ s < D.1.1 - 1, nv D (rk D s) = (a+1, 0)
  · have E := xi_eq G h
    obtain ⟨s, hs, e⟩ := q
    have es := E _ s hs rfl
    rw [e, Nat.cast_zero, add_zero] at es
    have um : ¬ Mkd D (rk D s) := fun c => by
      have := (nv_mk.{u} D _).mpr c; rw [e] at this; exact ov_lim a this
    have nm : ¬ Mk (ε s) := fun c => um ((mkd_iff G hs).mpr ((h.2.2.1 s hs).mpr c))
    rw [← es]
    refine ⟨lim_step ?_ nm, nm⟩
    cases r : rk D s with
    | zero =>
      rw [r, nv, if_neg (r ▸ um)] at e
      have : a = 0 := by simpa using (congrArg Prod.fst e).symm
      rw [this]; exact pos_iff_ne_zero.mpr fun z => nm (.inl z)
    | succ k =>
      rw [r, nv, if_neg (r ▸ um)] at e
      have : (nv D k).1 = a := by simpa using congrArg Prod.fst e
      obtain ⟨t, ht, q⟩ := rk_pred G hs r
      have et := E k t ht q
      rw [this] at et
      have l : ε t < ε s := by rw [← not_le, h.2.1 s hs t ht]; omega
      exact lt_of_le_of_lt (by rw [et]; exact le_self_add) l
  · rw [xi, dif_neg q]; exact ⟨le_rfl, lim_add _⟩

/-- **Each copy is the image of the least copy under an embedding of ω^(ω·ω).** -/
theorem from_leastN {D : Dn} (G : GoodN D) {c : Fin D.1.1 → Iio α} (hc : CopyN D c) :
    ∃ (γ : Ordinal.{u}) (g : Iio Wn.{u} → Iio γ), EmbN g ∧ ∀ i : Fin D.1.1, (g ⟨pn D i, pn_low D i⟩ : Ordinal.{u}) = c i := by
  obtain ⟨z, ε, E⟩ := (copyN_iff G c).mp hc
  obtain ⟨γ, g, hg, val⟩ := exists_replaceN (ξ := xi D ε) rfl (fun a => (xi_step G E a).1) fun a => (xi_step G E a).2
  refine ⟨γ, g, hg, ?_⟩
  have key : ∀ i (hi : i < D.1.1), (g ⟨pn D i, pn_low D i⟩ : Ordinal.{u}) = c ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro hi; rw [z]; exact val []
    | succ i ih =>
      intro hi
      have l : i < (rankOf D.1).length := by rw [(rankOf_spec G.1).1]; omega
      have l' : i < (expN D).length := by rw [expN_length G]; omega
      have t : (expN D).take (i+1) = (expN D).take i ++ [nv D (rk D i)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem l', Option.toList_some]
        simp only [expN, List.getElem_map, rk, List.getD_eq_getElem _ _ l]
      have a := val ((expN D).take i)
      have b := val ((expN D).take (i+1))
      have a' := ih (by omega)
      change (g ⟨sm ov ((expN D).take (i+1)), _⟩ : Ordinal.{u}) = _
      change (g ⟨sm ov ((expN D).take i), _⟩ : Ordinal.{u}) = _ at a'
      rw [b, t, smp_app, ← a, a', E.1 i hi, xi_eq G E _ i (by omega) rfl]
      simp [sm]
  exact fun i => key i i.2

/-! ### The embeddings and `Fst` -/

/-- `Fst` depends on the values only. -/
theorem fst_val {x y z : Iio α} {x' y' z' : Iio β} (e1 : (x : Ordinal.{u}) = x') (e2 : (y : Ordinal.{u}) = y') (e3 : (z : Ordinal.{u}) = z') : Fst x y z ↔ Fst x' y' z' := by
  have q : x ≤ y ↔ x' ≤ y' := by rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, e1, e2]
  by_cases l : x ≤ y
  · rcases l.eq_or_lt with rfl | l
    · obtain rfl : x' = y' := Subtype.ext (e1.symm.trans e2)
      rw [fst_self, fst_self, e1, e3]
    · have l' : x' < y' := lt_of_le_of_ne (q.mp l.le) fun h => l.ne (Subtype.ext (by rw [e1, e2, h]))
      rw [fst_iff l, fst_iff l', e1, e2, e3]
  · exact iff_of_false (fun h => l (fst_le h)) fun h => l (q.mpr (fst_le h))

theorem st_range {n : ℕ} {x : Fin n → Iio α} {ε : ℕ → Ordinal.{u}} (H : Steps x ε) {i : ℕ} (c : Ordinal.{u}) : ∀ j (hj : j < n) (ij : i ≤ j), (∀ r, i ≤ r → r < j → ε r < c) →
    (x ⟨j, hj⟩ : Ordinal.{u}) < x ⟨i, by omega⟩ + ω ^ c := by
  intro j
  induction j with
  | zero => intro hj ij _; obtain rfl : i = 0 := by omega
            exact lt_add_pw _ _
  | succ j ih =>
    intro hj ij k
    rcases ij.eq_or_lt with rfl | ij
    · exact lt_add_pw _ _
    · have a := ih (by omega) (by omega) fun r h1 h2 => k r h1 (by omega)
      have le : (x ⟨i, by omega⟩ : Ordinal.{u}) ≤ x ⟨j, by omega⟩ := H.mono.monotone (Fin.mk_le_mk.mpr (by omega))
      rw [H j hj]
      rw [← Ordinal.add_sub_cancel_of_le le] at a ⊢
      rw [add_assoc]
      exact (add_lt_add_iff_left _).mpr (isPrincipal_add_omega0_opow c ((add_lt_add_iff_left _).mp a) ((opow_lt_opow_iff_right one_lt_omega0).mpr (k j (by omega) (by omega))))

/-- The leading exponent of a distance goes to its image. -/
theorem emb_up {g : Iio α → Iio β} {h : Ordinal.{u} → Ordinal.{u}} (h1 : StrictMonoOn h {ε | ω ^ ε < α})
    (h2 : ∀ (x : Iio α) (ε : Ordinal.{u}) (H : (x : Ordinal.{u}) + ω ^ ε < α), (g ⟨x + ω ^ ε, H⟩ : Ordinal.{u}) = g x + ω ^ h ε) {x y : Iio α} (l : x < y) :
    log ω ((g y : Ordinal.{u}) - g x) = h (log ω ((y : Ordinal.{u}) - x)) := by
  have gm : StrictMono g := scales_strict ⟨h, h1, h2⟩
  set e := log ω ((y : Ordinal.{u}) - x) with he
  have ey : (x : Ordinal.{u}) + (y - x) = y := Ordinal.add_sub_cancel_of_le l.le
  have low : (x : Ordinal.{u}) + ω ^ e ≤ y := stp_le (Subtype.coe_lt_coe.mpr l)
  have de : ω ^ e < α := step_small (low.trans_lt y.2)
  have gy : (g x : Ordinal.{u}) + (g y - g x) = g y := Ordinal.add_sub_cancel_of_le (gm l).le
  refine log_of ?_ ?_
  · obtain ⟨D, c, G, hc, sub⟩ := exists_copy (Set.toFinite ({x, y} : Set (Iio α)))
    obtain ⟨⟨i, hi⟩, rfl⟩ := sub (Or.inl rfl)
    obtain ⟨⟨j, hj⟩, rfl⟩ := sub (Or.inr rfl)
    have ij : i < j := hc.1.lt_iff_lt.mp l
    obtain ⟨ε, H, -⟩ := (copy_iff G c).mp hc
    have H' : Steps (g ∘ c) fun s => h (ε s) := fun s hs => by
      have := h2 (c ⟨s, by omega⟩) (ε s) (H s hs ▸ (c _).2)
      rw [Function.comp, Function.comp, ← this]
      exact congrArg (fun z => (g z : Ordinal.{u})) (Subtype.ext (H s hs))
    have := st_range H' (i := i) (h e + 1) j hj ij.le fun r r1 r2 => by
      have a1 : (c ⟨i, hi⟩ : Ordinal.{u}) ≤ c ⟨r, by omega⟩ := hc.1.monotone (Fin.mk_le_mk.mpr r1)
      have a2 : (c ⟨r+1, by omega⟩ : Ordinal.{u}) ≤ c ⟨j, hj⟩ := hc.1.monotone (Fin.mk_le_mk.mpr r2)
      rw [H r (by omega)] at a2
      have dr : ω ^ ε r < α := step_small (a2.trans_lt (c _).2)
      have b := (add_le_add_left a1 (ω ^ ε r)).trans a2
      rw [← ey, add_le_add_iff_left] at b
      have b := (opow_le_iff_le_log one_lt_omega0 (sub_pos' (Subtype.coe_lt_coe.mpr l))).mp b
      exact lt_of_le_of_lt ((h1.le_iff_le dr de).mpr b) (lt_add_of_pos_right _ one_pos)
    rw [Function.comp, Function.comp, ← gy, add_lt_add_iff_left] at this
    exact this
  · have := gm.monotone (show (⟨x + ω ^ e, low.trans_lt y.2⟩ : Iio α) ≤ y from low)
    have : (g ⟨x + ω ^ e, low.trans_lt y.2⟩ : Ordinal.{u}) ≤ g y := this
    rw [h2, ← gy, add_le_add_iff_left] at this
    exact this

/-- **The embeddings keep and reflect `Fst`.** -/
theorem embN_fst {g : Iio α → Iio β} (hg : EmbN g) (x y z : Iio α) : Fst (g x) (g y) (g z) ↔ Fst x y z := by
  have gm : StrictMono g := scales_strict hg.scales
  obtain ⟨h, h1, h2, -, h4, h5, -⟩ := hg
  by_cases l : x ≤ y
  swap
  · exact iff_of_false (fun k => l (gm.le_iff_le.mp (fst_le k))) fun k => l (fst_le k)
  rcases l.eq_or_lt with rfl | l
  · rw [fst_self, fst_self]
    have key (r : (x : Ordinal.{u}) + 1 < α) : (g ⟨x + 1, r⟩ : Ordinal.{u}) = g x + 1 := by
      have r' : (x : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) < α := by rwa [opow_zero]
      have e : (⟨x + 1, r⟩ : Iio α) = ⟨x + ω ^ (0 : Ordinal.{u}), r'⟩ := Subtype.ext (by simp)
      rw [e, h2, h4 (lt_of_le_of_lt le_add_self r), opow_zero]
    constructor
    · intro e
      have xz : x < z := gm.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by rw [e]; exact lt_add_of_pos_right _ one_pos))
      have r : (x : Ordinal.{u}) + 1 ≤ z := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt xz
      exact (congrArg Subtype.val (gm.injective (Subtype.ext ((key (r.trans_lt z.2)).trans e.symm)))).symm
    · intro e
      have r : (x : Ordinal.{u}) + 1 < α := e ▸ z.2
      rw [show z = ⟨x + 1, r⟩ from Subtype.ext e, key r]
  · rw [fst_iff l, fst_iff (gm l), emb_up h1 h2 l]
    set e := log ω ((y : Ordinal.{u}) - x)
    have key (r : (x : Ordinal.{u}) + ω ^ (e + 1) < α) : (g ⟨x + ω ^ (e + 1), r⟩ : Ordinal.{u}) = g x + ω ^ (h e + 1) := by rw [h2, h5 e (step_small r)]
    constructor
    · intro q
      have xz : x < z := gm.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by rw [q]; exact lt_add_pw _ _))
      have ez : (x : Ordinal.{u}) + (z - x) = z := Ordinal.add_sub_cancel_of_le xz.le
      have lg := emb_up h1 h2 xz
      rw [q, Ordinal.add_sub_cancel, log_opow one_lt_omega0] at lg
      have de : ω ^ e < α := step_small ((stp_le (Subtype.coe_lt_coe.mpr l)).trans_lt y.2)
      have dz : ω ^ log ω ((z : Ordinal.{u}) - x) < α := step_small ((stp_le (Subtype.coe_lt_coe.mpr xz)).trans_lt z.2)
      have le : e < log ω ((z : Ordinal.{u}) - x) := (h1.lt_iff_lt de dz).mp (by rw [← lg]; exact lt_add_of_pos_right _ one_pos)
      have r : (x : Ordinal.{u}) + ω ^ (e + 1) ≤ z := by
        rw [← ez]
        refine (add_le_add_iff_left _).mpr (((opow_le_opow_iff_right one_lt_omega0).mpr ?_).trans (opow_log_le_self ω (sub_pos' (Subtype.coe_lt_coe.mpr xz))))
        rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt le
      exact (congrArg Subtype.val (gm.injective (Subtype.ext ((key (r.trans_lt z.2)).trans q.symm)))).symm
    · intro q
      have r : (x : Ordinal.{u}) + ω ^ (e + 1) < α := q ▸ z.2
      rw [show z = ⟨x + ω ^ (e + 1), r⟩ from Subtype.ext q, key r]

/-- The embeddings are embeddings of `mrb`. -/
theorem EmbN.toB {g : Iio α → Iio β} (hg : EmbN g) : EmbB g := by
  obtain ⟨h, h1, h2, h3, h4, -⟩ := hg
  exact embB_of h1 h2 (fun a => by rw [h3 _ rfl]; exact lz_zero) h4

/-! ### The ceiling -/

/-- Each finite tuple is part of a copy that does not go above it, except for 0. -/
theorem hull_copyN (a : 0 < α) (ρ : Fin m → Iio α) : ∃ (D : enx.{u}.Pat) (c : Fin (enx.size D) → Iio α) (s : Fin m → Fin (enx.size D)), enx.Copy D ⟨α, a⟩ c ∧ ρ = c ∘ s ∧
    ∀ i, (c i : Ordinal.{u}) = 0 ∨ ∃ j, c i ≤ ρ j := by
  obtain ⟨D, c, G, hc, sub, mn⟩ := exists_copyN (Set.finite_range ρ) a
  choose s hs using fun i => sub ⟨i, rfl⟩
  refine ⟨⟨D, G⟩, c, s, hc, funext fun i => (hs i).symm, fun i => ?_⟩
  refine mn {z | (z : Ordinal.{u}) = 0 ∨ ∃ j, z ≤ ρ j} ?_ (by rintro _ ⟨j, rfl⟩; exact .inr ⟨j, le_rfl⟩) ⟨i, rfl⟩
  have up {y z : Iio α} (h : (y : Ordinal.{u}) = 0 ∨ ∃ j, y ≤ ρ j) (l : z ≤ y) : (z : Ordinal.{u}) = 0 ∨ ∃ j, z ≤ ρ j := by
    rcases h with h | ⟨j, h⟩
    · exact .inl (nonpos_iff_eq_zero.mp (h ▸ (Subtype.coe_le_coe.mpr l)))
    · exact .inr ⟨j, l.trans h⟩
  refine clN_iff.mpr ⟨fun o h => .inl h, cl_iff.mpr fun x _ y hy l => up hy (stp_le l), fun x _ z hz e h p ep => up hz ?_, fun δ p hp ep y ey => up hp ?_⟩
  · exact Subtype.coe_le_coe.mp (by rw [ep, h]; exact le_add_self)
  · exact Subtype.coe_le_coe.mp (by rw [ep, ey]; exact (opow_le_opow_iff_right one_lt_omega0).mpr le_self_add)

/-- **Each finite tuple of points is the image of a tuple below ω^(ω·ω) under an embedding.** -/
theorem from_belowN (a : 0 < α) (ρ : Fin m → Iio α) : ∃ (γ : Ordinal.{u}) (g : Iio Wn.{u} → Iio γ) (ρ' : Fin m → Iio Wn.{u}), EmbN g ∧ ∀ i, (g (ρ' i) : Ordinal.{u}) = ρ i := by
  obtain ⟨D, c, s, hc, rfl, -⟩ := hull_copyN a ρ
  obtain ⟨γ, g, hg, H⟩ := from_leastN D.2 hc
  exact ⟨γ, g, fun i => ⟨pn D.1 (s i).val, pn_low _ _⟩, hg, fun i => H (s i)⟩

theorem inv_sameN {R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (H : Inv EmbN R) {D : Dn} (G : GoodN D) (s : Fin m → Fin D.1.1) {c : Fin D.1.1 → Iio α} (hc : CopyN D c) :
    R α (c ∘ s) ↔ R Wn fun i => ⟨pn D (s i).val, pn_low _ _⟩ := by
  obtain ⟨γ, g, hg, K⟩ := from_leastN G hc
  rw [← H.2 _ _ g hg]
  exact H.1 _ _ _ _ fun i => (K (s i)).symm

theorem wn_pos : (0 : Ordinal.{u}) < Wn := pw_pos _

/-- **The new ceiling.** A property of m-tuples that the embeddings keep and reflect (1) holds for a tuple below ω^(ω·ω) if it holds for any tuple, and (2) is given by a set of patterns with places. -/
theorem ceilingN {R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (H : Inv EmbN R) :
    (∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), 0 < α → R α ρ → ∃ ρ' : Fin m → Iio Wn.{u}, R _ ρ') ∧
    ∃ L : Set (Σ D : enx.{u}.Pat, Fin m → Fin (enx.size D)), ∀ (α : enx.{u}.World) (ρ : Fin m → Iio α.1),
      R α.1 ρ ↔ ∃ q ∈ L, ∃ c : Fin (enx.size q.1) → Iio α.1, enx.Copy q.1 α c ∧ ρ = c ∘ q.2 := by
  constructor
  · intro α ρ a h
    obtain ⟨D, c, s, hc, rfl, -⟩ := hull_copyN a ρ
    exact ⟨_, (inv_sameN H D.2 s hc).mp h⟩
  · refine ⟨{q | R Wn fun i => ⟨pn q.1.1 (q.2 i).val, pn_low _ _⟩}, fun α ρ => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨D, c, s, hc, rfl, -⟩ := hull_copyN α.2 ρ
      exact ⟨⟨D, s⟩, (inv_sameN H D.2 s hc).mp h, c, hc, rfl⟩
    · rintro ⟨⟨D, s⟩, q, c, hc, rfl⟩
      exact (inv_sameN H D.2 s hc).mpr q

/-- **A calculus of points along ordinals whose copies the embeddings `EmbN` keep and reflect gets nothing new above ω^(ω·ω).** -/
theorem ceilingN_level {P : Type v} (size : P → ℕ) (Copy : ∀ (p : P) (α : Ordinal.{u}), (Fin (size p) → Iio α) → Prop) (H : ∀ p, Inv EmbN (Copy p)) (p : P) :
    ((∃ α, 0 < α ∧ ∃ c, Copy p α c) → ∃ c, Copy p Wn c) ∧
    ∀ (α : Ordinal.{u}) (c : Fin (size p) → Iio α), Copy p α c → (∀ d, Copy p α d → c ≤ d) → ∀ i, (c i : Ordinal.{u}) < Wn := by
  refine ⟨fun ⟨α, a, c, h⟩ => (ceilingN (H p)).1 α c a h, fun α c h l i => ?_⟩
  obtain ⟨d, hd⟩ := (ceilingN (H p)).1 α c (lt_of_le_of_lt zero_le (c i).2) h
  by_cases k : α ≤ Wn
  · exact (c i).2.trans_le k
  · have b (i) : (d i : Ordinal.{u}) < α := (d i).2.trans (not_le.mp k)
    exact (Subtype.coe_le_coe.mpr (l (fun i => ⟨d i, b i⟩) (((H p).1 _ _ d (fun i => ⟨d i, b i⟩) fun _ => rfl).mp hd) i)).trans_lt (d i).2

/-! ### Which properties are of this kind -/

/-- Everything that the embeddings of `mrb` keep and reflect: order, comparison of distances, `Tight`, `Fixed`, finite partial maps that belong to a mover, … -/
theorem Inv.ofB {R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (h : Inv EmbB R) : Inv EmbN R := ⟨h.1, fun α β g hg => h.2 α β g hg.toB⟩

theorem inv_fst (i j k : Fin m) : Inv EmbN.{u} fun _ ρ => Fst (ρ i) (ρ j) (ρ k) :=
  ⟨fun _ _ _ _ e => fst_val (e i) (e j) (e k), fun _ _ _ hg ρ => embN_fst hg (ρ i) (ρ j) (ρ k)⟩

/-- z is the first point above y that is `Tight` over x and not the first point that can stay, for no way of moving x. -/
def Nlim (x y z : Iio α) : Prop := IsLeast {z | y < z ∧ Tight x z ∧ ¬ ∃ w, Fst x w z} z

/-- **The ceiling is not the last word**: "the next limit exponent" is defined from movers and order, too, and is not kept by the embeddings. -/
theorem nlim_not_inv : ¬ Inv EmbN.{u} fun _ (ρ : Fin 3 → _) => Nlim (ρ 0) (ρ 1) (ρ 2) := by
  intro H
  obtain ⟨γ, g, hg, val⟩ := exists_replaceN (ξ := fun a : ℕ => ov (2 * a, 0)) (by simp [ov])
    (fun a => by
      have : ov.{u} (2 * a, 0) + ω = ov (2 * a + 1, 0) := by simp [ov, mul_add]
      rw [this, ← not_lt, ← right_ov _ _ trivial trivial]; simp [nlp])
    fun a => ov_lim (2 * a + 1)
  let P (l : List (ℕ × ℕ)) : Iio Wn.{u} := ⟨sm ov l, smp_low l⟩
  let ρ : Fin 3 → Iio Wn.{u} := ![P [], P [(0, 0)], P [(1, 0)]]
  have r0 : (ρ 0 : Ordinal.{u}) = 0 := rfl
  have r1 : (ρ 1 : Ordinal.{u}) = 1 := by change sm ov [(0, 0)] = 1; simp [sm, ov]
  have r2 : (ρ 2 : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) := by change sm ov [(1, 0)] = _; simp [sm, ov]
  have g0 : (g (ρ 0) : Ordinal.{u}) = 0 := val []
  have g1 : (g (ρ 1) : Ordinal.{u}) = 1 := (val [(0, 0)]).trans (by simp [sm, ov])
  have g2 : (g (ρ 2) : Ordinal.{u}) = ω ^ ov.{u} (2, 0) := (val [(1, 0)]).trans (by simp [sm])
  have lo : ¬ Mk (ω : Ordinal.{u}) := by have := lim_add (0 : Ordinal.{u}); rwa [zero_add] at this
  have mem {δ : Ordinal.{u}} {x y z : Iio δ} (hx : (x : Ordinal.{u}) = 0) (hy : (y : Ordinal.{u}) = 1) (hz : (z : Ordinal.{u}) = ω ^ (ω : Ordinal.{u})) : y < z ∧ Tight x z ∧ ¬ ∃ w, Fst x w z := by
    have e : (z : Ordinal.{u}) = x + ω ^ (ω : Ordinal.{u}) := by rw [hx, hz, zero_add]
    refine ⟨Subtype.coe_lt_coe.mp ?_, tight_iff.mpr ⟨_, e⟩, (mark_iff e).not.mpr lo⟩
    rw [hy, hz]; conv_lhs => rw [← opow_zero ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr omega0_pos
  have k : Nlim (ρ 0) (ρ 1) (ρ 2) := by
    refine ⟨mem r0 r1 r2, fun w ⟨_, t, n⟩ => ?_⟩
    obtain ⟨c, hc⟩ := tight_iff.mp t
    rw [mark_iff hc] at n
    have := lim_step (pos_iff_ne_zero.mpr fun h => n (.inl h)) n
    rw [zero_add] at this
    refine Subtype.coe_le_coe.mp ?_
    rw [r2, hc, r0, zero_add]; exact (opow_le_opow_iff_right one_lt_omega0).mpr this
  have k' : Nlim (g (ρ 0)) (g (ρ 1)) (g (ρ 2)) := (H.2 _ _ g hg ρ).mpr k
  have lt : ω ^ (ω : Ordinal.{u}) < (g (ρ 2) : Ordinal.{u}) := by
    rw [g2]; refine (opow_lt_opow_iff_right one_lt_omega0).mpr ?_
    have : (ω : Ordinal.{u}) = ov (1, 0) := by simp [ov]
    conv_lhs => rw [this]
    exact (right_ov _ _ trivial trivial).mp (by simp [nlp])
  have := k'.2 (show (⟨ω ^ (ω : Ordinal.{u}), lt.trans (g (ρ 2)).2⟩ : Iio γ) ∈ _ from mem g0 g1 rfl)
  exact absurd lt (not_lt.mpr this)

/-! ### Minimal copies -/

/-- **The minimal tuples with a property that the embeddings keep and reflect.** There is one finite set L of patterns with places, for all worlds, such that these parts of all copies have the property,
the minimal tuples with the property are exactly these parts of the least copies, and below each tuple with the property there is such a part. -/
theorem min_partsN {R : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop} (H : Inv EmbN R) : ∃ L : Set (Σ D : enx.{u}.Pat, Fin m → Fin (enx.size D)), L.Finite ∧
    (∀ q ∈ L, ∀ (α : enx.{u}.World) (c : Fin (enx.size q.1) → Iio α.1), enx.Copy q.1 α c → R α.1 (c ∘ q.2)) ∧
    (∀ (α : enx.{u}.World) (ρ : Fin m → Iio α.1), Minimal (R α.1) ρ ↔ ∃ q ∈ L, ∃ c : Fin (enx.size q.1) → Iio α.1, enx.LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
    ∀ (α : enx.{u}.World) (ρ : Fin m → Iio α.1), R α.1 ρ → ∃ q ∈ L, ∃ c : Fin (enx.size q.1) → Iio α.1, enx.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
  have below {α : enx.{u}.World} {ρ : Fin m → Iio α.1} (h : R α.1 ρ) : ∃ (D : enx.{u}.Pat) (c : Fin (enx.size D) → Iio α.1) (s : Fin m → Fin (enx.size D)), enx.LeastCopy D α c ∧
      R α.1 (c ∘ s) ∧ (∀ i, c (s i) ≤ ρ i) ∧ ∀ i, (c i : Ordinal.{u}) = 0 ∨ ∃ j, c i ≤ ρ j := by
    obtain ⟨D, d, s, hd, rfl, top⟩ := hull_copyN α.2 ρ
    obtain ⟨c, hc, -⟩ := enx_least D α ⟨d, hd⟩
    exact ⟨D, c, s, hc, (inv_sameN H D.2 s hc.1).mpr ((inv_sameN H D.2 s hd).mp h), fun i => hc.2 d hd _,
      fun i => (top i).imp (fun z => nonpos_iff_eq_zero.mp ((Subtype.coe_le_coe.mpr (hc.2 d hd i)).trans_eq z)) fun ⟨j, l⟩ => ⟨j, (hc.2 d hd i).trans l⟩⟩
  let W : enx.{u}.World := ⟨Wn, wn_pos⟩
  let A : Set (Fin m → Iio W.1) := {μ | Minimal (R W.1) μ}
  have fA : A.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _)
  have T (μ : A) : ∃ q : Σ D : enx.{u}.Pat, Fin m → Fin (enx.size D), ∃ c : Fin (enx.size q.1) → Iio W.1, enx.LeastCopy q.1 W c ∧ μ.1 = c ∘ q.2 ∧
      ∀ i, (c i : Ordinal.{u}) = 0 ∨ ∃ j, c i ≤ μ.1 j := by
    obtain ⟨D, c, s, h1, h2, h3, h4⟩ := below μ.2.1
    have e : μ.1 = c ∘ s := le_antisymm (μ.2.2 h2 h3) h3
    exact ⟨⟨D, s⟩, c, h1, e, h4⟩
  choose f hf using T
  have := fA.to_subtype
  have one : ∀ q ∈ Set.range f, ∀ (α : enx.{u}.World) (c : Fin (enx.size q.1) → Iio α.1), enx.Copy q.1 α c → R α.1 (c ∘ q.2) := by
    rintro _ ⟨μ, rfl⟩ α c hc
    obtain ⟨d, h1, h2, -⟩ := hf μ
    exact (inv_sameN H (f μ).1.2 _ hc).mpr ((inv_sameN H (f μ).1.2 _ h1.1).mp (h2 ▸ μ.2.1))
  have three : ∀ (α : enx.{u}.World) (ρ : Fin m → Iio α.1), R α.1 ρ → ∃ q ∈ Set.range f, ∃ c : Fin (enx.size q.1) → Iio α.1, enx.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
    intro α ρ h
    obtain ⟨D, c, s, h1, h2, h3, -⟩ := below h
    let ν : Fin m → Iio W.1 := fun i => ⟨c (s i), by rw [least_valN h1]; exact pn_low _ _⟩
    obtain ⟨μ, l, hμ⟩ := exists_minimal_le_of_wellFoundedLT (R W.1) ν ((H.1 α.1 W.1 (c ∘ s) ν fun _ => rfl).mp h2)
    obtain ⟨d, k1, k2, k3⟩ := hf ⟨μ, hμ⟩
    have o : enx.Occurs (f ⟨μ, hμ⟩).1 α := by
      refine (occursN_iff (f ⟨μ, hμ⟩).1.2).mpr fun i hi => ?_
      have := least_valN k1 ⟨i, hi⟩
      rw [← this]
      rcases k3 ⟨i, hi⟩ with z | ⟨j, lj⟩
      · rw [z]; exact α.2
      · exact (Subtype.coe_le_coe.mpr (lj.trans (l j))).trans_lt (c (s j)).2
    obtain ⟨e, he, ve⟩ := enx_least _ α o
    refine ⟨_, ⟨⟨μ, hμ⟩, rfl⟩, e, he, fun i => le_trans (Subtype.coe_le_coe.mp ?_) (h3 i)⟩
    have a : (μ i : Ordinal.{u}) = d ((f ⟨μ, hμ⟩).2 i) := congrArg (fun x : Fin m → Iio W.1 => (x i : Ordinal.{u})) k2
    rw [ve, ← least_valN k1, ← a]
    exact Subtype.coe_le_coe.mpr (l i)
  refine ⟨Set.range f, Set.finite_range f, one, fun α ρ => ⟨fun h => ?_, ?_⟩, three⟩
  · obtain ⟨q, hq, c, hc, l⟩ := three α ρ h.1
    exact ⟨q, hq, c, hc, le_antisymm (h.2 (one q hq α c hc.1) l) l⟩
  · rintro ⟨q, hq, c, hc, rfl⟩
    refine ⟨one q hq α c hc.1, fun ρ' h' l i => ?_⟩
    obtain ⟨μ, rfl⟩ := hq
    obtain ⟨d, k1, k2, -⟩ := hf μ
    have a (i : Fin m) : (μ.1 i : Ordinal.{u}) = c ((f μ).2 i) := by
      rw [least_valN hc, ← least_valN k1]; exact congrArg (fun x : Fin m → Iio W.1 => (x i : Ordinal.{u})) k2
    let ν : Fin m → Iio W.1 := fun i => ⟨ρ' i, by have := (Subtype.coe_le_coe.mpr (l i)).trans_eq (a i).symm; exact this.trans_lt (μ.1 i).2⟩
    have := μ.2.2 ((H.1 α.1 W.1 ρ' ν fun _ => rfl).mp h') (fun i => Subtype.coe_le_coe.mp ((Subtype.coe_le_coe.mpr (l i)).trans_eq (a i).symm)) i
    exact Subtype.coe_le_coe.mp ((a i).symm.trans_le (Subtype.coe_le_coe.mpr this))

/-! ### The representation theorem -/

/-- In a closed tuple the marks are seen in the tuple itself. -/
theorem mark_in {n : ℕ} {x : Fin n → Iio α} (hx : StrictMono x) (n0 : 0 < n) (c : ClN (Set.range x)) (s : ℕ) (hs : s + 1 < n) : (∃ y, Fst (x ⟨s, by omega⟩) y (x ⟨s+1, hs⟩)) ↔
    ∃ j k : Fin n, x ⟨0, n0⟩ < x k ∧ Tight (x ⟨0, n0⟩) (x k) ∧ (Easier (x ⟨0, n0⟩) (x k) (x ⟨s, by omega⟩) (x ⟨s+1, hs⟩) ∧ Easier (x ⟨s, by omega⟩) (x ⟨s+1, hs⟩) (x ⟨0, n0⟩) (x k)) ∧
      Fst (x ⟨0, n0⟩) (x j) (x k) := by
  obtain ⟨z, ε, H, an, dn⟩ := (clN_tuple hx n0).mp c
  have anc (s : ℕ) (hs : s < n - 1) : ∃ k : Fin n, (x k : Ordinal.{u}) = ω ^ ε s := by
    obtain ⟨r, hr, e1, e2⟩ := an s hs
    exact ⟨⟨r+1, by omega⟩, by rw [st_anchor H (fun _ => z) (show r + 1 < n by omega) e2, e1]⟩
  have l : x ⟨s, by omega⟩ < x ⟨s+1, hs⟩ := hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s))
  rw [mark_iff (H s hs)]
  constructor
  · intro m
    obtain ⟨k, hk⟩ := anc s (by omega)
    have tk : Tight (x ⟨0, n0⟩) (x k) := tight_iff.mpr ⟨ε s, by rw [hk, z, zero_add]⟩
    have ea : Easier (x ⟨0, n0⟩) (x k) (x ⟨s, by omega⟩) (x ⟨s+1, hs⟩) ∧ Easier (x ⟨s, by omega⟩) (x ⟨s+1, hs⟩) (x ⟨0, n0⟩) (x k) := by
      constructor
      · rw [easier_iff tk.1.le l.le, hk, z, Ordinal.sub_zero, H s hs, Ordinal.add_sub_cancel]
      · rw [easier_iff l.le tk.1.le, hk, z, Ordinal.sub_zero, H s hs, Ordinal.add_sub_cancel]
    rcases m with e | ⟨δ, e⟩
    · exact ⟨⟨0, n0⟩, k, tk.1, tk, ea, fst_self.mpr (by rw [hk, e, z, opow_zero, zero_add])⟩
    · obtain ⟨t, ht, e'⟩ := dn s (by omega) δ e
      obtain ⟨j, hj⟩ := anc t ht
      have oj : x ⟨0, n0⟩ < x j := Subtype.coe_lt_coe.mp (by rw [z, hj]; exact pw_pos _)
      exact ⟨j, k, tk.1, tk, ea, (fst_iff oj).mpr (by rw [hk, hj, z, zero_add, Ordinal.sub_zero, log_opow one_lt_omega0, e', e])⟩
  · rintro ⟨j, k, ok, tk, ⟨e1, e2⟩, f⟩
    obtain ⟨c, hc⟩ := tight_iff.mp tk
    rw [easier_iff ok.le l.le, hc, H s hs, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel] at e1
    rw [easier_iff l.le ok.le, hc, H s hs, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel] at e2
    have : c = ε s := (opow_right_inj one_lt_omega0).mp (le_antisymm e1 e2)
    rw [← this]; exact (mark_iff hc).mp ⟨_, f⟩

/-- Two sets are isomorphic: `Easier`, `Tight` and `Fst`. -/
def IsoN (S : Set (Iio α)) (S' : Set (Iio β)) : Prop := ∃ f : S ≃o S',
  (∀ x x' y y' : S, x ≤ x' → y ≤ y' → (Easier x.1 x'.1 y.1 y'.1 ↔ Easier (f x).1 (f x').1 (f y).1 (f y').1)) ∧ (∀ x y : S, x < y → (Tight x.1 y.1 ↔ Tight (f x).1 (f y).1)) ∧
  ∀ x y z : S, Fst x.1 y.1 z.1 ↔ Fst (f x).1 (f y).1 (f z).1

theorem isoN_iff (a : 0 < α) {S : Set (Iio α)} {S' : Set (Iio β)} (hS : S.Finite) (cS : ClN S) (cS' : ClN S') :
    (∃ (D : Dn) (c : Fin D.1.1 → Iio α) (c' : Fin D.1.1 → Iio β), GoodN D ∧ CopyN D c ∧ CopyN D c' ∧ Set.range c = S ∧ Set.range c' = S') ↔ IsoN S S' := by
  constructor
  · rintro ⟨D, c, c', G, h, h', rfl, rfl⟩
    let a := (h.1.1.orderIso c)
    let b := (h'.1.1.orderIso c')
    refine ⟨a.symm.trans b, fun x x' y y' l l' => ?_, fun x y l => ?_, fun x y z => ?_⟩
    · obtain ⟨i, rfl⟩ := a.surjective x; obtain ⟨i', rfl⟩ := a.surjective x'
      obtain ⟨j, rfl⟩ := a.surjective y; obtain ⟨j', rfl⟩ := a.surjective y'
      simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
      exact (h.1.2.1 i i' j j' (a.le_iff_le.mp l) (a.le_iff_le.mp l')).symm.trans (h'.1.2.1 i i' j j' (a.le_iff_le.mp l) (a.le_iff_le.mp l'))
    · obtain ⟨i, rfl⟩ := a.surjective x; obtain ⟨j, rfl⟩ := a.surjective y
      simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
      exact (h.1.2.2 i j (a.lt_iff_lt.mp l)).symm.trans (h'.1.2.2 i j (a.lt_iff_lt.mp l))
    · obtain ⟨i, rfl⟩ := a.surjective x; obtain ⟨j, rfl⟩ := a.surjective y; obtain ⟨k, rfl⟩ := a.surjective z
      simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
      let s : Fin 3 → Fin D.1.1 := ![i, j, k]
      exact (inv_sameN (inv_fst 0 1 2) G s h).trans (inv_sameN (inv_fst 0 1 2) G s h').symm
  · rintro ⟨f, f1, f2, f3⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
    have n0 : 0 < n := by
      obtain ⟨i, -⟩ := cS.1 ⟨0, a⟩ (low_iff.mpr rfl); exact lt_of_le_of_lt (Nat.zero_le _) i.2
    obtain ⟨G, hc⟩ := diagN_copy hx n0 cS
    let y : Fin n → Iio β := fun i => (f ⟨x i, ⟨i, rfl⟩⟩).1
    have hy : StrictMono y := fun i j l => f.strictMono (Subtype.mk_lt_mk.mpr (hx l))
    have ry : Set.range y = S' := by
      ext z; constructor
      · rintro ⟨i, rfl⟩; exact (f _).2
      · intro hz
        obtain ⟨⟨_, ⟨i, rfl⟩⟩, e⟩ := f.surjective ⟨z, hz⟩
        exact ⟨i, congrArg Subtype.val e⟩
    have cy : ClN (Set.range y) := ry ▸ cS'
    have ea (i j k l : Fin n) (a : i ≤ j) (b : k ≤ l) : Easier (x i) (x j) (x k) (x l) ↔ Easier (y i) (y j) (y k) (y l) :=
      f1 ⟨x i, ⟨i, rfl⟩⟩ ⟨x j, ⟨j, rfl⟩⟩ ⟨x k, ⟨k, rfl⟩⟩ ⟨x l, ⟨l, rfl⟩⟩ (hx.monotone a) (hx.monotone b)
    have ti (i j : Fin n) (a : i < j) : Tight (x i) (x j) ↔ Tight (y i) (y j) := f2 ⟨x i, ⟨i, rfl⟩⟩ ⟨x j, ⟨j, rfl⟩⟩ (hx a)
    have fs (i j k : Fin n) : Fst (x i) (x j) (x k) ↔ Fst (y i) (y j) (y k) := f3 ⟨x i, ⟨i, rfl⟩⟩ ⟨x j, ⟨j, rfl⟩⟩ ⟨x k, ⟨k, rfl⟩⟩
    refine ⟨diagN x, x, y, G, hc, ⟨⟨hy, fun i j k l a b => (hc.1.2.1 i j k l a b).trans (ea i j k l a b), fun i j a => (hc.1.2.2 i j a).trans (ti i j a)⟩, cy, fun s hs => ?_⟩, rfl, ry⟩
    have hs : s + 1 < n := hs
    refine (hc.2.2 s hs).trans ((mark_in hx n0 cS s hs).trans (Iff.trans ?_ (mark_in hy n0 cy s hs).symm))
    refine exists₂_congr fun j k => ?_
    rw [hx.lt_iff_lt, hy.lt_iff_lt]
    refine and_congr_right fun l => ?_
    have l' : (⟨s, by omega⟩ : Fin n) ≤ ⟨s+1, hs⟩ := Fin.mk_le_mk.mpr (Nat.le_succ s)
    exact and_congr (ti _ _ l) (and_congr (and_congr (ea _ _ _ _ l.le l') (ea _ _ _ _ l' l.le)) (fs _ _ _))

/-- **The representation theorem.** (1) The copies of the patterns are exactly the finite closed sets of points. (2) Two such sets, in any two worlds, are copies of one pattern iff they are isomorphic
for `Easier`, `Tight` and `Fst`. (3) A set is a copy of a pattern in one way. (4) Every pattern has a copy in every world α ≥ ω^(ω·ω). -/
theorem enx_rep :
    (∀ (α : enx.{u}.World) (S : Set (Iio α.1)), (∃ (D : enx.{u}.Pat) (c : Fin (enx.size D) → Iio α.1), enx.Copy D α c ∧ Set.range c = S) ↔ S.Finite ∧ ClN S) ∧
    (∀ (α β : enx.{u}.World) (S : Set (Iio α.1)) (S' : Set (Iio β.1)), S.Finite → ClN S → ClN S' → ((∃ (D : enx.{u}.Pat) (c : Fin (enx.size D) → Iio α.1) (c' : Fin (enx.size D) → Iio β.1),
      enx.Copy D α c ∧ enx.Copy D β c' ∧ Set.range c = S ∧ Set.range c' = S') ↔ IsoN S S')) ∧
    (∀ (α : enx.{u}.World) (D : enx.{u}.Pat) (c c' : Fin (enx.size D) → Iio α.1), enx.Copy D α c → enx.Copy D α c' → Set.range c = Set.range c' → c = c') ∧
    ∀ (α : enx.{u}.World) (D : enx.{u}.Pat), Wn ≤ α.1 → enx.Occurs D α := by
  refine ⟨fun α S => ⟨?_, ?_⟩, fun α β S S' hS cS cS' => ?_, fun α D c c' h h' e => ?_, enx_large⟩
  · rintro ⟨D, c, h, rfl⟩; exact ⟨Set.finite_range c, h.2.1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple h1
    have n0 : 0 < n := by
      obtain ⟨i, -⟩ := h2.1 ⟨0, α.2⟩ (low_iff.mpr rfl); exact lt_of_le_of_lt (Nat.zero_le _) i.2
    exact ⟨⟨diagN x, (diagN_copy hx n0 h2).1⟩, x, (diagN_copy hx n0 h2).2, rfl⟩
  · rw [← isoN_iff α.2 hS cS cS']
    exact ⟨fun ⟨D, c, c', h⟩ => ⟨D.1, c, c', D.2, h⟩, fun ⟨D, c, c', G, h⟩ => ⟨⟨D, G⟩, c, c', h⟩⟩
  · exact (h.1.1.range_inj h'.1.1).mp e

#print axioms from_leastN
#print axioms embN_fst
#print axioms ceilingN
#print axioms ceilingN_level
#print axioms min_partsN
#print axioms enx_rep
#print axioms nlim_not_inv

end LogicUnity.CrossRepo.MainBenchEnx

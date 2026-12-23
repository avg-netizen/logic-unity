import MeasColSet

/-!
# Which facts are missing for recovery

`lim_recover` (in `RoadCrossRootMainMeasColLevel`): the maps that carry order, limits and points are not the maps that come from the index orders.

* `kmap_sc`, `kmap_nl`: the maps from the index orders respect "next element" and "next limit" (also the least element and the least limit).
* `named_agree`: a map that carries copies and respects these two functions agrees with a map from the index orders **at all named elements**
  κ_j + ω·a + b.
* `facts_short`: that is all: if M_I is well-founded, some map of the image of κ to itself carries copies, respects both functions and is not a map
  from the index order. It moves the ordinals from ω² to ω³, which have no names. So no finite number of steps "next element", "next limit"
  is enough; one needs facts x = F(κ_{i₁}, …, κ_{iₙ}) for all functions F in L_δ[V], and then recovery is close to the definition of the maps.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v b

/-- Positions and `Der`. -/
theorem pos_derk {O : Type b} [LinearOrder O] [WellFoundedLT O] (k : ℕ) : ∀ x : O, Der k x ↔ Der k (pos x) := by
  have ne (x : O) : (∃ y, y < x) ↔ ∃ o, o < pos x :=
    ⟨fun ⟨y, h⟩ => ⟨_, pos_lt.mpr h⟩, fun ⟨_, h⟩ => let ⟨y, h1, _⟩ := pos_init h; ⟨y, h1⟩⟩
  induction k with
  | zero => exact ne
  | succ k ih =>
    refine fun x => and_congr (ne x) ⟨fun h o ho => ?_, fun h y hy => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := pos_init ho
      obtain ⟨z, h1, h2, h3⟩ := h y hy
      exact ⟨_, pos_lt.mpr h1, pos_lt.mpr h2, (ih z).mp h3⟩
    · obtain ⟨o, h1, h2, h3⟩ := h _ (pos_lt.mpr hy)
      obtain ⟨z, hz, rfl⟩ := pos_init h1
      exact ⟨z, hz, pos_lt.mp h2, (ih z).mpr h3⟩

theorem der_ge {k : ℕ} {a : Ordinal.{b}} (h : Der k a) : ω ^ k ≤ a := by
  obtain ⟨h1, h2⟩ := (der_iff k a).mp h
  exact Ordinal.le_of_dvd h1 h2

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- Points are multiples of ω^k for every k. -/
theorem pt_derk (k : ℕ) (i : I) : Der k (kpt hE H i) := by
  cases k with
  | zero => exact (pt_der hE H i).1
  | succ k =>
    refine ⟨(pt_der hE H i).1, fun y hy => ?_⟩
    obtain ⟨z, h1, h2, h3⟩ := pt_const hE H (I := I) (Q := fun S x y => S.E x y ∧ S.Dr k y)
      ((Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).and (bd_dr k ⟨1, fun _ _ => rfl⟩)) (fun a ha => by
        obtain ⟨b, hb, l, d⟩ := der_unb hE H k a ha
        exact ⟨b, hb, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, (drZ k b).mpr d⟩) i y.1 hy
    exact ⟨KI.mk' hE H (x := kpt hE H i) h1, h1, h2, (dr_ki hE H k _).mp h3⟩

/-! ### The maps from the index orders respect the two functions -/

section Maps
variable {σ : I → J} (hσ : StrictMono σ)

theorem ksc_unique {x : WithBot (KI hE H J)} {y : KI hE H J} (h1 : x < y) (h2 : ∀ z : KI hE H J, x < z → y ≤ z) : y = ksc hE H x :=
  le_antisymm (h2 _ ((ki_grid hE H).sc1 x)) ((ki_grid hE H).sc2 x y h1)
theorem knl_unique {x : WithBot (KI hE H J)} {y : KI hE H J} (h1 : x < y) (d : Der 1 y) (h2 : ∀ z : KI hE H J, x < z → Der 1 z → y ≤ z) : y = knl hE H x :=
  le_antisymm (h2 _ ((ki_grid hE H).nl1 x) ((ki_grid hE H).nl3 x)) ((ki_grid hE H).nl2 x y h1 d)

theorem kmap_sc (x : WithBot (KI hE H I)) : kmap hE H hσ (ksc hE H x) = ksc hE H (x.map (kmap hE H hσ)) := by
  have G := ki_grid hE H (I := I)
  have v {n : ℕ} (i : Fin n) : Vr.{u+1} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  induction x using WithBot.recBotCoe with
  | bot =>
    refine ksc_unique hE H (WithBot.bot_lt_coe _) fun z _ => not_lt.mp fun l => ?_
    have : (siterS hE H J).Emp (kmap hE H hσ (ksc hE H ⊥)).1 := (map_bd hE H hσ (bd_emp (v 0)) fun _ : Fin 1 => (ksc hE H (⊥ : WithBot (KI hE H I))).1).mpr fun z hz =>
      absurd (G.sc2 ⊥ (KI.mk' hE H hz) (WithBot.bot_lt_coe _)) (not_le.mpr hz)
    exact this z.1 l
  | coe x =>
    refine Subtype.ext ((ksc_suc hE H (kmap hE H hσ x) _).mp ?_)
    have := (map_bd hE H hσ (bd_suc (v 0) (v 1)) ![x.1, (ksc hE H (x : WithBot (KI hE H I))).1]).mpr ((ksc_suc hE H x _).mpr rfl)
    exact this

theorem kmap_nl (x : WithBot (KI hE H I)) : kmap hE H hσ (knl hE H x) = knl hE H (x.map (kmap hE H hσ)) := by
  have G := ki_grid hE H (I := I)
  have v {n : ℕ} (i : Fin n) : Vr.{u+1} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have d := (kmap_der hE H hσ 1 _).mpr (G.nl3 x)
  induction x using WithBot.recBotCoe with
  | bot =>
    refine knl_unique hE H (WithBot.bot_lt_coe _) d fun z _ dz => not_lt.mp fun l => ?_
    have := (map_bd hE H hσ (Bd.all (n := 1) (Q := fun S x z => ¬ S.Dr 1 z) (v 0) (bd_dr 1 .last).not) fun _ => (knl hE H (⊥ : WithBot (KI hE H I))).1).mpr
      fun z hz k => absurd (G.nl2 ⊥ (KI.mk' hE H hz) (WithBot.bot_lt_coe _) ((dr_ki hE H 1 _).mp k)) (not_le.mpr hz)
    exact this z.1 l ((dr_ki hE H 1 z).mpr dz)
  | coe x =>
    refine knl_unique hE H (WithBot.coe_lt_coe.mpr (kmap_mono hE H hσ (WithBot.coe_lt_coe.mp (G.nl1 x)))) d fun z hz dz => not_lt.mp fun l => ?_
    have := (map_bd hE H hσ (Bd.all (n := 2) (Q := fun S p z => S.E (p 0) z → ¬ S.Dr 1 z) (v 1) ((Bd.mem (v 0) (v 2)).imp (bd_dr 1 (v 2)).not))
      ![x.1, (knl hE H (x : WithBot (KI hE H I))).1]).mpr
      fun z hz k1 k => absurd (G.nl2 x (KI.mk' hE H hz) (WithBot.coe_lt_coe.mpr k1) ((dr_ki hE H 1 _).mp k)) (not_le.mpr hz)
    exact this z.1 l (WithBot.coe_lt_coe.mp hz) ((dr_ki hE H 1 z).mpr dz)
end Maps

/-- g respects "next element" and "next limit", also at the place before all elements. -/
def Respects (g : KI hE H I → KI hE H J) : Prop :=
  ∀ x : WithBot (KI hE H I), g (ksc hE H x) = ksc hE H (x.map g) ∧ g (knl hE H x) = knl hE H (x.map g)

/-- **At the named elements** a map that carries copies and respects both functions is a map from the index orders. -/
theorem named_agree (gI : MainBench.Good I) {g : KI hE H I → KI hE H J} (h : (limLevel hE H).Carries ⟨I⟩ ⟨J⟩ g) (r : Respects hE H g) :
    ∃ (σ : I → J) (hσ : StrictMono σ), ∀ s (y : KI hE H I), Has I s.1 → valT (ksc hE H) (knl hE H) (kpt hE H (I := I)) s = y → g y = kmap hE H hσ y := by
  obtain ⟨σ, hσ, e⟩ := carries_index hE H ⟨I⟩ ⟨J⟩ h
  refine ⟨σ, hσ, fun s y hs hy => ?_⟩
  obtain ⟨j, a, b⟩ := s
  let E (x : WithBot (KI hE H I)) : Prop := x.map g = x.map (kmap hE H hσ)
  have e0 : E (ptN (kpt hE H (I := I)) j) := by
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨i, hi⟩ := gI j hs
      rw [ptN_eq hi]
      exact congrArg (fun z : KI hE H J => (z : WithBot (KI hE H J))) (e i)
  have e1 (a : ℕ) : E (scN (knl hE H) a (ptN (kpt hE H (I := I)) j)) := by
    induction a with
    | zero => exact e0
    | succ a ih =>
      rw [scN_succ]
      refine congrArg (fun z : KI hE H J => (z : WithBot (KI hE H J))) ?_
      rw [(r _).2, kmap_nl]; exact congrArg _ ih
  have e2 (b : ℕ) : E (scN (ksc hE H) b (scN (knl hE H) a (ptN (kpt hE H (I := I)) j))) := by
    induction b with
    | zero => exact e1 a
    | succ b ih =>
      rw [scN_succ]
      refine congrArg (fun z : KI hE H J => (z : WithBot (KI hE H J))) ?_
      rw [(r _).1, kmap_sc]; exact congrArg _ ih
  have := e2 b
  change E (valT (ksc hE H) (knl hE H) (kpt hE H (I := I)) (j, a, b)) at this
  rw [hy] at this
  exact WithBot.coe_injective this

/-! ### These facts are not enough -/

open Classical in
/-- The ordinals from ω² to ω³ are moved. -/
noncomputable def mv (a : Ordinal.{b}) : Ordinal.{b} := if ω ^ 2 ≤ a ∧ a < ω ^ 3 then ω ^ 2 + a else a

theorem two_three : (ω : Ordinal.{b}) ^ 2 < ω ^ 3 := by
  have h : (ω : Ordinal.{b}) ^ 3 = ω ^ 2 * ω := pow_succ ..
  rw [h]
  exact lt_mul_of_one_lt_right (pow_pos omega0_pos 2) one_lt_omega0
theorem pow_add_lt (k : ℕ) {x y : Ordinal.{b}} (hx : x < ω ^ k) (hy : y < ω ^ k) : x + y < ω ^ k := by
  have := isPrincipal_add_omega0_opow (k : Ordinal.{b})
  rw [opow_natCast] at this
  exact this hx hy

theorem mv_in {a : Ordinal.{b}} (h : ω ^ 2 ≤ a) (h' : a < ω ^ 3) : mv a = ω ^ 2 + a ∧ mv a < ω ^ 3 := by
  have : mv a = ω ^ 2 + a := if_pos ⟨h, h'⟩
  exact ⟨this, this ▸ pow_add_lt 3 two_three h'⟩
theorem mv_out {a : Ordinal.{b}} (h : ¬ (ω ^ 2 ≤ a ∧ a < ω ^ 3)) : mv a = a := if_neg h

theorem mv_mono : StrictMono (mv.{b}) := by
  intro x y l
  by_cases hx : ω ^ 2 ≤ x ∧ x < ω ^ 3
  · by_cases hy : ω ^ 2 ≤ y ∧ y < ω ^ 3
    · rw [(mv_in hx.1 hx.2).1, (mv_in hy.1 hy.2).1]; exact (add_lt_add_iff_left _).mpr l
    · rw [mv_out hy]
      exact (mv_in hx.1 hx.2).2.trans_le (not_lt.mp fun k => hy ⟨hx.1.trans l.le, k⟩)
  · rw [mv_out hx]
    by_cases hy : ω ^ 2 ≤ y ∧ y < ω ^ 3
    · rw [(mv_in hy.1 hy.2).1]; exact l.trans_le le_add_self
    · rwa [mv_out hy]

/-- The map mv commutes with + d, for 0 < d ≤ ω. -/
theorem mv_add (a : Ordinal.{b}) {d : Ordinal.{b}} (hd : d < ω ^ 2) : mv (a + d) = mv a + d := by
  have e1 : ω ^ 2 ≤ a + d ↔ ω ^ 2 ≤ a := ⟨fun h => not_lt.mp fun k => absurd (pow_add_lt 2 k hd) (not_lt.mpr h), fun h => h.trans le_self_add⟩
  have e2 : a + d < ω ^ 3 ↔ a < ω ^ 3 := ⟨fun h => le_self_add.trans_lt h, fun h => pow_add_lt 3 h (hd.trans two_three)⟩
  by_cases h : ω ^ 2 ≤ a ∧ a < ω ^ 3
  · rw [(mv_in h.1 h.2).1, (mv_in (e1.mpr h.1) (e2.mpr h.2)).1, add_assoc]
  · rw [mv_out h, mv_out (by rwa [e1, e2])]

theorem mv_lim (a : Ordinal.{b}) : Order.IsSuccLimit (mv a) ↔ Order.IsSuccLimit a := by
  by_cases h : ω ^ 2 ≤ a ∧ a < ω ^ 3
  · rw [(mv_in h.1 h.2).1, isSuccLimit_add_iff]
    exact ⟨fun k => k.resolve_right fun k => absurd (k.1 ▸ h.1) (not_le.mpr (pow_pos omega0_pos 2)), .inl⟩
  · rw [mv_out h]

theorem omega_two : (ω : Ordinal.{b}) < ω ^ 2 := by
  rw [pow_two]; exact lt_mul_of_one_lt_right omega0_pos one_lt_omega0

/-- **Order, limits, points, next element and next limit do not determine the maps**, for every I with a well-founded M_I. -/
theorem facts_short [WellFoundedLT (KI hE H I)] : ∃ g : KI hE H I → KI hE H I, (limLevel hE H).Carries ⟨I⟩ ⟨I⟩ g ∧ Respects hE H g ∧ ¬ (limLevel hE H).Emb ⟨I⟩ ⟨I⟩ g := by
  have G := ki_grid hE H (I := I)
  -- there is an element with position ≥ ω³
  obtain ⟨m, hm⟩ : ∃ m : KI hE H I, ω ^ 3 ≤ pos m := by
    obtain ⟨y, hy, d, -⟩ := kap_true hE H (I := I) (Q := fun S k => ∃ y, S.E y k ∧ (S.Dr 3 y ∧ y = y))
      (Bd.ex (Q := fun S x y => S.Dr 3 y ∧ y = y) ⟨0, fun _ _ => rfl⟩ ((bd_dr 3 .last).and (.eq .last .last))) (by
        obtain ⟨b, hb, -, d⟩ := der_unb hE H 3 0 (kap_pos hE H)
        exact ⟨b.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, (drZ 3 b).mpr d, rfl⟩)
    exact ⟨⟨y, hy⟩, der_ge ((pos_derk 3 _).mp ((dr_ki hE H 3 _).mp d))⟩
  have ex (x : KI hE H I) : ∃ y : KI hE H I, pos y = mv (pos x) := by
    by_cases h : ω ^ 2 ≤ pos x ∧ pos x < ω ^ 3
    · obtain ⟨y, -, h⟩ := pos_init ((mv_in h.1 h.2).2.trans_le hm); exact ⟨y, h⟩
    · exact ⟨x, (mv_out h).symm⟩
  choose g hg using ex
  have pinj {x y : KI hE H I} (h : pos x = pos y) : x = y := le_antisymm (pos_le.mp h.le) (pos_le.mp h.ge)
  have h2 : (ω : Ordinal.{u+1}) ^ 2 ≤ ω ^ 3 := two_three.le
  refine ⟨g, (lim_carries hE H ⟨I⟩ ⟨I⟩ g).mpr ⟨fun x y l => ?_, fun x => ⟨?_, ?_⟩⟩, fun x => ⟨pinj ?_, pinj ?_⟩, ?_⟩
  · rw [← pos_lt, hg, hg]; exact mv_mono (pos_lt.mpr l)
  · rw [pos_der G, pos_der G, hg, mv_lim]
  · by_cases h : ω ^ 2 ≤ pos x ∧ pos x < ω ^ 3
    · have big (i : I) : ω ^ 3 ≤ pos (kpt hE H i) := der_ge ((pos_derk 3 _).mp (pt_derk hE H 3 i))
      refine iff_of_false ?_ ?_
      · rintro ⟨i, e⟩
        have := (mv_in h.1 h.2).2
        rw [← hg, e] at this
        exact absurd (big i) (not_le.mpr this)
      · rintro ⟨i, rfl⟩; exact absurd (big i) (not_le.mpr h.2)
    · have : g x = x := pinj (by rw [hg, mv_out h])
      rw [this]
  · rw [hg]
    induction x using WithBot.recBotCoe with
    | bot => rw [WithBot.map_bot, pos_sc_bot G, mv_out fun h => absurd h.1 (not_le.mpr (pow_pos omega0_pos 2))]
    | coe x => rw [WithBot.map_coe, pos_sc G, pos_sc G, hg, mv_add _ (one_lt_omega0.trans omega_two)]
  · rw [hg]
    induction x using WithBot.recBotCoe with
    | bot => rw [WithBot.map_bot, pos_nl_bot G, mv_out fun h => absurd h.1 (not_le.mpr omega_two)]
    | coe x => rw [WithBot.map_coe, pos_nl_coe G, pos_nl_coe G, hg, mv_add _ omega_two]
  · rintro ⟨σ, hσ, e⟩
    -- the element ω² is the first multiple of ω²
    obtain ⟨x, -, hx⟩ := pos_init (two_three.trans_le hm)
    have dx : Der 2 x := (pos_derk 2 x).mpr ((der_iff 2 _).mpr (by rw [hx]; exact ⟨(pow_pos omega0_pos 2).ne', dvd_refl _⟩))
    have v {n : ℕ} (i : Fin n) : Vr.{u+1} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
    have no := (map_bd hE H hσ (Bd.all (n := 1) (Q := fun S x z => ¬ S.Dr 2 z) (v 0) (bd_dr 2 .last).not) fun _ => x.1).mpr fun z hz k => by
      have := der_ge ((pos_derk 2 _).mp ((dr_ki hE H 2 (KI.mk' hE H hz)).mp k))
      exact absurd (pos_lt.mpr (show KI.mk' hE H hz < x from hz)) (not_lt.mpr (hx ▸ this))
    have l : x < g x := by
      rw [← pos_lt, hg, (mv_in hx.ge (hx ▸ two_three)).1, hx]
      exact lt_add_of_pos_right _ (pow_pos omega0_pos 2)
    have e' : g x = kmap hE H hσ x := congrFun e x
    rw [e'] at l
    exact no x.1 l ((dr_ki hE H 2 x).mpr dx)

end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.named_agree
#print axioms LogicUnity.CrossRepo.MainCoitPart.facts_short

import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpMap

/-!
# Movers given by a rule on exponents

* `lift H`: for a strictly increasing H the map ω^a + ω^b + … ↦ ω^(H a) + ω^(H b) + …; `lift_sm`: this holds for all sums, also if terms are absorbed; `lift_strict`.
* `bar h`: h on ℕ, and the identity from ω on. `mv b h x` = ω^(b 0) + ω^(b 1) + … + `lift (bar h) x`. `mv_strict`: it is a mover of every order.
* `mv_add`: for h = id it is ξ ↦ β + ξ, for every β < ω^ω; `mv_mul`: for h = (n ↦ n+1), b = [], it is ξ ↦ ω·ξ.
* `sums_eq`: when a sum of two nonincreasing sums is a given nonincreasing sum.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm put ltG Right Down sm_put down_put ltG_iff sm_inj pw_pos pw_absorb sm_lt)
open LogicUnity.CrossRepo.MainMeasBoth (exists_sum sm_app cast_strict sm_val)

set_option autoImplicit false

universe u v

section
variable {A : Type v} {lt : A → A → Bool}

/-- Terms before a larger one are dropped. -/
def nm (lt : A → A → Bool) (l : List A) : List A := l.foldr (put lt) []

theorem nm_mem {P : A → Prop} : ∀ {l : List A}, (∀ a ∈ l, P a) → ∀ a ∈ nm lt l, P a
  | [], _, a, h => absurd h List.not_mem_nil
  | b :: l, H, a, h => by
    have h : a ∈ put lt b (nm lt l) := h
    have ih := nm_mem (l := l) fun a h => H a (by simp [h])
    cases e : nm lt l with
    | nil => rw [e] at h; simp only [put, List.mem_singleton] at h; exact h ▸ H b (by simp)
    | cons c L =>
      rw [e] at h ih
      simp only [put] at h
      split at h
      · exact ih a h
      · rcases List.mem_cons.mp h with rfl | h
        exacts [H _ (by simp), ih a h]

theorem nm_spec {φ : A → Ordinal.{u}} {P : A → Prop} (R : Right lt φ P) : ∀ {l : List A}, (∀ a ∈ l, P a) → sm φ (nm lt l) = sm φ l ∧ Down lt (nm lt l)
  | [], _ => ⟨rfl, List.Pairwise.nil⟩
  | b :: l, H => by
    have H' : ∀ a ∈ l, P a := fun a h => H a (by simp [h])
    obtain ⟨h1, h2⟩ := nm_spec R H'
    have e : nm lt (b :: l) = put lt b (nm lt l) := rfl
    rw [e, sm_put R (H b (by simp)) (nm_mem H'), h1]
    exact ⟨rfl, down_put R (H b (by simp)) (nm_mem H') h2⟩

/-- The comparison of two sums. -/
def le2 (lt : A → A → Bool) (l l' : List A) : Bool := !ltG lt (nm lt l') (nm lt l)

theorem le2_iff {φ : A → Ordinal.{u}} {P : A → Prop} (R : Right lt φ P) {l l' : List A} (h : ∀ a ∈ l, P a) (h' : ∀ a ∈ l', P a) : le2 lt l l' = true ↔ sm φ l ≤ sm φ l' := by
  have := ltG_iff R (nm_mem h') (nm_mem h) (nm_spec R h').2 (nm_spec R h).2
  rw [(nm_spec R h').1, (nm_spec R h).1] at this
  rw [le2, ← not_lt, ← this]; simp

theorem smA_app (φ : A → Ordinal.{u}) : ∀ l l' : List A, sm φ (l ++ l') = sm φ l + sm φ l'
  | [], _ => (zero_add _).symm
  | a :: l, l' => by rw [List.cons_append, sm, sm, smA_app φ l l', add_assoc]

theorem sm_map {B : Type*} (f : B → A) (φ : A → Ordinal.{u}) : ∀ l : List B, sm φ (l.map f) = sm (φ ∘ f) l
  | [] => rfl
  | a :: l => by rw [List.map_cons, sm, sm, sm_map f φ l]; rfl

theorem sm_congr {φ ψ : A → Ordinal.{u}} : ∀ {l : List A}, (∀ a ∈ l, φ a = ψ a) → sm φ l = sm ψ l
  | [], _ => rfl
  | a :: l, h => by rw [sm, sm, h a (by simp), sm_congr fun b hb => h b (by simp [hb])]

end

open Classical in
/-- The comparison of exponents. -/
noncomputable def ol (a b : Ordinal.{u}) : Bool := decide (a < b)

theorem ol_right {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) : Right ol H fun _ => True := fun a b _ _ => by simp [ol, hH.lt_iff_lt]

theorem id_right : Right ol (id : Ordinal.{u} → Ordinal.{u}) fun _ => True := ol_right strictMono_id

/-- **The map that replaces the exponents by H.** -/
noncomputable def lift (H : Ordinal.{u} → Ordinal.{u}) (x : Ordinal.{u}) : Ordinal.{u} := sm H (exists_sum x).choose

section
variable {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H)
include hH

/-- **This is right for every way to write x.** -/
theorem lift_sm (L : List Ordinal.{u}) : lift H (sm id L) = sm H L := by
  have e := (exists_sum (sm id L)).choose_spec
  set M := (exists_sum (sm id L)).choose with hM
  have a := nm_spec (lt := ol) id_right.{u} (l := L) fun _ _ => trivial
  have b := nm_spec (lt := ol) id_right.{u} (l := M) fun _ _ => trivial
  have := sm_inj id_right.{u} (fun _ _ => trivial) (fun _ _ => trivial) b.2 a.2 (by rw [a.1, b.1, e])
  rw [List.map_id, List.map_id] at this
  change sm H M = _
  rw [← (nm_spec (ol_right hH) (l := M) fun _ _ => trivial).1, this, (nm_spec (ol_right hH) (l := L) fun _ _ => trivial).1]

theorem lift_strict : StrictMono (lift H) := by
  intro x y l
  obtain ⟨L, rfl⟩ := exists_sum x
  obtain ⟨M, rfl⟩ := exists_sum y
  rw [lift_sm hH, lift_sm hH]
  have a := le2_iff (id_right.{u}) (l := M) (l' := L) (fun _ _ => trivial) fun _ _ => trivial
  have b := le2_iff (ol_right hH) (l := M) (l' := L) (fun _ _ => trivial) fun _ _ => trivial
  rw [← not_le, ← b, a, not_le]; exact l

theorem lift_zero : lift H 0 = 0 := lift_sm hH []

theorem lift_pw (c : Ordinal.{u}) : lift H (ω ^ c) = ω ^ H c := by
  have := lift_sm hH [c]
  simpa [sm] using this

end

theorem lift_id (x : Ordinal.{u}) : lift id x = x := (exists_sum x).choose_spec

/-! ### The movers -/

/-- h below ω, the identity from ω on. -/
noncomputable def bar (h : ℕ → ℕ) (e : Ordinal.{u}) : Ordinal.{u} := if e < ω then (h (toNat e) : Ordinal.{u}) else e
where
  /-- The number of a finite ordinal. -/
  toNat (e : Ordinal.{u}) : ℕ := Cardinal.toNat e.card

theorem bar_nat (h : ℕ → ℕ) (n : ℕ) : bar.{u} h n = h n := by
  rw [bar, if_pos (natCast_lt_omega0 n)]; simp [bar.toNat]

theorem bar_big (h : ℕ → ℕ) {e : Ordinal.{u}} (he : ω ≤ e) : bar h e = e := if_neg (not_lt.mpr he)

theorem bar_strict {h : ℕ → ℕ} (hh : StrictMono h) : StrictMono (bar.{u} h) := by
  intro x y l
  rcases lt_or_ge y ω with hy | hy
  · obtain ⟨n, rfl⟩ := lt_omega0.mp hy
    obtain ⟨m, rfl⟩ := lt_omega0.mp (l.trans hy)
    rw [bar_nat, bar_nat]; exact Nat.cast_lt.mpr (hh (Nat.cast_lt.mp l))
  · rw [bar_big h hy]
    rcases lt_or_ge x ω with hx | hx
    · obtain ⟨m, rfl⟩ := lt_omega0.mp hx
      rw [bar_nat]; exact (natCast_lt_omega0 _).trans_le hy
    · rw [bar_big h hx]; exact l

/-- **The mover of the rule h and the list b.** -/
noncomputable def mv (b : List ℕ) (h : ℕ → ℕ) (x : Ordinal.{u}) : Ordinal.{u} := sm Nat.cast b + lift (bar h) x

theorem mv_strict (b : List ℕ) {h : ℕ → ℕ} (hh : StrictMono h) : StrictMono (mv.{u} b h) := fun _ _ l => (add_lt_add_iff_left _).mpr (lift_strict (bar_strict hh) l)

/-- **All movers ξ ↦ β + ξ with β < ω^ω.** -/
theorem mv_add {β : Ordinal.{u}} (hβ : β < ω ^ (ω : Ordinal.{u})) : ∃ b : List ℕ, mv.{u} b id = fun x => β + x := by
  obtain ⟨b, e⟩ := MainMeasCalc.exists_val β hβ
  refine ⟨b, funext fun x => ?_⟩
  have : bar.{u} id = id := funext fun e => by
    rcases lt_or_ge e ω with h | h
    · obtain ⟨n, rfl⟩ := lt_omega0.mp h; rw [bar_nat]; rfl
    · exact bar_big id h
  rw [mv, this, lift_id, sm_val, e]

/-- ξ ↦ 1 + ξ. -/
theorem mv_one : mv.{u} [0] id = fun x => 1 + x := by
  funext x
  have : bar.{u} id = id := funext fun e => by
    rcases lt_or_ge e ω with h | h
    · obtain ⟨n, rfl⟩ := lt_omega0.mp h; rw [bar_nat]; rfl
    · exact bar_big id h
  rw [mv, this, lift_id]; simp [sm]

/-- **ξ ↦ ω·ξ.** -/
theorem mv_mul : mv.{u} [] Nat.succ = fun x => ω * x := by
  have hs : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h
  have one (e : Ordinal.{u}) : bar Nat.succ e = 1 + e := by
    rcases lt_or_ge e ω with h | h
    · obtain ⟨n, rfl⟩ := lt_omega0.mp h; rw [bar_nat, Nat.succ_eq_one_add]; push_cast; rfl
    · rw [bar_big _ h, one_add_of_omega0_le h]
  have key : ∀ L : List Ordinal.{u}, sm (bar Nat.succ) L = ω * sm id L := by
    intro L
    induction L with
    | nil => simp [sm]
    | cons a L ih => rw [sm, sm, mul_add, ← ih, one, opow_add, opow_one]; rfl
  funext x
  obtain ⟨L, rfl⟩ := exists_sum x
  rw [mv, lift_sm (bar_strict hs), key]; simp [sm]

/-! ### Sums of sums -/

/-- The list does not increase. -/
abbrev Dn (L : List Ordinal.{u}) : Prop := L.Pairwise fun a b => b ≤ a

theorem dn_iff {L : List Ordinal.{u}} : Down ol L ↔ Dn L := by simp [Down, ol, Dn]

theorem sm_dn_inj {L M : List Ordinal.{u}} (hL : Dn L) (hM : Dn M) (e : sm id L = sm id M) : L = M := by
  have := sm_inj id_right.{u} (fun _ _ => trivial) (fun _ _ => trivial) (dn_iff.mpr hL) (dn_iff.mpr hM) e
  rwa [List.map_id, List.map_id] at this

/-- **When the sum of the sums of B and A is the sum of C**: a first part of B stays, the rest is absorbed by A. -/
theorem sums_eq {A B C : List Ordinal.{u}} (hA : Dn A) (hB : Dn B) (hC : Dn C) :
    sm id B + sm id A = sm id C ↔ ∃ m ≤ B.length, C = B.take m ++ A ∧ (m < B.length → ∃ a ∈ A.head?, B.getD m 0 < a) := by
  have back (m : ℕ) (H : m < B.length → ∃ a ∈ A.head?, B.getD m 0 < a) : sm id B + sm id A = sm id (B.take m ++ A) := by
    rw [smA_app]
    rcases Nat.lt_or_ge m B.length with l | l
    · obtain ⟨a, ha, la⟩ := H l
      conv_lhs => rw [← List.take_append_drop m B, smA_app, add_assoc]
      congr 1
      cases A with
      | nil => simp at ha
      | cons a' A =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        refine pw_absorb (γ := a') (sm_lt id_right.{u} fun x hx => ?_) le_self_add
        rw [List.drop_eq_getElem_cons l] at hx
        have d : Dn (B[m] :: B.drop (m+1)) := by rw [← List.drop_eq_getElem_cons l]; exact hB.sublist (List.drop_sublist _ _)
        rw [List.getD_eq_getElem _ _ l] at la
        rcases List.mem_cons.mp hx with rfl | hx
        · exact la
        · exact ((List.pairwise_cons.mp d).1 x hx).trans_lt la
    · rw [List.take_of_length_le l]
  constructor
  · intro e
    obtain ⟨m, hm, H, K⟩ : ∃ m ≤ B.length, (m < B.length → ∃ a ∈ A.head?, B.getD m 0 < a) ∧ Dn (B.take m ++ A) := by
      cases A with
      | nil => exact ⟨B.length, le_rfl, fun l => absurd l (lt_irrefl _), by simpa using hB⟩
      | cons a A =>
        clear e back
        induction B with
        | nil => exact ⟨0, le_rfl, fun l => absurd l (lt_irrefl _), by simpa using hA⟩
        | cons c B ih =>
          rcases lt_or_ge c a with l | l
          · exact ⟨0, Nat.zero_le _, fun _ => ⟨a, by simp, by simpa using l⟩, by simpa using hA⟩
          · obtain ⟨hB1, hB2⟩ := List.pairwise_cons.mp hB
            obtain ⟨m, hm, H, K⟩ := ih hB2
            refine ⟨m+1, by simpa using hm, fun k => by simpa using H (by simpa using k), ?_⟩
            rw [List.take_succ_cons, List.cons_append]
            refine List.pairwise_cons.mpr ⟨fun x hx => ?_, K⟩
            rcases List.mem_append.mp hx with hx | hx
            · exact hB1 x (List.mem_of_mem_take hx)
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact l
              · exact ((List.pairwise_cons.mp hA).1 x hx).trans l
    exact ⟨m, hm, sm_dn_inj hC K (by rw [← e]; exact back m H), H⟩
  · rintro ⟨m, -, rfl, H⟩; exact back m H

end LogicUnity.CrossRepo.MainBenchMrp

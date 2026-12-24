import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysPull

/-!
# Pressing exponents with fixed points

`pressB`: `press` with a finite set B of fixed exponents, all multiples of ω^ω. An exponent e is written as b + e' with b the largest member of B that is ≤ e, and e' is pressed.
`press_sol`: so a solution of a system can be pulled down while all values ω^b with b in B stay fixed; the exponents of the new values are b + f with b in B, f < ω^(J+1).
No calculus of iterates is used here.
-/

namespace LogicUnity.CrossRepo.OrdPar
open Ordinal
open LogicUnity.CrossRepo.OrdSys
open LogicUnity.CrossRepo.MainMeasSum (sm sm_lt)

set_option autoImplicit false

universe u

theorem w_om (j : ℕ) : (ω : Ordinal.{u}) ^ j < ω ^ (ω : Ordinal.{u}) := by
  rw [← opow_natCast]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 j)

/-- A multiple of ω^ω above e is above e + g for all g < ω^ω. -/
theorem jump {b e g : Ordinal.{u}} (hb : ω ^ (ω : Ordinal.{u}) ∣ b) (hg : g < ω ^ (ω : Ordinal.{u})) (l : e < b) : e + g < b := by
  obtain ⟨c, rfl⟩ := hb
  have p : (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≠ 0 := (opow_pos _ omega0_pos).ne'
  have h1 : e / ω ^ (ω : Ordinal.{u}) < c := (Ordinal.lt_mul_iff_div_lt p).mp l
  rw [← Ordinal.div_add_mod e (ω ^ (ω : Ordinal.{u})), add_assoc]
  refine ((add_lt_add_iff_left _).mpr (isPrincipal_add_omega0_opow _ (Ordinal.mod_lt e p) hg)).trans_le ?_
  rw [← mul_succ]; exact mul_le_mul_right (Order.succ_le_of_lt h1) _

/-- The largest member of B that is ≤ e. -/
theorem base (B : Finset Ordinal.{u}) (h0 : 0 ∈ B) (e : Ordinal.{u}) : ∃ b ∈ B, b ≤ e ∧ ∀ c ∈ B, c ≤ e → c ≤ b := by
  classical
  obtain ⟨b, hb, H⟩ := (B.filter (· ≤ e)).exists_max_image id ⟨0, Finset.mem_filter.mpr ⟨h0, zero_le⟩⟩
  exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, fun c hc l => H c (Finset.mem_filter.mpr ⟨hc, l⟩)⟩

/-- **Pressing finitely many exponents, with fixed points.** -/
theorem pressB (B : Finset Ordinal.{u}) (h0 : 0 ∈ B) (hB : ∀ b ∈ B, ω ^ (ω : Ordinal.{u}) ∣ b) (E : Finset Ordinal.{u}) (J : ℕ) :
    ∃ ψ : Ordinal.{u} → Ordinal.{u}, (∀ e ∈ E, ∀ e' ∈ E, e < e' → ψ e < ψ e') ∧ (∀ b ∈ B, ψ b = b) ∧
    (∀ e, ∀ j ≤ J, ψ (e + ω ^ j) = ψ e + ω ^ j) ∧ (∀ e, ψ e ≤ e) ∧ ∀ e, ∃ b ∈ B, ∃ f < ω ^ (J+1), ψ e = b + f := by
  classical
  choose β b1 b2 b3 using base B h0
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := press (E.image fun e => e - β e) J
  have mono {e e' : Ordinal.{u}} (l : e ≤ e') : β e ≤ β e' := b3 e' _ (b1 e) ((b2 e).trans l)
  refine ⟨fun e => β e + ψ (e - β e), fun e he e' he' l => ?_, fun b hb => ?_, fun e j hj => ?_, fun e => ?_, fun e => ⟨_, b1 e, _, h5 _, rfl⟩⟩
  · change β e + ψ (e - β e) < β e' + ψ (e' - β e')
    rcases (mono l.le).lt_or_eq with c | c
    · exact (jump (hB _ (b1 e')) ((h5 _).trans (w_om _)) c).trans_le le_self_add
    · rw [← c]
      refine (add_lt_add_iff_left _).mpr (h1 _ (Finset.mem_image_of_mem _ he) _ ?_ ?_)
      · rw [c]; exact Finset.mem_image_of_mem (fun e => e - β e) he'
      · refine (add_lt_add_iff_left (β e)).mp ?_
        rwa [Ordinal.add_sub_cancel_of_le (b2 e), Ordinal.add_sub_cancel_of_le (c ▸ b2 e')]
  · have : β b = b := le_antisymm (b2 b) (b3 b b hb le_rfl)
    simp only [this, Ordinal.sub_self, h2, add_zero]
  · have e1 : β (e + ω ^ j) = β e := by
      refine le_antisymm (b3 e _ (b1 _) (not_lt.mp fun l => ?_)) (mono le_self_add)
      exact absurd (b2 (e + ω ^ j)) (not_le.mpr (jump (hB _ (b1 _)) (w_om j) l))
    have e2 : e + ω ^ j - β e = (e - β e) + ω ^ j := by
      conv_lhs => rw [← Ordinal.add_sub_cancel_of_le (b2 e), add_assoc]
      rw [Ordinal.add_sub_cancel_of_le (b2 e), Ordinal.add_sub_cancel]
    simp only [e1, e2, h3 _ j hj, add_assoc]
  · exact (add_le_add_right (h4 _) _).trans (Ordinal.add_sub_cancel_of_le (b2 e)).le

/-- **Pulling a solution down with fixed values ω^b, b in B.** -/
theorem press_sol {S : Sys} {J : ℕ} (hJ : Upto S J) {x : ℕ → Ordinal.{u}} (hx : Sol S x) (B : Finset Ordinal.{u}) (h0 : 0 ∈ B)
    (hB : ∀ b ∈ B, ω ^ (ω : Ordinal.{u}) ∣ b) {N : ℕ} (hN : wd S ≤ N) :
    ∃ y : ℕ → Ordinal.{u}, Sol S y ∧ (∀ a, y a ≤ x a) ∧ (∀ a < N, ∀ b ∈ B, x a = ω ^ b → y a = ω ^ b) ∧
      ∀ a, ∃ M : List Ordinal.{u}, y a = sm id M ∧ (N ≤ a → M = []) ∧ ∀ e ∈ M, ∃ b ∈ B, ∃ f < ω ^ (J+1), e = b + f := by
  classical
  choose L d e using fun a => exps (x a)
  let E0 : Finset Ordinal.{u} := B ∪ (Finset.range N).biUnion fun a => (L a).toFinset
  let E : Finset Ordinal.{u} := E0 ∪ (Finset.range (J+1)).biUnion fun j => E0.image (· + ω ^ j)
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := pressB B h0 hB E J
  have in0 {a : ℕ} (ha : a < N) : ∀ e ∈ L a, e ∈ E0 := fun e he =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr ha, List.mem_toFinset.mpr he⟩)
  have inE {a : ℕ} (ha : a < N) : ∀ e ∈ L a, e ∈ E := fun e he => Finset.mem_union_left _ (in0 ha e he)
  have inU {a j : ℕ} (ha : a < N) (hj : j ≤ J) : ∀ e ∈ up j (L a), e ∈ E := fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Finset.mem_image_of_mem _ (in0 ha e' (List.mem_of_mem_take he'))⟩)
  have in1 {b : Ordinal.{u}} (hb : b ∈ B) : ∀ e ∈ [b], e ∈ E := fun e he => by
    rw [List.mem_singleton.mp he]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
  let y (a : ℕ) : Ordinal.{u} := if a < N then sm ψ (L a) else 0
  have ye {a : ℕ} (ha : a < N) : y a = sm ψ (L a) := if_pos ha
  have fix {a : ℕ} (ha : a < N) {b : Ordinal.{u}} (hb : b ∈ B) : x a = ω ^ b ↔ y a = ω ^ b := by
    have o1 : sm id [b] = ω ^ b := add_zero _
    have o2 : sm ψ [b] = ω ^ b := by change ω ^ ψ b + 0 = _; rw [h2 b hb, add_zero]
    rw [ye ha, ← e a]
    conv_lhs => rw [← o1]
    conv_rhs => rw [← o2]
    exact two_eq h1 (inE ha) (in1 hb)
  refine ⟨y, fun f hf => ?_, fun a => ?_, fun a ha b hb => (fix ha hb).mp, fun a => ?_⟩
  · refine Iff.trans ?_ (hx f hf)
    have t := (top_le hf).trans hN
    obtain ⟨f, s⟩ := f
    match f, t with
    | .lt a b, t =>
      have t : max a b + 1 ≤ N := t
      have ha : a < N := by omega
      have hb : b < N := by omega
      change y a < y b ↔ x a < x b
      rw [ye ha, ye hb, ← e a, ← e b]
      exact (two_lt h1 (inE ha) (inE hb)).symm
    | .add a b c, t =>
      have t : max a (max b c) + 1 ≤ N := t
      have ha : a < N := by omega
      have hb : b < N := by omega
      have hc : c < N := by omega
      change y a + y b = y c ↔ x a + x b = x c
      rw [ye ha, ye hb, ye hc, ← e a, ← e b, ← e c, ← MainMeasPat.sm_append, ← MainMeasPat.sm_append]
      refine (two_eq h1 (fun e he => ?_) (inE hc)).symm
      rcases List.mem_append.mp he with he | he
      exacts [inE ha e he, inE hb e he]
    | .mul j a b, t =>
      have t : max a b + 1 ≤ N := t
      have ha : a < N := by omega
      have hb : b < N := by omega
      have hj : j ≤ J := hJ j a b s hf
      change y a * _ = y b ↔ x a * _ = x b
      have dψ : (L a).Pairwise fun p q => ψ q ≤ ψ p := (List.Pairwise.imp_of_mem fun {p q} hp hq (l : q ≤ p) => by
        rcases l.lt_or_eq with l | rfl
        exacts [(h1 q (inE ha q hq) p (inE ha p hp) l).le, le_rfl]) (d a)
      rw [ye ha, ye hb, ← e a, ← e b, ← sm_up (fun e => h3 e j hj) dψ, ← sm_up (ψ := id) (fun _ => rfl) (d a)]
      exact (two_eq h1 (inU ha hj) (inE hb)).symm
    | .one a, t =>
      have ha : a < N := t
      change y a = 1 ↔ x a = 1
      have := (fix ha h0).symm
      rwa [opow_zero] at this
  · by_cases ha : a < N
    · rw [ye ha, ← e a]; exact sm_mono h4 _
    · exact (if_neg ha).trans_le zero_le
  · by_cases ha : a < N
    · refine ⟨(L a).map ψ, by rw [ye ha, sm_map], fun l => absurd ha (not_lt.mpr l), fun e he => ?_⟩
      obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
      exact h5 e'
    · exact ⟨[], if_neg ha, fun _ => rfl, fun _ h => absurd h List.not_mem_nil⟩

end LogicUnity.CrossRepo.OrdPar

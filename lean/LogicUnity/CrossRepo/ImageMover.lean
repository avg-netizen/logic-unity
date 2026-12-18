import LogicUnity.CrossRepo.CompletionLosSeeds

/-! An embedding answers completion.

`MoverI j κ`: `j` is strictly increasing, fixes the points below `κ`, moves `κ`, and every
finite set below `j c` has a pull-back below `c` that inverts `j`, keeps order and keeps the
facts of the image system with completion.

For such a map and an increasing list `A` that starts at `κ` and stays below `j κ`:
* `even_fact`: `A ++ j(A)` is a fact with step `|A|`, if `|A| ≠ 3`;
* `complete`: `A ++ j(A) ++ [c]` is a fact with step `|A|`, if `|A| ≥ 3` and `j (j κ) ≤ c`.
  In the proof the answer to a completion request `us` is `j(us)` (`answer_by_image`). -/

namespace LogicUnity.CrossRepo.ImageMover

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.CompletionLos (answer_iff Place)

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape
local notation "Fct" => SubtleOmega.Fact

structure MoverI (j : Ω → Ω) (κ : Ω) : Prop where
  mono : StrictMono j
  fix : ∀ a < κ, j a = a
  moves : κ < j κ
  back : ∀ c (F : Finset Ω), (∀ p ∈ F, p < j c) → ∃ h : Ω → Ω,
    (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧ (∀ a, j a ∈ F → h (j a) = a) ∧
      (∀ p ∈ F, h p < c) ∧ ∀ ys m, Fct ys m → (∀ y ∈ ys, y ∈ F) → Fct (ys.map h) m

variable {j : Ω → Ω} {κ : Ω}

/-- The reflection clause from the pull-back, for a list whose pins are pairs `(a, j a)`. -/
theorem refl_gen (J : MoverI j κ) {xs : List Ω} {l : ℕ} {c c₀ : Ω} (hκ : κ ∈ xs)
    (pins : ∀ i a b, xs[i]? = some a → xs[i + l]? = some b → b = j a)
    (hc : c ≤ j c₀) (hc0 : c₀ ≤ c) : Refl (BelowR Fct c) xs c l := by
  intro F lt
  obtain ⟨h, hm, hinv, hlt, hk⟩ := J.back c₀ F fun p hp => (lt p hp).trans_le hc
  refine ⟨h, hm, fun y hy below => ?_, fun i a b ha hb bF => ?_, fun ys m low sub => ?_⟩
  · have yk : y < κ := below κ hκ
    have e := J.fix y yk
    have := hinv y (by rw [e]; exact hy)
    rwa [e] at this
  · have e := pins i a b ha hb
    subst e
    exact hinv a bF
  · refine ⟨hk ys m low.1 sub, fun d e => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
    exact (hlt y (sub y hy)).trans_le hc0

/-- Pins of `A ++ B` at step `|A|`, for `B` an initial part of `j(A)`. -/
theorem pins_of {A B : List Ω} (pre : ∀ (i : ℕ) (b : Ω), B[i]? = some b → (A.map j)[i]? = some b) :
    ∀ (i : ℕ) (a b : Ω), (A ++ B)[i]? = some a → (A ++ B)[i + A.length]? = some b → b = j a := by
  intro i a b ha hb
  rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel] at hb
  have hm := pre i b hb
  rw [List.getElem?_map] at hm
  obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hm
  have il : i < A.length := (List.getElem?_eq_some_iff.mp ha').1
  rw [List.getElem?_append_left il, ha'] at ha
  cases ha
  rfl

section Lists

variable (J : MoverI j κ) {A : List Ω} (hd : A.head? = some κ) (inc : A.Pairwise (· < ·))
  (lt : ∀ a ∈ A, a < j κ)

include J hd inc lt

theorem kappa_mem : κ ∈ A := List.mem_of_head? hd

theorem kappa_le : ∀ a ∈ A, κ ≤ a := by
  intro a ha
  cases A with
  | nil => simp at ha
  | cons x A' =>
    simp only [List.head?_cons, Option.some.injEq] at hd
    subst hd
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_rfl
    · exact ((List.pairwise_cons.mp inc).1 a h).le

theorem inc_pair : (A ++ A.map j).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨inc, ?_, fun a ha b hb => ?_⟩
  · rw [List.pairwise_map]
    exact inc.imp fun h => J.mono h
  · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hb
    exact (lt a ha).trans_le (J.mono.monotone (kappa_le J hd inc lt a' ha'))

theorem pair_lt : ∀ x ∈ A ++ A.map j, x < j (j κ) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact (lt x h).trans (J.mono J.moves)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact J.mono (lt a ha)

/-- **Even lists.** `A ++ j(A)` is a fact with step `|A|`, unless `|A| = 3`. -/
theorem even_fact (len : A.length ≠ 3) : Fct (A ++ A.map j) A.length := by
  have ne : A ≠ [] := by
    intro h
    rw [h] at hd
    simp at hd
  have lpos : 0 < A.length := List.length_pos_iff.mpr ne
  have neB : A.map j ≠ [] := by simpa using ne
  have top : (A ++ A.map j).getLast? = some (j (A.getLast ne)) := by
    rw [List.getLast?_append_of_ne_nil _ neB, List.getLast?_map, List.getLast?_eq_some_getLast ne]
    rfl
  refine fact_of_basic top ⟨⟨inc_pair J hd inc lt, lpos, by
    rw [List.length_append, List.length_map]; omega⟩, ?_, fun e _ => absurd e len⟩ ?_
  · rw [List.dropLast_append_of_ne_nil neB]
    refine refl_gen J (c₀ := A.getLast ne) (List.mem_append_left _ (kappa_mem J hd inc lt))
      (pins_of fun i b hb => ?_) le_rfl J.mono.le_apply
    rw [List.dropLast_eq_take, List.getElem?_take] at hb
    split at hb
    · exact hb
    · cases hb
  · rintro ⟨h, -⟩
    simp at h
    omega

end Lists

/-- **An embedding answers completion.** `A ++ j(A) ++ [c]` is a fact with step `|A|` when
`A` starts at `κ`, stays below `j κ`, has length at least `3`, and `j (j κ) ≤ c`. -/
theorem complete (J : MoverI j κ) {c : Ω} (hc : j (j κ) ≤ c) :
    ∀ A : List Ω, A.head? = some κ → A.Pairwise (· < ·) → (∀ a ∈ A, a < j κ) →
      3 ≤ A.length → Fct (A ++ (A.map j ++ [c])) A.length := by
  intro A₀ hd₀ inc₀ lt₀ len₀
  let G : Set (List Ω × ℕ) := {q | ∃ A : List Ω, A.head? = some κ ∧ A.Pairwise (· < ·) ∧
    (∀ a ∈ A, a < j κ) ∧ 3 ≤ A.length ∧ q = (A ++ (A.map j ++ [c]), A.length)}
  refine coinduct c G ?_ _ ⟨A₀, hd₀, inc₀, lt₀, len₀, rfl⟩
  rintro q ⟨A, hd, inc, lt, len, rfl⟩
  have lB : (A.map j).length = A.length := List.length_map _
  have hdl : (A ++ (A.map j ++ [c])).dropLast = A ++ A.map j := by
    rw [← List.append_assoc, List.dropLast_concat]
  have htake : (A ++ (A.map j ++ [c])).take A.length = A := by simp
  have hdrop : (A ++ (A.map j ++ [c])).drop A.length = A.map j ++ [c] := by simp
  have hdrop2 : (A ++ (A.map j ++ [c])).drop (2 * A.length) = [c] := by
    rw [two_mul, ← List.drop_drop, hdrop]
    simp
  have below_c : ∀ x ∈ A ++ A.map j, x < c := fun x hx =>
    (pair_lt J hd inc lt x hx).trans_le hc
  have shape : Shape (A ++ (A.map j ++ [c])) A.length := by
    refine ⟨?_, by omega, by simp⟩
    rw [← List.append_assoc, List.pairwise_append]
    exact ⟨inc_pair J hd inc lt, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton] at hb
      rw [hb]
      exact below_c a ha⟩
  refine ⟨by simp, ⟨shape, ?_, fun _ e => ?_⟩, ?_⟩
  · change Refl (BelowR Fct c) (A ++ (A.map j ++ [c])).dropLast c A.length
    rw [hdl]
    exact refl_gen J (c₀ := c) (List.mem_append_left _ (kappa_mem J hd inc lt))
      (pins_of fun i b hb => hb) J.mono.le_apply le_rfl
  · exfalso
    change (A ++ (A.map j ++ [c])).length = 6 at e
    simp at e
    omega
  · intro suit us req
    change ReqAt (A ++ (A.map j ++ [c])) A.length us at req
    change ∃ ys, Answer (BelowR Fct c) (A ++ (A.map j ++ [c])) A.length us ys ∧
      (fList (A ++ (A.map j ++ [c])) us ys A.length, A.length + us.length) ∈ G
    obtain ⟨une, uinc, upos⟩ := req
    rw [htake, hdrop] at upos
    have uA : ∀ u ∈ us, ∀ a ∈ A, a < u := fun u hu a ha => (upos u hu).1 a ha
    have uj : ∀ u ∈ us, u < j κ := fun u hu =>
      (upos u hu).2 (j κ) (List.mem_append_left _ (List.mem_map_of_mem (kappa_mem J hd inc lt)))
    -- the extended list
    have ext : ∀ t : List Ω, (∀ u ∈ t, u ∈ us) → t.Pairwise (· < ·) →
        (A ++ t).head? = some κ ∧ (A ++ t).Pairwise (· < ·) ∧ ∀ a ∈ A ++ t, a < j κ := by
      intro t sub tinc
      refine ⟨?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil]
        · exact hd
        · intro h
          rw [h] at hd
          simp at hd
      · rw [List.pairwise_append]
        exact ⟨inc, tinc, fun a ha u hu => uA u (sub u hu) a ha⟩
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact lt a h
        · exact uj a (sub a h)
    refine ⟨us.map j, (answer_iff _ _ _ _ _).mpr ⟨⟨by simp, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [List.pairwise_map]
      exact uinc.imp fun h => J.mono h
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      rw [hdl, hdrop2]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with h | h
        · exact (lt x h).trans_le (J.mono.monotone
            ((kappa_le J hd inc lt x h).trans (uA u hu x h).le))
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
          exact J.mono (uA u hu a ha)
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact (J.mono (uj u hu)).trans_le hc
    · intro k hk
      obtain ⟨hd₂, inc₂, lt₂⟩ := ext (us.take (k + 1))
        (fun u hu => List.mem_of_mem_take hu) (uinc.sublist (List.take_sublist _ _))
      have len₂ : (A ++ us.take (k + 1)).length = A.length + k + 1 := by
        rw [List.length_append, List.length_take]
        omega
      have f := even_fact J hd₂ inc₂ lt₂ (by rw [len₂]; omega)
      have e : kList (A ++ (A.map j ++ [c])) us (us.map j) A.length k =
          (A ++ us.take (k + 1)) ++ (A ++ us.take (k + 1)).map j := by
        rw [kList, htake, hdrop, List.dropLast_concat, List.map_append, List.map_take]
        simp only [List.append_assoc]
      rw [e, ← len₂]
      refine ⟨f, fun d hd' => ?_⟩
      exact (pair_lt J hd₂ inc₂ lt₂ d (List.mem_of_getLast? hd')).trans_le hc
    · obtain ⟨hd₃, inc₃, lt₃⟩ := ext us (fun u hu => hu) uinc
      refine ⟨A ++ us, hd₃, inc₃, lt₃, by rw [List.length_append]; omega, ?_⟩
      have e : fList (A ++ (A.map j ++ [c])) us (us.map j) A.length =
          (A ++ us) ++ ((A ++ us).map j ++ [c]) := by
        rw [fList, htake, hdrop, hdrop2, List.dropLast_concat, List.map_append]
        simp only [List.append_assoc]
      rw [e, List.length_append]

/-- The answer used in `complete`: the image of the request. -/
theorem answer_by_image (J : MoverI j κ) {c : Ω} (hc : j (j κ) ≤ c) {A us : List Ω}
    (hd : A.head? = some κ) (inc : (A ++ us).Pairwise (· < ·)) (lt : ∀ a ∈ A ++ us, a < j κ)
    (len : 3 ≤ A.length) :
    Fct (A ++ (A.map j ++ [c])) A.length ∧
      Fct ((A ++ us) ++ ((A ++ us).map j ++ [c])) (A.length + us.length) := by
  have hdA : (A ++ us).head? = some κ := by
    rw [List.head?_append_of_ne_nil]
    · exact hd
    · intro h
      rw [h] at hd
      simp at hd
  refine ⟨complete J hc A hd (List.pairwise_append.mp inc).1
    (fun a ha => lt a (List.mem_append_left _ ha)) len, ?_⟩
  have f := complete J hc (A ++ us) hdA inc lt (by rw [List.length_append]; omega)
  rwa [List.length_append] at f

end LogicUnity.CrossRepo.ImageMover

#print axioms LogicUnity.CrossRepo.ImageMover.even_fact
#print axioms LogicUnity.CrossRepo.ImageMover.complete

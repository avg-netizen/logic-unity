import LogicUnity.CrossRepo.SubtleCompletionIncl
import LogicUnity.CrossRepo.ReflectionCompletion

/-! One completion request, answered by type inclusion.

A completion request at a fact `s = [s₀ … s_(2l)]` of step `l` names points `us` between
`s_(l-1)` and `s_l`; an answer is a list `ys` between `s_(2l-1)` and `s_(2l)` such that the
lists of `ImageAt` are facts.  `image_of_incl`: it suffices that a second list `t`,
whose first `l+1` entries are `s_l … s_(2l)`, carries points `ys` in the same position
relative to `t` as `us` relative to `s`, with every configuration over each prefix
`t_0 … t_(l-1), ys_0 … ys_k` (and over `t_0 … t_(l-1), ys, t_l`) also realized over the
corresponding prefix of `s` and `us`, with parameters below `s₀`.  For `l = 2` the
pointer clause of `Act` also needs the reflection of `[s₂, s₃]` at lowered tops. -/

namespace LogicUnity.CrossRepo.SubtleCompletion

open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The prefix of the lower half of the `k`-th list of a completion request. -/
def low (s us : List Ω) (l k : ℕ) : List Ω := s.take l ++ us.take (k + 1)

/-- The lower half of the last list of a completion request. -/
def lowFull (s us : List Ω) (l : ℕ) : List Ω := s.take l ++ us ++ (s.drop l).take 1

/-- `us` is a completion request at `s` (step `l`). -/
def Req (s : List Ω) (l : ℕ) (us : List Ω) : Prop :=
  us ≠ [] ∧ us.Pairwise (· < ·) ∧
    ∀ u ∈ us, (∀ x ∈ s.take l, x < u) ∧ (∀ x ∈ s.drop l, u < x)

theorem pairwise_append4 {a b c d : List Ω} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (hc : c.Pairwise (· < ·)) (hd : d.Pairwise (· < ·))
    (ab : ∀ x ∈ a, ∀ y ∈ b, x < y) (ac : ∀ x ∈ a, ∀ y ∈ c, x < y) (ad : ∀ x ∈ a, ∀ y ∈ d, x < y)
    (bc : ∀ x ∈ b, ∀ y ∈ c, x < y) (bd : ∀ x ∈ b, ∀ y ∈ d, x < y)
    (cd : ∀ x ∈ c, ∀ y ∈ d, x < y) :
    (a ++ b ++ c ++ d).Pairwise (· < ·) := by
  simp only [List.pairwise_append, List.mem_append]
  refine ⟨⟨⟨ha, hb, ab⟩, hc, ?_⟩, hd, ?_⟩
  · rintro x (hx | hx) y hy
    · exact ac x hx y hy
    · exact bc x hx y hy
  · rintro x ((hx | hx) | hx) y hy
    · exact ad x hx y hy
    · exact bd x hx y hy
    · exact cd x hx y hy

theorem image_of_incl {s t us ys : List Ω} {l : ℕ} (l2 : 2 ≤ l) (ls : s.length = 2 * l + 1)
    (inc : s.Pairwise (· < ·)) (st : t.take (l + 1) = s.drop l)
    (ru : Req s l us) (ry : Req t l ys) (len : ys.length = us.length)
    (ik : ∀ k < us.length, Incl (s[0]'(by omega)) (low t ys l k) (low s us l k))
    (ifull : Incl (s[0]'(by omega)) (lowFull t ys l) (lowFull s us l))
    (ptr : l = 2 → ∀ c, s[3]'(by omega) < c → c ≤ s[4]'(by omega) →
      Refl (Below c) [s[2]'(by omega), s[3]'(by omega)] c 1) :
    ImageAt (system Ω) s l us := by
  set C := (s.drop l).dropLast with hCdef
  have lenC : C.length = l := by simp [C, ls]; omega
  have Ctake : C = (s.drop l).take l := by
    rw [hCdef, List.dropLast_eq_take]; simp [ls]; omega
  have hC : t.take l = C := by
    rw [Ctake, ← st, List.take_take]; simp
  have hE : (t.drop l).take 1 = s.drop (2 * l) := by
    have : (t.take (l+1)).drop l = (t.drop l).take 1 := by
      rw [List.drop_take]; simp
    rw [← this, st, List.drop_drop]; congr 1; omega
  obtain ⟨une, upw, ub⟩ := ru
  obtain ⟨yne, ypw, yb⟩ := ry
  have sp := List.pairwise_append.mp (show (s.take l ++ s.drop l).Pairwise (· < ·) by
    rw [List.take_append_drop]; exact inc)
  have memCs {x : Ω} (h : x ∈ C) : x ∈ s.drop l := List.dropLast_subset _ h
  have memCt {x : Ω} (h : x ∈ C) : x ∈ t.take l := hC ▸ h
  have C0 : 0 < C.length := by omega
  have aC : ∀ x ∈ s.take l, ∀ y ∈ C, x < y := fun x hx y hy => sp.2.2 x hx y (memCs hy)
  have uC : ∀ u ∈ us, ∀ y ∈ C, u < y := fun u hu y hy => (ub u hu).2 y (memCs hy)
  have Cy : ∀ x ∈ C, ∀ y ∈ ys, x < y := fun x hx y hy => (yb y hy).1 x (memCt hx)
  have au : ∀ x ∈ s.take l, ∀ u ∈ us, x < u := fun x hx u hu => (ub u hu).1 x hx
  have uy : ∀ u ∈ us, ∀ y ∈ ys, u < y := fun u hu y hy =>
    (uC u hu _ (List.getElem_mem C0)).trans (Cy _ (List.getElem_mem C0) y hy)
  have ay : ∀ x ∈ s.take l, ∀ y ∈ ys, x < y := fun x hx y hy =>
    (aC x hx _ (List.getElem_mem C0)).trans (Cy _ (List.getElem_mem C0) y hy)
  have topE : s.drop (2 * l) = [s[2 * l]'(by omega)] := by
    apply List.ext_getElem
    · simp [ls]
    · intro n h1 h2
      simp at h2
      simp [show n = 0 by omega]
  have Etop : s[2 * l]'(by omega) ∈ t.drop l := by
    have : s[2 * l]'(by omega) ∈ (t.drop l).take 1 := by rw [hE, topE]; simp
    exact List.mem_of_mem_take this
  have yE : ∀ y ∈ ys, y < s[2 * l]'(by omega) := fun y hy => (yb y hy).2 _ Etop
  have takeE : ∀ x ∈ s.take (2 * l), x < s[2 * l]'(by omega) := by
    have sp2 := List.pairwise_append.mp (show (s.take (2 * l) ++ s.drop (2 * l)).Pairwise (· < ·) by
      rw [List.take_append_drop]; exact inc)
    intro x hx
    exact sp2.2.2 x hx _ (by rw [topE]; simp)
  have aE : ∀ x ∈ s.take l, x < s[2 * l]'(by omega) := fun x hx =>
    takeE x (List.take_subset_take_left _ (by omega) hx)
  have CE : ∀ x ∈ C, x < s[2 * l]'(by omega) := by
    intro x hx
    rw [Ctake, List.take_drop] at hx
    exact takeE x (List.take_subset_take_left _ (by omega) (List.mem_of_mem_drop hx))
  have Ein : s[2 * l]'(by omega) ∈ s.drop l := by
    have h' : (s.drop l)[l]'(by simp; omega) ∈ s.drop l := List.getElem_mem _
    rw [List.getElem_drop] at h'
    have e : s[2 * l]'(by omega) = s[l + l]'(by omega) := by congr 1; omega
    rw [e]; exact h'
  have uE : ∀ u ∈ us, u < s[2 * l]'(by omega) := fun u hu => (ub u hu).2 _ Ein
  have lenA : (s.take l).length = l := by simp [ls]; omega
  have head0 : ∀ r : List Ω, (s.take l ++ r).head? = some (s[0]'(by omega)) := by
    intro r
    rw [List.head?_append, List.head?_take, if_neg (by omega), List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨ys, len, ypw, fun y hy => ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, ?_⟩
  · -- every entry of `s` but the last is below `y`
    have hx' : x ∈ s.take (2 * l) := by
      rw [List.dropLast_eq_take, ls] at hx; simpa using hx
    rw [show 2 * l = l + l by omega, List.take_add] at hx'
    rcases List.mem_append.mp hx' with hx | hx
    · exact ay x hx y hy
    · rw [← Ctake] at hx; exact Cy x hx y hy
  · rw [topE] at hx
    simp at hx
    rw [hx]; exact yE y hy
  · intro k hk
    have lu : (us.take (k + 1)).length = k + 1 := by simp; omega
    have ly : (ys.take (k + 1)).length = k + 1 := by simp; omega
    have tu : ∀ x ∈ us.take (k + 1), x ∈ us := fun x hx => List.mem_of_mem_take hx
    have ty : ∀ x ∈ ys.take (k + 1), x ∈ ys := fun x hx => List.mem_of_mem_take hx
    have inc' : (s.take l ++ us.take (k + 1) ++ C ++ ys.take (k + 1)).Pairwise (· < ·) :=
      pairwise_append4 (inc.sublist (List.take_sublist _ _)) (upw.sublist (List.take_sublist _ _))
        (inc.sublist ((List.dropLast_sublist _).trans (List.drop_sublist _ _)))
        (ypw.sublist (List.take_sublist _ _))
        (fun x hx u hu => au x hx u (tu u hu)) aC (fun x hx y hy => ay x hx y (ty y hy))
        (fun u hu y hy => uC u (tu u hu) y hy) (fun u hu y hy => uy u (tu u hu) y (ty y hy))
        (fun x hx y hy => Cy x hx y (ty y hy))
    have ne : ys.take (k + 1) ≠ [] := by intro h; simp [h] at ly
    set zs := s.take l ++ us.take (k + 1) ++ C ++ ys.take (k + 1) with hz
    have zlen : zs.length = 2 * (l + k + 1) := by simp only [hz, List.length_append, lu, ly, lenA, lenC]; ring
    have top : zs.getLast? = some ((ys.take (k + 1)).getLast ne) := by
      rw [hz, List.getLast?_append, List.getLast?_eq_some_getLast ne]; rfl
    have split : zs = (s.take l ++ us.take (k + 1)) ++ (C ++ ys.take (k + 1)) := by
      simp [hz, List.append_assoc]
    have l1 : (s.take l ++ us.take (k + 1)).length = l + k + 1 := by simp [lenA, lu]; omega
    have hd : zs.head? = some (s[0]'(by omega)) := by
      rw [hz, List.append_assoc, List.append_assoc]; exact head0 _
    apply act_of_incl inc' (by omega) (by omega) top hd
    · rw [show zs.length - (l + k + 1) = l + k + 1 by omega, split, List.drop_left' l1,
        List.take_left' l1, ← hC]
      exact ik k hk
    · intro h3 h6
      obtain rfl : l = 2 := by omega
      obtain rfl : k = 0 := by omega
      have yin : (ys.take 1).getLast ne ∈ ys := ty _ (List.getLast_mem ne)
      have C23 : C = [s[2]'(by omega), s[3]'(by omega)] := by
        rw [Ctake]
        apply List.ext_getElem (by simp; omega)
        intro n h1 h2
        simp at h2
        interval_cases n <;> simp
      have d3 : (zs.drop 3).dropLast = C := by
        rw [split, List.drop_left' (show _ = 3 from l1), List.dropLast_append_of_ne_nil ne]
        have : (ys.take 1).dropLast = [] := by
          rw [List.dropLast_eq_take]; simp [ly]
        simp [this]
      rw [d3, C23]
      apply ptr rfl
      · exact Cy _ (by rw [C23]; simp) _ yin
      · exact (yE _ yin).le
  · -- the last list
    have inc' : (s.take l ++ us ++ C ++ ys ++ s.drop (2 * l)).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨pairwise_append4 (inc.sublist (List.take_sublist _ _)) upw
        (inc.sublist ((List.dropLast_sublist _).trans (List.drop_sublist _ _))) ypw
        au aC ay uC uy Cy, inc.sublist (List.drop_sublist _ _), ?_⟩
      intro x hx e he
      rw [topE] at he; simp at he; rw [he]
      simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact aE x hx
      · exact uE x hx
      · exact CE x hx
      · exact yE x hx
    set zs := s.take l ++ us ++ C ++ ys ++ s.drop (2 * l) with hz
    have zlen : zs.length = 2 * (l + us.length) + 1 := by
      simp only [hz, List.length_append, lenA, lenC, len, topE, List.length_singleton]; ring
    have top : zs.getLast? = some (s[2 * l]'(by omega)) := by
      rw [hz, List.getLast?_append, topE]; simp
    have u0 : 0 < us.length := List.length_pos_iff.mpr une
    have hd : zs.head? = some (s[0]'(by omega)) := by
      rw [hz, List.append_assoc, List.append_assoc, List.append_assoc]; exact head0 _
    apply act_of_incl inc' (by omega) (by omega) top hd
    · have l1 : (s.take l ++ us).length = l + us.length := by simp [lenA]
      have dsplit : zs = (s.take l ++ us) ++ (C ++ ys ++ s.drop (2 * l)) := by
        simp [hz, List.append_assoc]
      have C1 : C = C.take 1 ++ C.drop 1 := (List.take_append_drop 1 C).symm
      have tsplit : zs = (s.take l ++ us ++ C.take 1) ++ (C.drop 1 ++ ys ++ s.drop (2 * l)) := by
        conv_lhs => rw [hz, C1]
        simp [List.append_assoc]
      have l2' : (s.take l ++ us ++ C.take 1).length = zs.length - (l + us.length) := by
        rw [zlen]; simp [lenA, lenC]; omega
      have eT : zs.take (zs.length - (l + us.length)) = lowFull s us l := by
        rw [← l2', tsplit, List.take_left, lowFull, Ctake, List.take_take]
        congr 2
        omega
      have eD : zs.drop (l + us.length) = lowFull t ys l := by
        rw [dsplit, List.drop_left' l1, lowFull, hC, hE, List.append_assoc]
      rw [eT, eD]
      exact ifull
    · intro _ h6
      omega

end LogicUnity.CrossRepo.SubtleCompletion

#print axioms LogicUnity.CrossRepo.SubtleCompletion.image_of_incl

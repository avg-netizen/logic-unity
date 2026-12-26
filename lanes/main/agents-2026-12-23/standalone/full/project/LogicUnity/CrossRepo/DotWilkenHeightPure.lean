-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightPure; 62 of 77 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import Alexander313.Carlson.Semantics
import LogicUnity.CrossRepo.DotAnswerCoreWallRelative

/-! # DotWilkenHeightPure

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeightPure:
`O`, `closed_one`, `cover_one`, `pull_one_linked`, `pull_one_first`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeightPure

open Classical Ordinal

open Alexander313.Carlson

open DotAnswerCoreWall RnCarlson2016Part1Sec2

abbrev O := Ordinal.{0}

variable {r s : BinaryRow} {X Y F : Finset O} {f : O → O} {a b : O}

theorem fone (x : O) : fOp 1 0 x = x := by simp [fOp_zero]

theorem closed_one (S : Set O) : IsRhoClosed 1 S := by
  intro x hx i hi z hz h
  rw [Order.lt_one_iff.mp hi, fone] at h
  exact False.elim (hz.ne h)

theorem cover_one :
    Cover 1 r s X Y f ↔ StrictMonoOn f (↑(X ∪ Y) : Set O) ∧
    (∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, (r x y → r (f x) (f y)) ∧ (s x y → s (f x) (f y))) ∧
    ∀ x ∈ X, f x = x := by
  constructor
  · exact fun h => ⟨h.1.2.1.1, h.1.2.2, h.2⟩
  · rintro ⟨m,h,hx⟩
    refine ⟨⟨closed_one _, ⟨m, ?_⟩, h⟩, hx⟩
    intro x mx y my i hi
    rw [Order.lt_one_iff.mp hi, fone, fone]
    exact ⟨congrArg f, m.injOn mx my⟩

theorem pull_one_linked {p q : O → Prop} (ab : a ≤ b) :
    Pull 1 r s a b (fun y z => p y → q z) ↔ LinkedCondition r s p q a b := by
  classical
  constructor
  · intro h F hF
    let X := F.filter (· < a)
    let Y := F.filter (a ≤ ·)
    have e : X ∪ Y = F := by ext z; simp [X,Y,← and_or_left, lt_or_ge]
    obtain ⟨f, cov, _, ya, hk⟩ := h X Y (fun z hz => (Finset.mem_filter.mp hz).2)
      (fun z hz => ⟨(Finset.mem_filter.mp hz).2,hF z (Finset.mem_filter.mp hz).1⟩)
      (closed_one _)
    obtain ⟨m,h,fx⟩ := cover_one.mp cov
    rw [e] at m h
    refine ⟨f,⟨?_,?_,m,fun x hx y hy => (h x hx y hy).1,
      fun x hx y hy => (h x hx y hy).2⟩,?_⟩
    · intro z hz
      rcases lt_or_ge z a with za|az
      · rwa [fx z (Finset.mem_filter.mpr ⟨hz,za⟩)]
      · exact ya z (Finset.mem_filter.mpr ⟨hz,az⟩)
    · exact fun z hz za => fx z (Finset.mem_filter.mpr ⟨hz,za⟩)
    · exact fun z hz az => hk z (Finset.mem_filter.mpr ⟨hz,az⟩)
  · intro h X Y xa yb _
    have Fb (z : O) (hz : z ∈ X ∪ Y) : z < b := by
      rcases Finset.mem_union.mp hz with hz|hz
      · exact (xa z hz).trans_le ab
      · exact (yb z hz).2
    obtain ⟨f,hf,hside⟩ := h (X ∪ Y) Fb
    let fx (x : O) (hx : x ∈ X) := hf.2.1 x (Finset.mem_union_left _ hx) (xa x hx)
    refine ⟨f,cover_one.mpr ⟨hf.2.2.1,fun x hx y hy => ⟨hf.2.2.2.1 x hx y hy,
      hf.2.2.2.2 x hx y hy⟩,fx⟩,?_,?_,?_⟩
    · intro x hx y hy
      rw [← fx x hx]
      exact hf.2.2.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)
        ((xa x hx).trans_le (yb y hy).1)
    · exact fun y hy => hf.1 y (Finset.mem_union_right _ hy)
    · exact fun y hy => hside y (Finset.mem_union_right _ hy) (yb y hy).1

theorem pull_one_first (ab : a ≤ b) :
    Pull 1 r s a b (fun _ _ => True) ↔ FirstCondition r s a b := by
  let p : O → Prop := fun _ => True
  change Pull 1 r s a b (fun _ _ => True) ↔ _
  have hp : (fun (_ _ : O) => True) = (fun y z => p y → p z) :=
    funext fun _ => funext fun _ => propext ⟨fun _ _ => trivial, fun _ => trivial⟩
  rw [hp, pull_one_linked ab]
  exact ⟨fun h F hF => let ⟨m,hm,_⟩ := h F hF; ⟨m,hm⟩,
    fun h F hF => let ⟨m,hm⟩ := h F hF; ⟨m,hm,fun _ _ _ _ => trivial⟩⟩

end LogicUnity.CrossRepo.DotWilkenHeightPure

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LogicUnity.CrossRepo.DotRecoverFullGapMove

def splice (c : ℚ) (f g : ℚ→ℚ) (x : ℚ) : ℚ :=
  if x≤c then f x else g x

theorem splice_strict {c : ℚ} {f g : ℚ→ℚ} (F : StrictMono f) (G : StrictMono g)
    (E : f c=g c) : StrictMono (splice c f g) := by
  intro x y H
  unfold splice
  by_cases Y : y≤c
  · rw [if_pos (H.le.trans Y),if_pos Y]
    exact F H
  · rw [if_neg Y]
    by_cases X : x≤c
    · rw [if_pos X]
      -- boundary comparison
      exact (F.monotone X).trans_lt (E.trans_lt (G (lt_of_not_ge Y)))
    · rw [if_neg X];exact G H

def segment (a b c d x : ℚ) : ℚ := c + ((d-c)/(b-a))*(x-a)

theorem segment_strict {a b c d : ℚ} (H : a<b) (K : c<d) :
    StrictMono (segment a b c d) := by
  intro x y L
  unfold segment
  have P : 0<(d-c)/(b-a) := div_pos (sub_pos.mpr K) (sub_pos.mpr H)
  exact (add_lt_add_iff_left _).mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right L a) P)

theorem segment_left (a b c d : ℚ) : segment a b c d a=c := by simp [segment]

theorem segment_right {a b c d : ℚ} (H : a<b) : segment a b c d b=d := by
  unfold segment
  field_simp [sub_ne_zero.mpr H.ne']
  ring

def move (L U s t : ℚ) : ℚ→ℚ :=
  splice U (splice s (splice L id (segment L s L t)) (segment s U t U)) id

theorem move_strict {L U s t : ℚ}
    (A : L<s) (B : s<U) (C : L<t) (D : t<U) :
    StrictMono (move L U s t) := by
  have X := splice_strict (c:=L) strictMono_id (segment_strict A C) (by simp [id,segment_left])
  have Y : StrictMono (splice s (splice L id (segment L s L t)) (segment s U t U)) :=
    splice_strict (c:=s) X (segment_strict B D) (by
      rw [splice,if_neg A.not_ge,segment_right A,segment_left])
  apply splice_strict (c:=U) Y strictMono_id
  rw [splice,if_neg B.not_ge,segment_right B]
  rfl

theorem move_value {L U s t : ℚ} (A : L<s) (B : s<U) :
    move L U s t s=t := by
  simp [move,splice,B.le,A.not_ge,segment_right A]

theorem move_fixed_low {L U s t x : ℚ} (A : L<s) (B : s<U) (X : x≤L) :
    move L U s t x=x := by
  simp [move,splice,X,X.trans A.le,X.trans (A.trans B).le]

theorem move_fixed_high {L U s t x : ℚ} (B : s<U) (X : U≤x) :
    move L U s t x=x := by
  rcases X.eq_or_lt with rfl|X
  · simp [move,splice,B.not_ge,segment_right B]
  · simp [move,splice,X.not_ge]

/-- A point can be moved to any other point of the same open
gap of a finite rational parameter set by a single strictly
increasing map fixing every parameter. No appeal to an external
homogeneity theorem is required. -/
theorem gap_move (F : Finset ℚ) (s t : ℚ)
    (H : ∀ x∈F,x<min s t ∨ max s t<x) :
    ∃ f : ℚ→ℚ,StrictMono f ∧ f s=t ∧ ∀ x∈F,f x=x := by
  classical
  let A := F.filter (·<min s t)
  let B := F.filter (max s t<·)
  let L := if h : A.Nonempty then A.max' h else min s t-1
  let U := if h : B.Nonempty then B.min' h else max s t+1
  have LL : L<min s t := by
    by_cases K : A.Nonempty
    · dsimp only [L];rw [dif_pos K]
      exact (Finset.mem_filter.mp (A.max'_mem K)).2
    · dsimp only [L];rw [dif_neg K];linarith
  have UU : max s t<U := by
    by_cases K : B.Nonempty
    · dsimp only [U];rw [dif_pos K]
      exact (Finset.mem_filter.mp (B.min'_mem K)).2
    · dsimp only [U];rw [dif_neg K];linarith
  have Ls := LL.trans_le (min_le_left s t)
  have Lt := LL.trans_le (min_le_right s t)
  have Us := (le_max_left s t).trans_lt UU
  have Ut := (le_max_right s t).trans_lt UU
  refine ⟨move L U s t,move_strict Ls Us Lt Ut,move_value Ls Us,?_⟩
  intro x M
  rcases H x M with Lower|Upper
  · apply move_fixed_low Ls Us
    have Q : x∈A := Finset.mem_filter.mpr ⟨M,Lower⟩
    dsimp only [L];rw [dif_pos ⟨x,Q⟩]
    exact Finset.le_max' _ _ Q
  · apply move_fixed_high Us
    have Q : x∈B := Finset.mem_filter.mpr ⟨M,Upper⟩
    dsimp only [U];rw [dif_pos ⟨x,Q⟩]
    exact Finset.min'_le _ _ Q

theorem splice_onto {c : ℚ} {f g : ℚ→ℚ} (F : StrictMono f) (G : StrictMono g)
    (FS : Function.Surjective f) (GS : Function.Surjective g) (E : f c=g c) :
    Function.Surjective (splice c f g) := by
  intro y
  by_cases Y : y≤f c
  · obtain ⟨x,X⟩ := FS y
    have H : x≤c := F.le_iff_le.mp (by rw [X];exact Y)
    exact ⟨x,by simp [splice,H,X]⟩
  · obtain ⟨x,X⟩ := GS y
    have H : c<x := G.lt_iff_lt.mp (by rw [X,←E];exact lt_of_not_ge Y)
    exact ⟨x,by simp [splice,H.not_ge,X]⟩

theorem segment_onto {a b c d : ℚ} (H : a<b) (K : c<d) :
    Function.Surjective (segment a b c d) := by
  intro x
  refine ⟨a+(x-c)*(b-a)/(d-c),?_⟩
  unfold segment
  field_simp [sub_ne_zero.mpr H.ne',sub_ne_zero.mpr K.ne']
  ring

/-- Every increasing assignment to finitely many rational anchors
extends to a strictly increasing surjective map. The construction
is literal piecewise affine gluing, not an assumed homogeneity law. -/
theorem finite_reindex {l r : List ℚ} (L : l.Pairwise (·<·))
    (R : r.Pairwise (·<·)) (Len : l.length=r.length) :
    ∃ f : ℚ→ℚ,StrictMono f ∧ Function.Surjective f ∧ List.Forall₂ (fun a b=>f a=b) l r := by
  induction l generalizing r with
  | nil =>
    have E : r=[] := List.length_eq_zero_iff.mp Len.symm
    subst r
    exact ⟨id,strictMono_id,Function.surjective_id,.nil⟩
  | cons a l IH =>
    cases r with
    | nil => simp at Len
    | cons b r =>
      obtain ⟨LA,LT⟩ := List.pairwise_cons.mp L
      obtain ⟨RB,RT⟩ := List.pairwise_cons.mp R
      have N : l.length=r.length := by simpa using Len
      cases l with
      | nil =>
        have E : r=[] := List.length_eq_zero_iff.mp N.symm
        subst r
        let f : ℚ→ℚ := fun x=>x+(b-a)
        refine ⟨f,fun x y H=>by dsimp [f];exact (add_lt_add_iff_right _).mpr H,?_,.cons ?_ .nil⟩
        · intro y;exact ⟨y-(b-a),by dsimp [f];ring⟩
        · dsimp [f];ring
      | cons a' l =>
        cases r with
        | nil => simp at N
        | cons b' r =>
          obtain ⟨g,G,GS,Maps⟩ := IH LT RT N
          have LA' := LA a' (by simp)
          have RB' := RB b' (by simp)
          have Match : g a'=b' := by cases Maps with | cons H _ => exact H
          let f := splice a' (segment a a' b b') g
          have E : segment a a' b b' a'=g a' := (segment_right LA').trans Match.symm
          refine ⟨f,splice_strict (segment_strict LA' RB') G E,
            splice_onto (segment_strict LA' RB') G (segment_onto LA' RB') GS E,
            .cons ?_ ?_⟩
          · simp [f,splice,LA'.le,segment_left]
          · have TailMaps : ∀ x∈a'::l,f x=g x := by
              intro x X
              rcases List.mem_cons.mp X with Q|Q
              · subst x; simp [f,splice,E]
              · have H := (List.pairwise_cons.mp LT).1 x Q
                simp [f,splice,H.not_ge]
            have Aux {a b : List ℚ} (R : List.Forall₂ (fun x y=>g x=y) a b)
                (T : ∀ x∈a,f x=g x) : List.Forall₂ (fun x y=>f x=y) a b := by
              induction R with
              | nil => exact .nil
              | @cons x y l r Head Tail HT =>
                exact .cons ((T x (by simp)).trans Head)
                  (HT (fun k M=>T k (List.mem_cons_of_mem _ M)))
            exact Aux Maps TailMaps

#print axioms splice_onto
#print axioms segment_onto
#print axioms finite_reindex
#print axioms move_strict
#print axioms gap_move
end LogicUnity.CrossRepo.DotRecoverFullGapMove

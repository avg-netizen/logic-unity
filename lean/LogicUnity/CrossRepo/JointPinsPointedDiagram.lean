import LogicUnity.CrossRepo.JointPinsMotionInterval
import LogicUnity.CrossRepo.JointPinsSlidingDichotomy

/-!
# Positive diagrams with a marked coordinate

Represent a finite test by its entire positive demand. A copy may
always put the minimum back in place without moving any other point.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}


theorem diagram (l : F.Nonempty) :
    ∃ (k : ℕ) (v : Fin (k+1) → Ω) (D : PosDemand (k+1)),
      Set.range v = F ∧ Realizes D v ∧ ∀ (w : Fin (k+1) → Ω), Realizes D w →
        ∃ f : Ω → Ω, (∀ i, f (v i) = w i) ∧
          ∀ a b, w (Fin.last k) < a → (∀ p ∈ F, p < b → f p = p) → PosCopy a b F f := by
  classical
  obtain ⟨k,d⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr l)
  let v := F.orderEmbOfFin d
  have r : Set.range v = F := Finset.range_orderEmbOfFin F d
  let D : PosDemand (k+1) := Finset.univ.filter fun u =>
    E u.1.1 (padIdx v (v 0) u.2.1) (padIdx v (v 0) u.2.2)
  have s (p : Ω) (b : p ∈ F) : ∃ i, v i = p := by
    change p ∈ Set.range v
    rwa [r]
  refine ⟨k,v,D,r,⟨v.strictMono,fun _ b => (Finset.mem_filter.mp b).2⟩,?_⟩
  intro w h
  let f : Ω → Ω := fun p => if b : p ∈ F then w (s p b).choose else p
  have e (i) : f (v i) = w i := by
    have b : v i ∈ F := Finset.orderEmbOfFin_mem _ _ i
    rw [show f (v i) = w (s (v i) b).choose from dif_pos b,
      v.injective (s (v i) b).choose_spec]
  refine ⟨f,e,?_⟩
  intro a b L fix
  refine ⟨?_,fix,?_,?_⟩
  · intro p u q z h'
    obtain ⟨i,rfl⟩ := s p u
    obtain ⟨j,rfl⟩ := s q z
    rw [e,e]
    exact h.1 (v.strictMono.lt_iff_lt.mp h')
  · intro p u
    obtain ⟨i,rfl⟩ := s p u
    rw [e]
    exact (h.1.monotone (Fin.le_last i)).trans_lt L
  intro n x y b u
  choose I ei using fun i : Fin (n+1) => s _ (u i.val (Nat.le_of_lt_succ i.isLt)).1
  choose J ej using fun i : Fin (n+1) => s _ (u i.val (Nat.le_of_lt_succ i.isLt)).2
  have si : StrictMono I := by
    intro i j a
    rw [←v.strictMono.lt_iff_lt,ei,ei]
    exact b.shape.left _ _ a (Nat.le_of_lt_succ j.isLt)
  have sn : n < k+1 := by simpa using Fintype.card_le_of_injective I si.injective
  let R : RowReq (k+1) := ⟨⟨n,sn⟩,I,J⟩
  have z : R ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.congr ?_ ?_⟩
    · intro i l
      simp only [R,padIdx,dif_pos (Nat.lt_succ_of_le l)]
      exact (ei ⟨i,_⟩).symm
    intro i l
    simp only [R,padIdx,dif_pos (Nat.lt_succ_of_le l)]
    exact (ej ⟨i,_⟩).symm
  refine (h.2 R z).congr ?_ ?_
  · intro i l
    change i ≤ n at l
    simp only [R,padIdx,dif_pos (Nat.lt_succ_of_le l),Function.comp_apply]
    exact (e _).symm.trans (congrArg f (ei ⟨i,Nat.lt_succ_of_le l⟩))
  intro i l
  change i ≤ n at l
  simp only [R,padIdx,dif_pos (Nat.lt_succ_of_le l),Function.comp_apply]
  exact (e _).symm.trans (congrArg f (ej ⟨i,Nat.lt_succ_of_le l⟩))

theorem from_bottom (e : E n x y) (l : x 0 = (o)) : y 0 = (o) := by
  classical
  by_contra d
  have q := lt_of_le_of_ne (botElem_le hreg (y 0)) (Ne.symm d)
  cases n with
  | zero =>
    obtain ⟨g,H⟩ := e.respond {o} (by simpa using q)
    exact (H.bound _ (Finset.mem_singleton_self _)).not_ge (l.le.trans (botElem_le hreg _))
  | succ n =>
    obtain ⟨g,H⟩ := e.respond {o,y 0} (by
      intro p hp
      have v := e.shape.right 0 _ (Nat.zero_lt_succ n) le_rfl
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      exacts [q.trans v,v])
    exact (H.mono _ (by simp) _ (by simp) q).not_ge
      (((H.pin 0 (Nat.zero_le _) (by simp)).trans l).le.trans (botElem_le hreg _))

theorem reset (h : PosCopy a (o) F f) (m : o ∈ F) :
    ∃ g, PosCopy a (o) F g ∧ g (o) = (o) ∧ ∀ p, o < p → g p = f p := by
  classical
  let g : Ω → Ω := fun p => if p = (o) then (o) else f p
  have t : g (o) = (o) := if_pos rfl
  have l (p) (b : o < p) : g p = f p := if_neg b.ne'
  refine ⟨g,⟨?_,fun p _ b => (b.not_ge (botElem_le hreg p)).elim,?_,?_⟩,t,l⟩
  · intro p u q v b
    rw [l q ((botElem_le hreg _).trans_lt b)]
    rcases (botElem_le hreg p).eq_or_lt with rfl|r
    · rw [t];exact (botElem_le hreg _).trans_lt (h.mono _ u _ v b)
    rw [l _ r]; exact h.mono _ u _ v b
  · intro p u
    rcases (botElem_le hreg p).eq_or_lt with rfl|r
    · exact t.trans_lt ((botElem_le hreg _).trans_lt (h.bound _ m))
    rw [l p r];exact h.bound _ u
  intro n x y e v
  have k := h.keep n x y e v
  rcases (botElem_le hreg (x 0)).eq_or_lt with r|r
  · have w := from_bottom hreg e r.symm
    cases n with
    | zero =>
      refine (E.refl (n:=0) (x:=fun _ => (o)) (by omega)).congr ?_ ?_
      · intro i ii;obtain rfl : i = 0 := by omega
        simp [←r,t]
      intro i ii;obtain rfl : i = 0 := by omega
      simp [w,t]
    | succ n =>
      have y' : E (n+1) (cons (f (o)) (fun i => f (x (i+1))))
          (cons (f (o)) (fun i => f (y (i+1)))) := by
        refine k.congr ?_ ?_
        · rintro (_|i) _;exact congrArg f r.symm;rfl
        rintro (_|i) _;exact congrArg f w;rfl
      refine (E_lower_param (botElem_le hreg _) y').congr ?_ ?_
      · rintro (_|i) b
        · exact t.symm.trans (congrArg g r)
        exact (l _ (r.trans_lt (e.shape.left _ _ (Nat.zero_lt_succ i) b))).symm
      rintro (_|i) b
      · rw [Function.comp_apply,w]; exact t.symm
      exact (l _ (w.symm.trans_lt (e.shape.right _ _ (Nat.zero_lt_succ i) b))).symm
  have X (i) (b : i ≤ n) : o < x i := by
    cases i
    · exact r
    exact r.trans (e.shape.left _ _ (by omega) b)
  exact k.congr (fun i b => (l _ (X i b)).symm)
    (fun i b => (l _ ((X i b).trans_le (e.shape.le i b))).symm)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.diagram
#print axioms LogicUnity.CrossRepo.JointPinsRoom.from_bottom
#print axioms LogicUnity.CrossRepo.JointPinsRoom.reset

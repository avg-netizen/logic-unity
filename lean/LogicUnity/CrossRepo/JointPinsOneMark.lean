import LogicUnity.CrossRepo.JointPinsPointTypes

/-!
# A single parameter can witness a strict gap

If a motion at stage one disappears anywhere above it, there
is a concrete kind of counterexample. Only one coordinate needs
to be fixed. The same holds if the motion survives but cannot
be witnessed with the original output bound.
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


variable {D : PosDemand (k+1)} {j : Fin (k+1)}

def Holds (p : Ω) (D : PosDemand (k+1)) (j : Fin (k+1)) :=
  ∃ w : Fin (k+1) → Ω, Realizes D w ∧ w j = p

def OneMark (a q : Ω) :=
  ∀ k (D : PosDemand (k+1)) (j : Fin (k+1)), Holds q D j → Mark a q D j

def Transfer (a p q : Ω) :=
  ∀ k (D : PosDemand (k+1)) (j : Fin (k+1)), Holds q D j → Mark a p D j

theorem Mark.holds (m : Mark a p D j) : Holds p D j := by
  obtain ⟨w,h,e,_⟩ := m
  exact ⟨w,h,e⟩

theorem core_oneMark [NoMaxOrder Ω] (h : Core a) (r : p < a) : OneMark a p := by
  classical
  rintro k D j ⟨w,e,d⟩
  let A := Finset.univ.image w
  have mem (i) : w i ∈ A := by simp [A]
  obtain ⟨f,m,v,l,s⟩ := h.reflect A
  exact ⟨_,e.map mem m s,(v _ (mem j) (d.trans_lt r)).trans d,l _ (mem _)⟩

theorem Transfer.includes (h : Transfer a p q) (b : Ω) : Includes a b p q :=
  fun _ _ _ s => h _ _ _ s.holds

theorem OneMark.transfer (u : OneMark a q) (v : Includes b a p q) : Transfer b p q :=
  fun _ _ _ d => v _ _ _ (u _ _ _ d)

theorem transfer_iff (l : q < C) :
    Transfer a p q ↔ Includes a C p q := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  exact ⟨fun d => d.includes _,(core_oneMark (coreLimit_isCore hreg) l).transfer⟩

theorem oneMark_iff (l : o < q) (v : q < S) :
    OneMark S q ↔ Send (o) S C q q := by
  have sc := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  exact (transfer_iff hreg (a:=(S)) (p:=q) (v.trans_le sc)).trans
    (send_iff hreg l le_rfl v (v.trans_le sc) sc).symm

def nameAt (v : p < a) (D : PosDemand (k+1)) (j : Fin (k+1)) : ParamDemand a (k+1) :=
  (fun i => if i = j then some ⟨p,v⟩ else none,D)

theorem realizes_nameAt (v : p < a) (w : Fin (k+1) → Ω) :
    RealizesParam (nameAt v D j) w ↔ Realizes D w ∧ w j = p := by
  refine ⟨fun e => ⟨e.1,e.2 j ⟨p,v⟩ (by simp [nameAt])⟩,fun e => ⟨e.1,?_⟩⟩
  intro i z b
  simp only [nameAt] at b
  split at b
  · subst i
    cases b
    exact e.2
  contradiction

theorem no_mark_iff (v : p < a) :
    ¬ OneMark a p ↔ ∃ (k : ℕ) (D : PosDemand (k+1)) (j : Fin (k+1)) (t : Ω),
      LeastTopParam (nameAt v D j) t ∧ a ≤ t := by
  classical
  constructor
  · intro h
    unfold OneMark at h
    push Not at h
    obtain ⟨k,D,j,⟨w,d,z⟩,m⟩ := h
    obtain ⟨t,y⟩ := exists_leastTopParam ⟨w,(realizes_nameAt (j:=j) (D:=D) v w).mpr ⟨d,z⟩⟩
    refine ⟨k,D,j,t,y,?_⟩
    obtain ⟨u,f,e⟩ := y.1
    have r := (realizes_nameAt v u).mp f
    exact le_of_not_gt fun l => m ⟨u,r.1,r.2,e.trans_lt l⟩
  rintro ⟨k,D,j,t,h,u⟩ y
  obtain ⟨w,e,_⟩ := h.1
  obtain ⟨r,s⟩ := (realizes_nameAt v w).mp e
  obtain ⟨g,hg,gg,ll⟩ := y k D j ⟨w,r,s⟩
  exact ll.not_ge (u.trans (h.2 g ((realizes_nameAt v g).mpr ⟨hg,gg⟩)))

theorem gap_of_no_mark (v : p < S) (h : ¬ OneMark S p) : S < C := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  exact lt_of_le_of_ne (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
    (fun e => h (core_oneMark ((iterCore_eq_coreLimit_iff_core hreg 1).mp e) v))

theorem Motion.transfer (e : Motion (o) S p q) (h : OneMark S q) :
    Transfer S p q := h.transfer (Send.includes e.2)

theorem Motion.send (e : Motion (o) S p q) (h : OneMark S q) (r : S ≤ a) :
    Send (o) S a p q :=
  (send_iff hreg e.lo e.1.le (e.1.trans e.hi) (e.hi.trans_le r) r).mpr
    ((e.transfer hreg h).includes _)

theorem Motion.higher (e : Motion (o) S p q) (h : OneMark S q) (r : S ≤ a) :
    Motion (o) a p q := by
  apply (motion_iff hreg e.lo e.1 (e.hi.trans_le r)).mpr
  exact fun _ _ _ v => ((e.transfer hreg h).includes a _ _ _ v).raise r

theorem Motion.disappears (e : Motion (o) S p q) (r : S ≤ a)
    (v : ¬Motion (o) a p q) : S < C ∧
      ∃ (k : ℕ) (D : PosDemand (k+1)) (j : Fin (k+1)) (t : Ω),
        LeastTopParam (nameAt e.hi D j) t ∧ S ≤ t := by
  have u : ¬OneMark S q := fun h => v (e.higher hreg h r)
  exact ⟨gap_of_no_mark hreg e.hi u,(no_mark_iff e.hi).mp u⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Mark.holds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.core_oneMark
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Transfer.includes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.OneMark.transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.transfer_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.oneMark_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.realizes_nameAt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.no_mark_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_of_no_mark
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.send
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.higher
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.disappears

import LogicUnity.Lanes.AstraA8.HistoryInterstitialBufferedRead
import LogicUnity.Lanes.AstraA8.HistoryInterstitialFreshSlotsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 2000000

def interior₄ : Pat := base++Worlds.rootBuffer 2 2
def interior₅ : Pat := base++Worlds.rootBuffer 2 3
def interior₇ : Pat := base++Worlds.rootBuffer 2 5
def interior₈ : Pat := base++Worlds.rootBuffer 2 6
def interior₉ := interior₈++[nodeRow 5 9]
def interior₁₀ := interior₉++[nodeRow 8 10]
def interiorOld := interior₁₀++[nodeRow 0 11]
def interiorContext := interior₁₀++[nodeRow 0 11,nodeRow 0 12]
def interiorTest : R := ([5,8,9,11,12,13],2)
def interiorOwner := gapInsert 11
def interiorSlot (x : ℕ) := if x≤2 then x else if x=3 then 5 else x+4

private theorem interior_donor : Unbounded.Real [9,8,7,6,5,4,3] interiorOld := by
  have b : Unbounded.Tape base := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have root : Unbounded.Real [] base :=
    ⟨by decide,(ranked_iff_acc b.1).mp ⟨_,.zero (by decide)⟩⟩
  have u8 : Unbounded.Real [8,7,6,5,4,3] interior₈ := (Worlds.append_rootSlots b root 6).2
  have v9 : Unbounded.Tape interior₉ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v10 : Unbounded.Tape interior₁₀ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v11 : Unbounded.Tape interiorOld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u9 : Unbounded.Real [9,8,7,6,5,4,3] interior₉ :=
    Worlds.Real.cons Unbounded.policy u8 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v9
  have u10 : Unbounded.Real [9,8,7,6,5,4,3] interior₁₀ :=
    Worlds.Real.extend Unbounded.policy u9
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v10
  exact Worlds.Real.extend Unbounded.policy u10
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v11

private theorem interior_receiving : Unbounded.Real [12,11,10,9,8,5] interiorContext := by
  have b : Unbounded.Tape base := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have root : Unbounded.Real [] base :=
    ⟨by decide,(ranked_iff_acc b.1).mp ⟨_,.zero (by decide)⟩⟩
  have u4 : Unbounded.Real [] interior₄ := (Worlds.append_rootSlots b root 2).2.tail.tail
  have v5 : Unbounded.Tape interior₅ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u5 : Unbounded.Real [5] interior₅ :=
    Worlds.Real.cons (K:=interior₄) (D:=[nodeRow 0 5]) Unbounded.policy u4 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v5
  have u7 : Unbounded.Real [5] interior₇ := (Worlds.append_rootSlots v5 u5 2).2.tail.tail
  have v8 : Unbounded.Tape interior₈ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v9 : Unbounded.Tape interior₉ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v10 : Unbounded.Tape interior₁₀ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v11 : Unbounded.Tape interiorOld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v12 : Unbounded.Tape interiorContext := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u8 : Unbounded.Real [8,5] interior₈ :=
    Worlds.Real.cons (K:=interior₇) (D:=[nodeRow 0 8]) Unbounded.policy u7 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v8
  have u9 : Unbounded.Real [9,8,5] interior₉ :=
    Worlds.Real.cons Unbounded.policy u8 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v9
  have u10 : Unbounded.Real [10,9,8,5] interior₁₀ :=
    Worlds.Real.cons Unbounded.policy u9 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v10
  have u11 : Unbounded.Real [11,10,9,8,5] interiorOld :=
    Worlds.Real.cons Unbounded.policy u10 (by decide)
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v11
  exact Worlds.Real.cons (K:=interiorOld) (D:=[nodeRow 0 12]) Unbounded.policy u11 (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) v12

private theorem interior_shadow : RoleShadow interiorOwner interiorOld interiorContext := by
  have v : Valid interiorOld := valid_iff_syntax.mpr (by decide)
  exact roleShadow_insert (H:=interior₁₀) (I:=[nodeRow 0 11]) (U:=[nodeRow 0 11]) (by decide) v

private theorem interior_padding : RootPadding interiorOwner interiorOld interiorContext := by
  intro j hj no
  have few : j<12 := hj
  by_cases early : j<10
  · exact (no (j+1) (by omega) (by change j+1≤11;omega) (by
      unfold interiorOwner gapInsert
      rw [if_pos (by omega)])).elim
  rcases show j=10 ∨ j=11 by omega with rfl|rfl
  · exact ⟨11,12,rfl⟩
  exact (no 11 (by decide) (by decide) (by decide)).elim

private theorem interior_ren :
    Ren (cutLo interiorTest-1) interiorContext.length
      (Worlds.SelfReadNames [8,7,6,5,4,3] interiorOld interiorTest) interiorSlot := by
  refine ⟨by decide,by decide,fun _ z=>.inl z,?_,fun _ z=>.inr (.inr (.inl (by
    change 8<_ at z
    change 9≤_
    omega))),?_,?_⟩
  · intro x z
    unfold interiorSlot
    rw [if_pos z]
  · intro x z
    change 8<x at z
    change interiorSlot x=x+4
    unfold interiorSlot
    rw [if_neg (by omega),if_neg (by omega)]
  · intro a b _ _ ab
    unfold interiorSlot
    split_ifs <;> omega

/-- Two dormant slots are pinned between old images 9
and 11. A single interior root at 11, shifting the
second image to 12, repairs capacity and has its own
paid world. The original M never runs on that archive. -/
theorem active_interstitial_buffer_pays_real_call :
    History.needsTarget [9,8,7,6,5,4,3] interiorOld interiorTest ∧
    interiorSlot 6=10 ∧ interiorSlot 7=11 ∧ interiorSlot 8=12 ∧
    Ranked (interiorOld++[interiorTest]) ∧
    M (interiorOld++[interiorTest])=some (interiorOld++[nodeRow 9 12,nodeRow 11 13]) := by
  have t : Unbounded.Tape (interiorOld++[interiorTest]) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape interiorContext := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have a := Worlds.Real.clean_interior_buffered_rank
    (Γ:=[8,7,6,5,4,3]) (W:=interiorOld) (K:=interiorContext) (q:=interiorTest)
    (f:=interiorSlot) (g:=interiorOwner)
    interior_donor interior_receiving t w interior_shadow interior_padding
    (by decide) (fits_of_copy t.1 (by decide) (by decide)) interior_ren (by decide)
  exact ⟨⟨nodeRow 8 10,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide,a.1,a.2⟩

def pinchedVirtual := pinched₆++[nodeRow 0 7,nodeRow 0 8]

/-- Opening the missing geometric slot does not pay
the pinched donor: save 6 depends on old source 5.
Adding just 5 would also fence the passive older 3. -/
theorem pinched_interior_buffer_still_owes_old_support :
    ¬ Worlds.Real Unbounded.Tape [8,7,6] pinchedVirtual ∧
    ¬ Worlds.Real Unbounded.Tape [8,7,6,5] pinchedVirtual := by
  constructor
  · intro u
    have test := (Worlds.pushed.mp u.tail.tail).2.2.2.2
    exact (by unfold Clear;decide : ¬Clear [] 6 (pinchedVirtual.drop 5)) test.1
  intro u
  have test := (Worlds.pushed.mp u.tail.tail).2.2.2.2
  exact (by unfold Clear;decide : ¬Clear [5] 6 (pinchedVirtual.drop 5)) test.1

#print axioms active_interstitial_buffer_pays_real_call
#print axioms pinched_interior_buffer_still_owes_old_support
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

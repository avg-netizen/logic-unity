import LogicUnity.CrossRepo.DotRankTransientMoveJump

namespace LogicUnity.CrossRepo.DotRankTransientMoveSound

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.BOPath BOPath.Above PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.DotRankTransientMoveJump
open LogicUnity.CrossRepo.RoadRankA
open U3
private abbrev Rk := Ordinal.{0}

/-- The relocated N/C/T rows as a tail operation. Only the function
argument needs the later ordinal successor/limit identification. -/
noncomputable def nctOp (x : U3) (f : (Rk → Rk) → Rk → Rk) : TailOp :=
  ⟨fun j q => tail j q ++ enc3 x q 0 0 (q+6),6+size3 x,f⟩

theorem nct_op (x : U3) (f : (Rk → Rk) → Rk → Rk) : (nctOp x f).op = nctRows x := rfl

theorem lift_enc3_root (x : U3) {c q i d : ℕ} (C : 3 ≤ c) (Q : c ≤ q) (I : c ≤ i) :
    liftAt c d (enc3 x q 0 0 i) = enc3 x (q+d) 0 0 (i+d) := by
  unfold liftAt
  rw [enc3_map (shift_sh (d:=d) C) x q 0 0 i I]
  simp [sh,not_lt.mpr Q,show 0 < c from by omega]

theorem nct_rows_eq_large (x : U3) (T : ℕ → Pat) (j : ℕ) :
    nctRows x T j = large.op T j ++ enc3 x (j+(T j).length) 0 0 (j+(T j).length+6) := by
  rw [large_op,large_tail]
  simp [nctRows,List.append_assoc]

/-- This Segment law is independent of any properties of the ordinal
function. It uses the existing large segment and the literal shift of
the appended encoding. -/
theorem nct_segment {T : ℕ → Pat} {F : Rk → Rk} (J : Jumps T F) (x : U3) :
    Segment (nctRows x T) := by
  have L := large_sound.jumps J
  refine ⟨?_,?_⟩
  · intro j H
    obtain ⟨R,E⟩ := L.head j H
    refine ⟨R++enc3 x (j+(T j).length) 0 0 (j+(T j).length+6),?_⟩
    rw [nct_rows_eq_large,E]
    rfl
  · intro j Hj c Hc C d
    have Len : (T (j+d)).length = (T j).length := by
      rw [← J.shift j Hj c Hc C d]
      simp [liftAt]
    rw [nct_rows_eq_large,nct_rows_eq_large,lift_append,L.shift j Hj c Hc C d,
      lift_enc3_root x (by omega) (by omega) (by omega),Len]
    congr 2 <;> omega

/-- No assumptions on the ordinal function other than the child's
Sound proof: the genuine transient M step preserves the whole tail
interface, including the segment presentation and the fixed points. -/
theorem transient_sound_back {x : U3} (H : Top x) (S : steps3 x ≠ 0)
    {f : (Rk → Rk) → Rk → Rk} (Child : (nctOp (M3 x) f).Sound) :
    (nctOp x f).Sound := by
  refine ⟨by simp [nctOp],?_,?_,?_,?_⟩
  · intro j q
    have L : (tail j q).length = 6 := rfl
    simp [nctOp,L,length_enc3]
  · intro j q d J Q
    change liftAt q d (tail j q ++ enc3 x q 0 0 (q+6)) =
      tail j (q+d) ++ enc3 x (q+d) 0 0 (q+d+6)
    rw [lift_append,tail_lift J Q,lift_enc3_root x (by omega) le_rfl (by omega)]
    rw [show q+6+d = q+d+6 by omega]
  · intro T F J
    have R := Child.jumps J
    rw [nct_op] at R ⊢
    exact ⟨nct_segment J x,R.normal,R.eps,takes_transient_back H S J R.step⟩
  · exact Child.fixes

#print axioms nct_segment
#print axioms transient_sound_back
end LogicUnity.CrossRepo.DotRankTransientMoveSound

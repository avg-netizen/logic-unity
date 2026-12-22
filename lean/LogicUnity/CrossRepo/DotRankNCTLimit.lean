import LogicUnity.CrossRepo.DotRankNCTSuccessor

namespace LogicUnity.CrossRepo.DotRankNCTLimit

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawCallOrder
open LogicUnity.CrossRepo.BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadRankA LogicUnity.CrossRepo.RoadRankC
open LogicUnity.CrossRepo.DotRankNCTCofinal DotRankNCTSuccessor
open LogicUnity.CrossRepo.DotRankTransientMoveCopy DotRankTransientMoveRows
open LogicUnity.CrossRepo.DotRankTransientMoveBlock DotRankTransientMoveJump DotRankTransientMoveSound
open U3
open scoped Ordinal

private abbrev Rk := Ordinal.{0}

theorem case_moved_limit {x : U3} (H : Top x) (L : Lim3 x) (R : Pat) (q : ℕ) :
    Raw.case (moved (base++R) q x) = .limit := by
  obtain ⟨X,a,j,O,E⟩ := enc3_last_lim x (Or.inl H.ok) L q 0 0
    ((base++R).length+1) (by omega)
  have M : moved (base++R) q x = base++(R++X)++[nodeRow a j] := by
    unfold moved
    rw [E]
    simp [List.append_assoc]
  rw [M,case_node,if_neg O.ne']

theorem E_moved_limit {x : U3} (H : Top x) (L : Lim3 x)
    (P : Pat) (q m : ℕ) (B : 2 ≤ P.length) (Q : q < P.length+1) :
    E (moved P q x) m = some (moved P q (E3 m x)) := by
  exact E_enc3 m x (Or.inl H.ok) L q 0 0 (P.length+1) P rfl (by omega) Q (by omega) (by omega)

/-- The actual E children are enough. The general cofinal-next theorem
computes their supremum without constructing any extra undyadic copies
and without requiring monotonicity in the given enumeration. -/
theorem nct_limit_takes {x : U3} (H : Top x) (L : Lim3 x)
    (IH : ∀ m : ℕ, (nctOp (E3 (m+1) x) (iter (t3 (E3 (m+1) x)))).Sound)
    {T : ℕ → Pat} {F : Rk → Rk} (J : Jumps T F) :
    Takes (nctRows x T) (iter (t3 x) F) := by
  intro U z B E Len
  let j := slot U
  let q := j+(T j).length
  let V := U++large.op T j
  let P := stem++V
  have B' : Block V (nextOf (largeOn F) z) := (large_sound.jumps J).step B E Len
  have jEq : j = 4+U.length := slot_eq U
  have EqV : V = U++(T j++tail j q) := by
    dsimp [V,q]
    rw [large_op,large_tail]
  have Sz : P.length+1 = q+6 := by
    have Ss : stem.length = 3 := rfl
    dsimp [P]
    rw [EqV,List.length_append,List.length_append,List.length_append,Ss]
    have Tail : (tail j q).length = 6 := rfl
    rw [Tail]
    dsimp [q]
    omega
  have Eq (y : U3) : U++nctRows y T j = V++suffix V q y := by
    change U++(T j++(tail j q++enc3 y q 0 0 (q+6))) =
      V++enc3 y q 0 0 (P.length+1)
    rw [Sz,EqV]
    simp only [List.append_assoc]
  have EqP (y : U3) : stem++(V++suffix V q y) = moved P q y := by
    simp [P,moved,suffix,List.append_assoc]
  have Hq : 3 ≤ q := by dsimp [q]; omega
  have Iq : q < P.length+1 := by rw [Sz]; omega
  have PL : 2 ≤ P.length := by omega
  obtain ⟨R,Pr₀⟩ := B'.root.valid.starts
  have Pr : P = base++R := by first | exact Pr₀ | exact Pr₀.symm
  have Case : Raw.case (moved P q x) = .limit := by
    rw [Pr]
    exact case_moved_limit H L R q
  have Child (m : ℕ) :
      Block (V++suffix V q (E3 (m+1) x)) (nextOf (iter (t3 (E3 (m+1) x)) F) z) := by
    have JJ := (IH m).jumps J
    rw [nct_op] at JJ
    exact Eq (E3 (m+1) x) ▸ JJ.step B E Len
  have Step (m : ℕ) :
      Raw.E (moved P q x) (m+1) = some (moved P q (E3 (m+1) x)) :=
    E_moved_limit H L P q (m+1) PL Iq
  have Free : NoDel (moved P q x) := BOPath.start (by rw [Case]; decide) (by
    intro m Y W
    have Yeq : moved P q (E3 (m+1) x) = Y := by simpa [rawStep,Case,Step] using W
    exact Yeq ▸ (EqP (E3 (m+1) x) ▸ (Child m).root.free))
  let f (m : ℕ) : Rk := nextOf (iter (t3 (E3 (m+1) x)) F) z
  have RankSup : HasRankRaw (moved P q x) (⨆ m, f m) :=
    HasRankRaw.lim f (fun m => moved P q (E3 (m+1) x)) Case Step
      (fun m => EqP (E3 (m+1) x) ▸ (Child m).rank)
  obtain ⟨A,C⟩ := (E3_facts x).1 H.ok L
  have Cal : nextOf (iter (t3 x) F) z = ⨆ m, f m := by
    dsimp [f]
    apply next_iter_lim_general J.normal (b:=fun m => t3 (E3 (m+1) x))
    · exact fun m => A (m+1)
    · intro β K
      rw [←C] at K
      exact Ordinal.lt_iSup_iff.mp K
  have Rank : HasRankRaw (moved P q x) (nextOf (iter (t3 x) F) z) := Cal.symm ▸ RankSup
  have ValidP : Valid (moved P q x) := Laid.valid_append B'.root.valid (laid_top H Hq Iq)
  have StableP : Stable (moved P q x) := by
    have Pstable : Stable P := B'.root.stable
    rw [Pr] at Iq Pstable ⊢
    exact moved_stable H _ q Iq Pstable
  have RootP : Root (moved P q x) := ⟨ValidP,StableP,Free,_,Rank⟩
  have BlockP : Block (V++suffix V q x) (nextOf (iter (t3 x) F) z) :=
    ⟨Linked.cat.mpr ⟨B'.linked,moved_shape H Hq Iq⟩,(EqP x).symm ▸ RootP,(EqP x).symm ▸ Rank⟩
  exact (Eq x).symm ▸ BlockP

theorem nct_limit_sound {x : U3} (H : Top x) (L : Lim3 x)
    (IH : ∀ m : ℕ, (nctOp (E3 (m+1) x) (iter (t3 (E3 (m+1) x)))).Sound) :
    (nctOp x (iter (t3 x))).Sound :=
  sound_iter_of_takes x (t3 x) (nct_limit_takes H L IH)

#print axioms case_moved_limit
#print axioms E_moved_limit
#print axioms nct_limit_takes
#print axioms nct_limit_sound
end LogicUnity.CrossRepo.DotRankNCTLimit

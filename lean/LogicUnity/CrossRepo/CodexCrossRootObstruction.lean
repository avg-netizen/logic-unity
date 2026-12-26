import LogicUnity.CrossRepo.CodexCrossRootWordCrossing

/-!
# CROSS-ROOT. Necessary shape of an unsolved stable linked input

There is no restriction on the prefix preceding the final closure.
Crossings involve only high pointers and lie entirely in the last cut,
apart from their targets. The statement applies also in deletion cones.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

namespace Words
open RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Back (Pre)
open RoadCrossRoot.NOrdE (SC Tools SL OS OkL)
open OutsideFour (cat cap lap lim Lim sp)
variable {A B J X Y : Pat} {r s t : List (ℕ × Pat)} {g h : ℕ}

def OtherUpper (g : ℕ) (V : Pat) : Prop :=
  ∃ X Y a, V = X++[a]++Y ∧ Upper a ∧ a ≠ stub (g+X.length)

theorem cut_open (u : Pre (A++V)) (z : ¬ OtherUpper (slot A) V)
    (d : ¬ Crossing (capAt (slot A) V)) : OpenRows (slot A) V := by
  intro X Y a e
  obtain ⟨v,w⟩ : Pre ((A++X)++[a]) ∧ slot (A++X) = slot A+X.length := by
    rw [e,←List.append_assoc A,←List.append_assoc A] at u
    exact ⟨pre_left u,slot_add _ _⟩
  have t := v.valid
  rw [←List.append_assoc] at t
  have row : RowAt (slot (A++X)) a := rowAt_last t
  rw [w] at row
  rcases Form.view row (v.linked a (by simp)) with h|⟨q,l,b,rfl⟩
  · exact .inl (by by_contra ne; exact z ⟨X,Y,a,e,h,ne⟩)
  refine .inr ⟨q,l,b,?_,rfl⟩
  by_contra j
  refine d ⟨q,slot A,slot A+X.length,slot A+V.length,?_,?_,by omega,by omega,by omega,?_⟩
  · apply List.mem_append_left
    rw [e]; simp
  · simp [capAt]
  rw [e,List.length_append,List.length_append,List.length_singleton]
  omega

theorem prime_end (h : Prime (stem++W)) (u : Pre W) :
    ∃ U p, W = U++[nodeRow p (slot U)] ∧ 4 ≤ p ∧ p < slot U := by
  rcases List.eq_nil_or_concat W with rfl|⟨U,a,rfl⟩
  · exact (show Raw.case (stem++[]) ≠ .limit by decide) h.limit |>.elim
  rw [List.concat_eq_append] at h u ⊢
  obtain ⟨Y,p,e,l,b⟩ := limit_node h.valid h.limit
  rw [←List.append_assoc] at e
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
  refine ⟨U,p,rfl,?_,Nat.lt_succ_of_le b⟩
  by_contra m
  obtain rfl : p = 3 := by omega
  have v := pre_left u
  apply h.omega (Above.leaf++U)
  · rw [omegaPointer,←List.append_assoc base]; exact (List.append_assoc ..).symm
  · rw [←List.append_assoc]; exact v.stable
  exact isolated_append leaf_solid.iso (fun t ht => (v.linked _ ht).shell)

theorem bare_end (h : Bare (stem++W)) (u : Pre W) :
    ∃ A V, W = A++capAt (slot A) V ∧ A ≠ [] ∧ V ≠ [] := by
  obtain ⟨U,p,rfl,a,l⟩ := prime_end h.1.1.1 u
  have k : 4 < p := by
    by_contra d
    obtain rfl : p = 4 := by omega
    have n : U ≠ [] := by intro e; rw [e,slot_eq] at l; simp at l
    apply h.2
    exact ⟨_,_,_,rfl,u,n,low_node l (p:=1) le_rfl⟩
  let A := U.take (p-4)
  let V := U.drop (p-4)
  rw [slot_eq] at l
  have s : slot A = p := by rw [slot_eq]; simp only [A,List.length_take]; omega
  have f : A++V = U := List.take_append_drop _ _
  have t : slot U = slot A + V.length := by rw [←f,slot_add]
  exact ⟨A,V,by rw [capAt,←List.append_assoc,f,t,s],
    List.length_pos_iff.mp (by simp only [A,List.length_take]; omega),
    List.length_pos_iff.mp (by simp only [V,List.length_drop]; omega)⟩

theorem bare_cut (h : Bare (stem++W)) (u : Pre W) :
    ∃ A V, W = A++capAt (slot A) V ∧ A ≠ [] ∧ V ≠ [] ∧
      (∀ r, ¬ ReadsW (slot A) V r) ∧
      (OtherUpper (slot A) V ∨ Crossing (capAt (slot A) V)) := by
  obtain ⟨A,V,rfl,a,v⟩ := bare_end h u
  have j : ∀ r, ¬ ReadsW (slot A) V r := fun r d => h.2 ⟨_,_,_,rfl,u,a,d.cap⟩
  refine ⟨A,V,rfl,a,v,j,?_⟩
  by_contra! z
  have l := List.length_pos_iff.mpr a
  have o : 4 < slot A := by rw [slot_eq]; omega
  have p : Pre (A++V) := by
    rw [capAt,←List.append_assoc] at u
    exact pre_left u
  obtain ⟨r,d⟩ := open_read _ _ o (cut_open p z.1 z.2) (nocross_left z.2) v
  exact j r d

end Words
end LogicUnity.CrossRepo.CodexCrossRoot

import LogicUnity.CrossRepo.RoadCrossRootMixed

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U V W D B X : Pat} {a b z : O} {p i m pivot : ℕ}
variable {t : Row × ℕ}

/-- The children of a closing row are the doubled sequences. -/
theorem close_step (h : Block (U++V) a) (l : 0 < V.length) (m : ℕ) :
    E (stem ++ closeAt U V) m = some (stem ++ sequence U V (2^m)) := by
  have v : Solid (Above.leaf++U++V) a := by rw [List.append_assoc]; exact h.powered
  have s : 3 < point (Above.leaf++U) := point_gt (by simp [Above.leaf])
  have split : base++((Above.leaf++U)++V)=(base++(Above.leaf++U))++V := (List.append_assoc ..).symm
  have f : (base++(Above.leaf++U)).length+1=point (Above.leaf++U) := rfl
  have bd := valid_suffix_bounds v.ok split f
  have call : E (base++push ((Above.leaf++U)++V) (point (Above.leaf++U))) m =
      some (base++repeats (Above.leaf++U) V (2^m)) := by
    rw [Above.push,← List.append_assoc base,split]
    simpa only [repeats,layout_copies _ _ l bd,List.append_assoc] using
      (E_suffix f s.le l bd (point ((Above.leaf++U)++V)) m)
  rw [Above.push,List.append_assoc Above.leaf U V,as_point,as_point] at call
  simpa only [closeAt,Product.sequence,repeats,stem,as_point,List.append_assoc] using call

/-- A reading row is one transient call; its child is the base block copied at the pointer. -/
theorem read_step (v : Valid (stem++U)) (w : Valid (stem++(U++D))) (l : 0<U.length)
    (y : slot U < p) (e : p < slot (U++D)) (u : Root (lay (p-3) (U++D) U)) :
    rawStep (stem++(U++D)++[readAt (slot U) p (slot (U++D))]) 0 = some (lay (p-3) (U++D) U) := by
  have g4 := slot_gt l
  have cp := copy_readAt v w l y e
  have t := readAt_upper g4 y e
  have g : Raw.case (stem++(U++D)++[readAt (slot U) p (slot (U++D))])=.M := by
    have z : (stem++(U++D)++[readAt (slot U) p (slot (U++D))]).length≠2 := by simp
    rw [Raw.case,if_neg z,cp,if_neg (by simp)]
    rw [kind_concat (by simp)]
    simp [readAt]
  have mm := M_of_triv cp (fun r j z=>by simpa using u.stable [] r j z)
  simp [rawStep,g,mm]

/-- A transient call on a linked block is the same call under any layer. -/
theorem lay_m (h : Block B a) (k : Block (D++[t]) b) (hi : Upper t)
    (e : M (stem++(D++[t])) = some (stem++W)) :
    rawStep (lay pivot B (D++[t])) 0 = some (lay pivot B W) ∧ Linked W := by
  obtain ⟨_,g,r⟩ := upper_calls (pivot:=pivot) h k hi
  obtain ⟨W',eq,j,lk⟩ := r _ e
  obtain rfl := List.append_cancel_left eq
  exact ⟨by simp [rawStep,g,j],lk⟩

/-- A limit call at a pointer above the root of a linked block is the same call under any layer. -/
theorem lay_e (h : Block B a) (v : Valid (stem++D)) (s : Linked D) (lo : 4 ≤ p)
    (fit : p < slot D) (e : E (stem++(D++[nodeRow p (slot D)])) (m+1) = some (stem++W)) :
    rawStep (lay pivot B (D++[nodeRow p (slot D)])) m = some (lay pivot B W) ∧ Linked W := by
  have big : 4 ≤ slot D := by rw [slot_eq]; omega
  have r := later_calls (pivot:=pivot) h v s lo (by simpa [slot] using fit) big (m+1)
  obtain ⟨W',eq,j,lk⟩ := r _ e
  obtain rfl := List.append_cancel_left eq
  obtain ⟨_,g⟩ := node_tags (pivot:=pivot) (U:=B) (D:=D) (by omega : 3 ≤ p) big
  exact ⟨by simp [rawStep,g,j],lk⟩

theorem reach_pre (h : Root N) (pre : U <+: N) (two : 2 ≤ U.length) : Reaches N U := by
  have e := RawStablePrefixAccess.complete_prefix_reached h.valid h.stable h.ranked two
    pre.length_le
  rwa [← List.prefix_iff_eq_take.mp pre] at e

theorem reach_walk (w : Reaches P Q) : ∃ xs, walk rawStep P xs = some Q := by
  induction w with
  | refl => exact ⟨[],rfl⟩
  | tail _ step ih =>
    obtain ⟨xs,e⟩ := ih
    obtain ⟨i,f⟩ := step
    exact ⟨xs++[i],by rw [walk_append,e]; simp [walk,f]⟩

example : M (stem ++ (factorRows ++ [stub 9])) = some (stem ++ (factorRows ++
    [nodeRow 4 9,([4,9,10,11],1),([4,9,10,11,12],2),([10,11,12,13],1),nodeRow 11 13])) := by
  decide

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

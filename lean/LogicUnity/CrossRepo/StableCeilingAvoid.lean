import LogicUnity.CrossRepo.StableCeilingCritical

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

open RawCompletionPrefix RawCompletionNormal RawStableSweep RawStableCopy RawOrderedCopy
open RawAffineTransient RawCompletionLocality RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two (index_map)
variable {Z B X : Pat} {t s r : Row × ℕ} {p d h : ℕ}

/-!
# An omitted interval of names is still omitted after completion

Assume that every member of a suffix beginning at address a omits
all names in [h,a). Its internal predecessor chains stay in the
suffix until they jump below h. Consequently the inserted faces
never introduce a name from the omitted interval.
-/

def Omits (h a : ℕ) (B : Pat) : Prop := ∀ s ∈ B, ∀ x ∈ s.1, x < h ∨ a ≤ x

theorem Omits.chain (v : Valid (U++B)) (o : Omits h (U.length+1) B)
    (lo : ℕ) (fuel x : ℕ) (fit : x ≤ (U++B).length) (allowed : x < h ∨ U.length+1 ≤ x) :
    ∀ y ∈ chainXs (U++B) lo fuel x, y < h ∨ U.length+1 ≤ y := by
  induction fuel generalizing x with
  | zero => simpa [chainXs] using allowed
  | succ fuel ih =>
    rw [chainXs]
    split
    · rename_i live
      have pos : 0 < x := by omega
      have down := predecessor_lt v pos fit
      have next : predecessor (U++B) x < h ∨ U.length+1 ≤ predecessor (U++B) x := by
        rcases allowed with below|high
        · exact .inl (by omega)
        have bound : x-1 < (U++B).length := by omega
        have s := (v.rows _ bound).nontrivial
        have mem : (U++B)[x-1] ∈ B := by
          rw [List.getElem_append_right (by omega)]
          exact List.getElem_mem _
        apply o _ mem
        rw [predecessor,List.getD_eq_getElem _ _ bound,fromEnd,
          List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      intro y hy
      rcases List.mem_cons.mp hy with eq|tail
      · rwa [eq]
      exact ih _ (down.le.trans fit) next y tail
    · simpa using allowed

theorem block_omits {a : ℕ} (r : Row × ℕ) (i : ℕ) (T : Row)
    (above : a ≤ i) (o : ∀ x ∈ r.1, x < h ∨ a ≤ x) (t : ∀ x ∈ T,x < h ∨ a ≤ x) :
    Omits h a (compBlock r i T) := by
  have core {A : Row} (subset : A ⊆ T) (k : ℕ) :
      ∀ x ∈ completedCore r A ++ List.range' (i+1) k, x < h ∨ a ≤ x := by
    intro x hx
    simp only [completedCore,List.mem_append,List.mem_range'] at hx
    rcases hx with ((u|w)|b)|right
    · exact o _ (List.mem_of_mem_take u)
    · exact t _ (subset w)
    · exact o _ (List.mem_of_mem_drop (List.dropLast_subset _ b))
    · omega
  intro s hs
  rw [compBlock,List.mem_append,List.mem_singleton] at hs
  rcases hs with hs|rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    exact core (List.take_subset ..) _
  · exact core (by exact fun _ k => k) _

theorem Omits.complete (v : Valid (U++B)) (o : Omits h (U.length+1) B)
    (fit : j < B.length) (awake : suitable B[j].1 = true) :
    Omits h (U.length+1) ((fullcomp (U++B) (U.length+j+1)).drop U.length) := by
  let i := U.length+j
  have idx : i < (U++B).length := by simp [i,fit]
  have er : (U++B)[i] = B[j] := by
    rw [List.getElem_append_right (by unfold i;omega)]
    simp only [i,Nat.add_sub_cancel_left]
  have row : RowAt (i+1) B[j] := er ▸ v.rows _ idx
  have good := o _ (List.getElem_mem fit)
  let T := inserted (U++B) (gapLo B[j]) (gapHi B[j])
  have allowed : ∀ x ∈ T, x < h ∨ U.length+1 ≤ x := by
    have hi := (gap_bounds row awake).2.1
    have mem : gapHi B[j] ∈ B[j].1 := by
      have := row.step_fits
      rw [gapHi,List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    intro x hx
    exact o.chain v _ _ _ (by omega) (good _ mem) x
      (List.mem_of_mem_drop (List.dropLast_subset _ hx))
  have form : fullcomp (U++B) (i+1) = comp (U++B) (i+1) T := by
    rw [fullcomp,Nat.add_sub_cancel,List.getElem?_eq_getElem idx,er]
    rfl
  change Omits h _ ((fullcomp (U++B) (i+1)).drop _)
  rw [form]
  by_cases zero : T=[]
  · rw [zero];simpa [comp] using o
  let S := T.insertionSort (· ≤ ·)
  have mem : ∀ x ∈ S, x < h ∨ U.length+1 ≤ x :=
    fun x hx => allowed x ((List.perm_insertionSort ..).mem_iff.mp hx)
  have addr : (U++B)[i]? = some B[j] := by rw [List.getElem?_eq_getElem idx,er]
  rw [splice_relation i addr zero,splice]
  have eq₁ : (U++B).take i = U++B.take j := by
    rw [List.take_append,List.take_of_length_le (by unfold i;omega)]
    simp [i]
  have eq₂ : (U++B).drop (i+1) = B.drop (j+1) := by
    rw [List.drop_append,List.drop_eq_nil_of_le (by unfold i;omega),List.nil_append]
    congr;unfold i;omega
  rw [eq₁,eq₂,List.append_assoc,List.append_assoc,List.drop_left]
  intro s hs
  rw [List.mem_append,List.mem_append] at hs
  rcases hs with before|body|after
  · exact o _ (List.mem_of_mem_take before)
  · exact block_omits _ (i+1) S (by unfold i;omega) good mem _ body
  · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp after
    intro x hx
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp hx
    have := o _ (List.mem_of_mem_drop mem) _ my
    unfold bump
    dsimp [i]
    split <;> omega

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.Omits.chain
#print axioms LogicUnity.CrossRepo.StableCeiling.Omits.complete


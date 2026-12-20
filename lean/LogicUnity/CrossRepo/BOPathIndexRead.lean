import LogicUnity.CrossRepo.BOPathIndexReturn

/-!
# The return row is stable through all future extensions

Its completion gap has endpoints 4 and j. At j the first row of
the segment points directly back to 4.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

variable {T : ℕ → Pat} {F G : O → O}

open Order (IsNormal)


theorem back_stable (l : 0<U.length) (s : Stable (stem++(U++D)))
    (w : ∃ X, D=stub (slot U) :: X) (k : ℕ) :
    Stable (stem++(U++D)++[back (slot U) k]) := by
  intro P r m z
  rcases List.mem_append.mp m with old|last
  · rw [List.append_assoc]
    exact s _ r old z
  obtain rfl := List.mem_singleton.mp last
  have g := slot_gt l
  apply triv_of_predecessor (r:=back (slot U) k) (show 4 < slot U from g)
  change predecessor _ (slot U) ≤ 4
  obtain ⟨X,rfl⟩ := w
  unfold predecessor
  rw [←List.append_assoc stem U,List.append_assoc (stem++U) (_::_),
      List.append_assoc (stem++U) _ _,List.getD_append_right _ _ _ _
        (show (stem++U).length ≤ slot U-1 by simp [slot])]
  rw [show slot U-1-(stem++U).length=0 by simp [slot]]
  exact le_rfl

theorem transient_rank (h : Block U a) (t : Upper r) (v : RowAt (slot U) r)
    (s : Stable (stem++U++[r])) (cp : copied (stem++U++[r])=some P)
    (u : Root P) (q : HasRankRaw P b) : Block (U++[r]) b := by
  have g : Raw.case (stem++U++[r])=.M := by
    have z : (stem++U++[r]).length≠2 := by simp;omega
    rw [Raw.case,if_neg z,cp,if_neg (by simp)]
    obtain ⟨xs,m⟩ := r
    rw [kind_concat (by simp;omega)]
    have neg : xs.take 3 ≠ [0,1,2] := by
      intro e
      have a := t.1 0 (List.mem_of_mem_take (show 0∈xs.take 3 by simp [e]))
      omega
    simp [neg]
  have m := M_of_triv cp (fun r j z=>by simpa using u.stable [] r j z)
  have d := HasRankRaw.trans g m q
  have f : NoDel (stem++U++[r]) := by
    apply start (by rw [g];decide)
    intro i Q e
    by_cases y : i=0
    · have eq : P=Q := by simpa only [rawStep,g,y,if_true,m,Option.some.injEq] using e
      exact eq ▸ u.free
    simp only [rawStep,g,if_neg y,reduceCtorEq] at e
  refine ⟨Linked.cat.mpr ⟨h.linked,?_⟩,?_,?_⟩
  · intro i k;obtain rfl := List.mem_singleton.mp k; exact .upper t
  · rw [←List.append_assoc]
    exact ⟨valid_snoc h.root.valid v,s,f,_,d⟩
  · rwa [←List.append_assoc]


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.back_stable
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.transient_rank

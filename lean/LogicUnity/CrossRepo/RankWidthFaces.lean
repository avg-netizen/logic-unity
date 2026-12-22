import LogicUnity.CrossRepo.RankWidthShifted

/-!
# The two prefix extractions at a moving address

Only the third row is used in the first copy and the second and
third rows in the next. Completeness of each copy is checked for
every address in its entire interval.
-/

namespace LogicUnity.CrossRepo.RankWidth
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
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


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix
open RawNormalizationReduction RawCompletionConfluence RawStableSweep
variable {A B C : Pat}

theorem Marked.opening (h : Marked P p) (s : Stable P)
    (q : AtRank (P++[pin p (P.length+1)]) y) :
    ∃ x, AtRank (P++[nodeRow p (P.length+1),highFace p (P.length+1)]) x ∧ x≤y := by
  obtain ⟨g,z⟩ := h.bounds
  apply q.head (A:=[nodeRow 0 3]) (by omega) (show 0<3 by decide) _ _ _ _
    h.normalize (h.stable s)
  · intro i l u
    change 2 ≤ i at l
    change i<3 at u
    simp [pin,show i=2 by omega]
  · apply span_head
    · obtain ⟨D,rfl⟩ := h.begins
      exact ⟨D++[pin p ((stem++D).length+1)],rfl⟩
    change 1 ≤ p-3
    omega
  · simp (disch:=omega) [remap,pin,ap,fromEnd,optMap,apEntry,nodeRow,rawFace,
      List.getElem?_cons_zero,List.getElem?_cons_succ,show p≠0 by omega,
      show ¬p≤1 by omega,show ¬p<3 by omega,show ¬p<4 by omega]
  rw [kind_concat (by omega)]
  simp [pin]

theorem controls_stable (s : Stable P) (h : 4≤p) :
    Stable (P++[nodeRow p (P.length+1),tap p (P.length+1),stop p (P.length+1)]) := by
  let i := P.length+1
  have eq : P++[nodeRow p i,tap p i,stop p i]=P++[nodeRow p i,tap p i]++[stop p i] :=
    by simp
  have u : Stable (P++[nodeRow p i,tap p i]) := by
    rw [show ∀ a b : Row×ℕ, [a,b]=[a]++[b] from fun _ _=>rfl,←List.append_assoc]
    exact stable_append_unsuitable
      (stable_append_unsuitable s (by simp [suitable,nodeRow,show p≠0 by omega]))
      (by simp [tap,suitable])
  change Stable (P++[nodeRow p i,tap p i,stop p i])
  rw [eq]
  intro D r m a
  rcases List.mem_append.mp m with k|k
  · simpa only [List.append_assoc] using u ([stop p i]++D) r k a
  obtain rfl := List.mem_singleton.mp k
  apply triv_of_predecessor (r:=stop p i) (by simp [stop,gapLo,gapHi])
  change predecessor (P++[nodeRow p i,tap p i]++[stop p i]++D) (i+1) ≤ i
  rw [predecessor,Nat.add_sub_cancel,List.append_assoc,List.append_assoc,
    List.getD_append_right _ _ _ _ (show P.length ≤ i by omega),show i-P.length=1 by omega]
  exact le_rfl

theorem Marked.controls (h : Marked P p) (s : Stable P)
    (q : AtRank (P++[nodeRow p (P.length+1),highFace p (P.length+1)]) y) :
    ∃ x, AtRank (P++[nodeRow p (P.length+1),tap p (P.length+1),stop p (P.length+1)]) x ∧ x≤y := by
  obtain ⟨g,z⟩ := h.bounds
  let i := P.length+1
  let C := P++[nodeRow p i]
  have e : P++[nodeRow p i,highFace p i]=C++[highFace p i] := by simp [C]
  change AtRank (P++[nodeRow p i,highFace p i]) y at q
  rw [e] at q
  have l : 2≤C.length := by simp only [C,List.length_append,List.length_singleton];omega
  have t : Stable (C++[tap p i,stop p i]) := by
    simpa only [C,i,List.append_assoc,List.singleton_append] using controls_stable s g
  have b : ∃ x,AtRank (C++[tap p i,stop p i]) x ∧ x≤y := by
    apply q.head (A:=[([0,1,2,3],1),nodeRow 0 3]) l (show 0<2 by decide) _ _ _ _ .refl t
    · intro x _ d
      change x<2 at d
      obtain rfl|rfl : x=0 ∨ x=1 := by omega
      all_goals simp [highFace]
    · apply span_head
      · rw [←e]
        obtain ⟨D,rfl⟩ := h.begins
        exact ⟨D++[nodeRow p i,highFace p i],rfl⟩
      change 2 ≤ p-2
      omega
    · simp (disch:=omega) [remap,highFace,ap,fromEnd,optMap,apEntry,nodeRow,tap,stop,
        List.getElem?_cons_zero,List.getElem?_cons_succ,show p≠0 by omega,show ¬p≤1 by omega,
        show ¬p<3 by omega,show ¬p<4 by omega]
    rw [kind_concat (by omega)]
    simp [highFace]
  simpa only [C,i,List.append_assoc,List.singleton_append] using b

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Marked.opening
#print axioms LogicUnity.CrossRepo.RankWidth.controls_stable
#print axioms LogicUnity.CrossRepo.RankWidth.Marked.controls

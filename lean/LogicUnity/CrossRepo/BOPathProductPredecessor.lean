import LogicUnity.CrossRepo.BOPathProductPlace

/-!
# Only predecessors above the gap need to commute

The chain stops before it would read the protected address.
This restricts the transport of RawStableCopy and
RawCompletionTransport to the actual recursive calls.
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
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


variable {pivot : ℕ}

theorem pred_high (old : Valid (stem++V)) (hi : 4 ≤ k) (inP : k ≤ (stem++V).length) :
    let f := jump pivot U.length
    predecessor (lay pivot U V++D) (f k)=f (predecessor (stem++V) k) := by
  intro f
  have eq : f k=k+U.length := raised _ _ hi
  have z1 : stem.length=3 := rfl
  have z2 : (stem++U).length=stem.length+U.length := by simp
  have oldIdx : k-1<(stem++V).length := by omega
  have oldRow := old.rows (k-1) oldIdx
  change predecessor (((stem++U)++V.map (mapRow f))++D) (f k)=_
  have src : stem.length≤k-1 := by omega
  have dst : (stem++U).length≤f k-1 := by omega
  have z : f k-1-(stem++U).length=k-1-stem.length := by omega
  have idx : f k-1<((stem++U)++V.map (mapRow f)).length := by
    simp only [List.length_append,List.length_map] at inP ⊢
    omega
  have rlen := oldRow.nontrivial
  rw [List.getElem_append_right src] at rlen
  unfold predecessor
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_map] at idx ⊢; omega),
    List.getD_eq_getElem _ _ oldIdx,List.getElem_append_left idx,List.getElem_append_right dst,
    List.getElem_append_right src,List.getElem_map]
  have bs : k-1-stem.length<V.length := by simp only [List.length_append] at inP; omega
  have bd : f k-1-(stem++U).length<V.length := by omega
  have pick : V[f k-1-(stem++U).length]=V[k-1-stem.length] := by congr 1
  change fromEnd (V[f k-1-(stem++U).length].1.map f) 3=f (fromEnd V[k-1-stem.length].1 3)
  rw [pick,fromEnd_map f _ (by decide) rlen]

theorem chain_high {P Q : Pat} (v : Valid P) (f : ℕ→ℕ) (inc : StrictMono f)
    (l : ℕ) (commute : ∀ x,l<x→x≤P.length→predecessor Q (f x)=f (predecessor P x)) :
    ∀ x,x≤P.length→∀ n m,x≤n→f x≤m→
      (chainXs P l n x).map f=chainXs Q (f l) m (f x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x use =>
    intro fit n m a b
    by_cases active : l<x
    · have tActive : f l<f x := inc active
      have p := predecessor_lt v (by omega : 0<x) fit
      have e := commute x active fit
      have hN : n≠0 := by omega
      have hM : m≠0 := by omega
      obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
      obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
      simp only [chainXs,if_pos active,if_pos tActive,List.map_cons]
      change f x::(chainXs P l N (predecessor P x)).map f=
        f x::chainXs Q (f l) M (predecessor Q (f x))
      rw [e,use _ p (p.le.trans fit) N M (by omega) (by have z := inc p; omega)]
    · have tStop : ¬f l<f x := not_lt.mpr (inc.monotone (not_lt.mp active))
      cases n <;> cases m <;> simp [chainXs,active,tStop]

theorem inserted_high {P Q : Pat} (v : Valid P) (f : ℕ→ℕ) (inc : StrictMono f)
    {l h : ℕ} (commute : ∀ x,l<x→x≤P.length→predecessor Q (f x)=f (predecessor P x)) (fit : h≤P.length) :
    (inserted P l h).map f=inserted Q (f l) (f h) := by
  unfold inserted
  rw [List.map_dropLast,List.map_drop,chain_high v f inc l commute h fit h (f h) le_rfl le_rfl]

theorem lay_insertions (v : Valid (stem++V)) {l h : ℕ} (hi : 3 ≤ l) (b : h ≤ (stem++V).length) :
    let f := jump pivot U.length
    (inserted (stem++V) l h).map f=inserted (lay pivot U V) (f l) (f h) := by
  intro f
  exact inserted_high v _ (mono ..)
    (fun _ u k=>by simpa only [List.append_nil] using
      (pred_high (U:=U) (D:=[]) (pivot:=pivot) v (by omega) k)) b


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.pred_high
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.chain_high
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.inserted_high
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.lay_insertions

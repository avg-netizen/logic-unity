import LogicUnity.CrossRepo.BOPathProductExpand

/-!
# The only exceptional final link points back to address three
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
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


theorem Form.view (v : RowAt i t) (s : Form t) :
    Upper t ∨ ∃ p, 3 ≤ p ∧ p < i ∧ t=nodeRow p i := by
  cases s with
  | upper h => exact .inl h
  | @link z len hi =>
    obtain ⟨p,a,b,rfl⟩ := List.length_eq_three.mp len
    have ph : 3 ≤ p := hi _ (by simp)
    have x : a=i := v.own
    have y : b=i+1 := v.next
    have inc := v.increasing
    have lt : p < i := by simp [Increasing,List.pairwise_cons,x,y] at inc;omega
    exact .inr ⟨p,ph,lt,by simp [x,y,nodeRow,show p≠0 by omega]⟩

theorem lay_node (p i : ℕ) (lo : 3 ≤ p) (big : 4 ≤ i) :
    lay pivot U (D++[nodeRow p i])=lay pivot U D++[nodeRow (jump pivot U.length p) (i+U.length)] := by
  rw [lay_snoc]
  have h : 3 ≤ jump pivot U.length p := keeps _ _ lo
  simp only [nodeRow,if_neg (show p≠0 by omega),if_neg (show jump pivot U.length p≠0 by omega)]
  simp [mapRow,jump,sh,show i≠3 by omega,show i+1≠3 by omega,show ¬i<4 by omega,show ¬i+1<4 by omega,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem high_kind {P : Pat} {t : Row×ℕ} (len : 2 ≤ P.length) (ht : High t.1) :
    Raw.kind (P++[t])=.M := by
  obtain ⟨s,l⟩ := t
  rw [kind_concat (by omega)]
  have e : s.take 3 ≠ [0,1,2] := by
    intro eq
    have z : 0∈s.take 3 := by simp [eq]
    have := ht 0 (List.mem_of_mem_take z)
    omega
  simp [e]

theorem active_tags {U D : Pat} {t : Row×ℕ} (u : Valid (stem++U))
    (v : Valid (stem++D++[t])) (hi : Upper t) :
    Raw.case (stem++D++[t])=(if (body D t).isNone then .del else .M) ∧
      Raw.case (lay pivot U (D++[t]))=(if (body D t).isNone then .del else .M) := by
  have nd : 2 ≤ (stem++D).length := by simp;omega
  have nd' : 2 ≤ (lay pivot U D).length := by simp [lay];omega
  have lo := hi.cut (rowAt_last v)
  have c1 := copy_stem v lo
  have c2 := copy_lay (pivot:=pivot) u v lo
  have kd := high_kind nd hi.1
  have kv : Raw.kind (lay pivot U D++[mapRow (jump pivot (U.length)) t])=.M :=
    high_kind nd' (by
      intro x e
      obtain ⟨q,u,rfl⟩ := List.mem_map.mp e
      exact keeps _ _ (hi.1 _ u))
  have le1 : (stem++D++[t]).length≠2 := by
    rw [List.length_append,List.length_singleton]
    omega
  have le2 : (lay pivot U D++[mapRow (jump pivot (U.length)) t]).length≠2 := by
    rw [List.length_append,List.length_singleton]
    omega
  constructor
  · rw [Raw.case,if_neg le1,c1]
    cases body D t<;> simp only [Option.map_none,Option.map_some,Option.isNone,
      reduceCtorEq,if_true,if_false,kd]
  · rw [lay_snoc,Raw.case,if_neg le2,c2]
    cases body D t<;> simp only [Option.map_none,Option.map_some,Option.isNone,
      reduceCtorEq,if_true,if_false,kv]

theorem as_layer (pivot : ℕ) (U V : Pat) : stem++layer pivot U V=lay pivot U V :=
  (List.append_assoc ..).symm

theorem node_tags (lo : 3 ≤ p) (big : 4 ≤ i) :
    Raw.case (stem++(D++[nodeRow p i]))=.limit ∧
      Raw.case (lay pivot U (D++[nodeRow p i]))=.limit := by
  have h : 3 ≤ jump pivot U.length p := keeps _ _ lo
  rw [lay_node _ _ lo big,←as_layer,←List.append_assoc stem D]
  unfold stem
  rw [List.append_assoc base leaf D,List.append_assoc base leaf (layer pivot U D),
    case_node,case_node,if_neg (show p≠0 by omega),if_neg (show jump pivot U.length p≠0 by omega)]
  exact ⟨rfl,rfl⟩


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Form.view
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.lay_node
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.active_tags
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.as_layer
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.node_tags


import LogicUnity.CrossRepo.BOPathProductRows

/-!
# Relocating a single protected owner

Addresses 0, 1 and 2 are fixed. The old first owner may land on any
of the inserted rows, or stay at 3. The higher addresses all translate
by the length of the left factor.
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

def jump (pivot d x : ℕ) := if x=3 then 3 + min pivot d else sh 4 d x

def relabel (pivot d : ℕ) (V : Pat) := V.map (mapRow (jump pivot d))

def layer (pivot : ℕ) (U V : Pat) := U ++ relabel pivot U.length V
def lay (pivot : ℕ) (U V : Pat) := (stem++U) ++ relabel pivot U.length V

theorem raised (pivot d : ℕ) (e : 4 ≤ i) : jump pivot d i = i + d := by
  simp [jump,sh,show i≠3 by omega,show ¬i<4 by omega]

theorem mono (pivot d : ℕ) : StrictMono (jump pivot d) := by
  intro i j h
  unfold jump sh
  split_ifs <;> omega

theorem id_low (pivot d : ℕ) (e : i < 3) : jump pivot d i = i := by
  simp [jump,sh,show i≠3 by omega,show i<4 by omega]

theorem keeps (pivot d : ℕ) (e : 3 ≤ i) : 3 ≤ jump pivot d i := by
  unfold jump sh
  split_ifs <;>omega

theorem jump_mul (d : ℕ) : jump 0 d=sh 4 d := by
  funext i
  by_cases e : i=3
  · subst i; rfl
  · simp [jump,e]

theorem layer_mul : layer 0 U V=product U V := by
  simp [layer,product,relabel,liftAt,jump_mul]

theorem lay_mul : lay 0 U V=put U V := by
  simp [lay,put,relabel,liftAt,jump_mul]

theorem Linked.place (s : Linked V) (pivot d : ℕ) : Linked (relabel pivot d V) := by
  intro r m
  obtain ⟨t,j,rfl⟩ := List.mem_map.mp m
  exact (s t j).map (fun _=>keeps pivot d) rfl

theorem rowAt_place (h : RowAt i r) (big : 4 ≤ i) :
    RowAt (i+d) (mapRow (jump pivot d) r) := by
  have two : 2 ≤ r.1.length := by have := h.nontrivial;omega
  refine ⟨?_,by simpa only [mapRow,List.length_map] using h.nontrivial,?_,?_,
    by simpa only [mapRow,List.length_map] using h.step⟩
  · exact List.Pairwise.map _ (fun _ _ xy=>mono pivot d xy) h.increasing
  · change fromEnd (r.1.map (jump pivot d)) 2=i+d
    rw [fromEnd_map _ _ (by omega) two,h.own,raised _ _ big]
  · change fromEnd (r.1.map (jump pivot d)) 1=i+d+1
    rw [fromEnd_map _ _ (by omega) (by omega),h.next,raised _ _ (by omega)]
    omega

theorem lay_valid (u : Valid (stem++U)) (v : Valid (stem++V)) : Valid (lay pivot U V) := by
  refine ⟨u.starts.trans (List.prefix_append ..),?_⟩
  intro i fit
  unfold lay relabel at fit ⊢
  by_cases old : i<(stem++U).length
  · rw [List.getElem_append_left old]
    exact u.rows i old
  rw [List.getElem_append_right (by omega),List.getElem_map]
  simp only [List.length_append,List.length_map] at fit old ⊢
  have idx : stem.length+(i-(stem.length+U.length))<(stem++V).length := by
    simp only [List.length_append];omega
  have row := v.rows _ idx
  rw [List.getElem_append_right (by omega)] at row
  simp only [Nat.add_sub_cancel_left] at row
  have moved := rowAt_place (pivot:=pivot) (d:=U.length) row
    (by rw [show stem.length=3 from rfl];omega)
  rwa [show stem.length+(i-(stem.length+U.length))+1+U.length=i+1 by omega] at moved


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.raised
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.mono
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.keeps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.layer_mul
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.lay_mul
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Linked.place
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.rowAt_place
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.lay_valid

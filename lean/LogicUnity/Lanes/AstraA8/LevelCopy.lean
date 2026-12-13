import LogicUnity.Lanes.AstraA8.PairStages

/-! A cap on an entire translated body copies precisely that body to
the next level. This holds for arbitrary old U, including high rows. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA (Named.bo Named.pair)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare Stages.startTape)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame double)
open RawRelativeClosure RawUnderExact
variable {h b k m : ℕ} {D U : Pat}

theorem cap_entry (bc : h+1<c) (x : ℕ)
    (u : x=h ∨ x=h+1 ∨ c≤x) (l : x≤ i) :
    apEntry (w7 h (h+1) c i).1 3 x=some (double h (h+1) c i x) := by
  change (if i<x then none else if x<h then some x else if x<c then
    (if x∈[h,h+1,c,i,i+1,i+2,i+3] then
      some ([h,h+1,c,i,i+1,i+2,i+3].getD
        ([h,h+1,c,i,i+1,i+2,i+3].idxOf x + 3) 0) else none)
      else some (i+2+x-c)) = _
  rcases u with rfl|rfl|hi
  · simp [double,show ¬i<x by omega,show x<c by omega]
  · simp [double,show ¬i<h+1 by omega,bc,show ¬h+1<h by omega]
  · simp [double,show ¬i<x by omega,show ¬x<h by omega,
      show ¬x<c by omega,show x≠h+1 by omega]

theorem body_double (bc : h+1<c) (ci : c< i) (U : Pat) :
    tr (double h (h+1) c i) (body h (h+1) c U) = body i (i+1) (i+2) U := by
  rw [body,body,tr_comp]
  congr 1
  funext x
  simp only [Function.comp_apply]
  unfold double rename
  split_ifs <;> omega

theorem cap_copy (bc : h+1<c)
    (ad : W.length+1=c) (sz : c+B.length=i) (v : Valid (W++B))
    (sup : ∀ t∈B,∀ x∈t.1,x=h ∨ x=h+1 ∨ c≤x) :
    copied (frame (W++B) h (h+1) c i++[w7 h (h+1) c i])=
      some (frame (W++B) h (h+1) c i++tr (double h (h+1) c i) B) := by
  unfold frame
  rw [List.append_assoc (W++B) [w5 h (h+1) c i]]
  apply copied_block (pre:=W) (blk:=B) (t:=[h,h+1,c,i,i+1,i+2,i+3]) (l:=3)
    (by simp) ad
  · change B.length=i-c;omega
  · simp
  apply optMap_eq_map
  intro t m
  have a : ap t.1 (w7 h (h+1) c i).1 3 = some (t.1.map (double h (h+1) c i)) := by
    rw [ap,if_neg (by change ¬(7<5 ∨ c=0);omega)]
    apply optMap_eq_map
    intro x mx
    exact cap_entry bc _ (sup t m _ mx) (sz ▸ valid_suffix_bounds v rfl ad t m x mx)
  unfold w7 at a
  rw [a]
  rfl

theorem cap_body (hh : 3<h) (bc : h+1<c) (ci : c< i)
    (ad : W.length+1=c) (sz : c+(body h (h+1) c U).length=i)
    (p : AstraA9.Book (W++body h (h+1) c U))
    (l : AstraA9.Live (W++body h (h+1) c U) (.level h (h+1) c)) :
    let X := frame (W++body h (h+1) c U) h (h+1) c i
    Raw.case (X++[w7 h (h+1) c i])=.M ∧
      M (X++[w7 h (h+1) c i])=some (X++body i (i+1) (i+2) U) := by
  intro X
  have bound : ∀ t∈body h (h+1) c U,∀ x∈t.1,x=h ∨ x=h+1 ∨ c≤x := by
    intro t m x mx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mx
    unfold rename;split_ifs <;> omega
  have cp := cap_copy bc ad sz p.valid bound
  have address : (W++body h (h+1) c U).length+1=i := by simp;omega
  have len : X.length=i+1 := by simp [X,frame];omega
  have ca : Raw.case (X++[w7 h (h+1) c i])=.M := by
    rw [Raw.case,if_neg (by simp [len];omega),cp,if_neg (by simp),w7,kind_concat (by omega)]
    simp [show h≠0 by omega]
  have m := (AstraA9.M_w7 p l address ca).1
  have e : AstraA9.span X c i=body h (h+1) c U := by
    unfold X frame
    rw [List.append_assoc _ [w5 h (h+1) c i]]
    exact AstraA9.span_eq ad (by omega) _
  change M _=some (X++tr _ (AstraA9.span X c i)) at m
  rw [e,body_double bc ci] at m
  exact ⟨ca,m⟩

#print axioms cap_entry
#print axioms body_double
#print axioms cap_copy
#print axioms cap_body
end LogicUnity.Lanes.AstraA8.Transform


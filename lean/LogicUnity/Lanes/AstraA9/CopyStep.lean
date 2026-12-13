import LogicUnity.Lanes.AstraA9.Repeated
import LogicUnity.Lanes.AstraA7.RepeatImage

/-! The unaltered earlier copies are parameterized independently of the
evolving last one. Include failed copies (deletions) and completion. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open Uniform
variable {P Q H B U V D S T E : Pat} {r : R} {x y z i j k h n b c p : ℕ}

namespace CopyStep
open RawStableFrontier RawAffineTransient AstraA8
variable {X : Pat} {d : ℕ} {f : ℕ → ℕ}

def start (h : ℕ) (U : Pat) (k : ℕ) := h+2+(bodyAt h U).length*k

def last (P : Pat) (h : ℕ) (U : Pat) (k : ℕ) (X : Pat) :=
  Two.image (many P h U k) (rename h (h+1) (start h U k)) X

theorem address (ad : P.length+1=h) (U k) :
    (many P h U k).length+1=start h U k := by
  simp only [many,frame,start,List.length_append,List.length_singleton,copies_len];omega

theorem append_last (hh : 3<h) (P U k) :
    many P h U (k+1)=last P h U k U := by
  rw [many,RawTransientClosure.copies,←List.append_assoc]
  exact congrArg (many P h U k ++ ·)
    (Two.body_shift hh (by omega : h<h+1) (by omega : h+1<h+2) U ((bodyAt h U).length*k))

theorem internal (A : Two.Assignment d f) (ad : V.length=d+1) (pos : 0<f 0)
    (v : Valid X) (g : G (X++[r])) (lo : 2≤cutLo r)
    (w : G (Two.image V f (X++[r]))) (m : ℕ) :
    rawStep (Two.image V f (X++[r])) m =
      (rawStep (X++[r]) m).map (Two.image V f) := by
  have s := (g.strict (List.prefix_append ..) v.starts (by simp)).stable
  rw [Two.image_snoc v] at w ⊢
  have z : 2≤(Two.image V f X).length := by
    have := v.base_len
    simp only [Two.image,List.length_append,tr_len,List.length_drop];omega
  have pre := List.prefix_append (Two.image V f X) [mapRow f r]
  have t := w.strict pre (List.prefix_of_prefix_length_le w.valid.starts pre z) (by simp)
  by_cases ok : copied (Two.image V f X++[mapRow f r])=none
  · have old : copied (X++[r])=none := by
      by_contra ne
      have u := rowAt_last g.valid
      have fit := Five.fits_of_copy g.valid v (by omega) ne
      have lift : Fits (mapRow f r) (spanRows (Two.image V f X) (mapRow f r)) := by
        rw [Two.image,A.span v u lo ad]
        intro t ht x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        obtain ⟨k,e⟩ := fit _ hq _ hj
        exact ⟨f k,by rw [mapRow,A.entry u lo,e];rfl⟩
      have low : 1≤cutLo (mapRow f r) := by rw [Five.map_cut u,A.up _ lo];omega
      rw [Five.copied_of_fits w.valid t.valid low lift] at ok
      contradiction
    have := v.base_len
    simp only [rawStep,Raw.case,if_neg (show (X++[r]).length≠2 by simp;omega),
      if_neg (show (Two.image V f X++[mapRow f r]).length≠2 by simp;omega),ok,old,if_true]
    split <;> simp
  obtain ⟨Y,ca,ma,eq⟩ := A.call ad g.valid v s lo w.valid t.valid t.stable ok
  rw [rawStep,rawStep,ca,Two.high w.valid t.valid (rowAt_last g.valid) A pos ok]
  by_cases e : m=0 <;> simp [eq,ma,e]


theorem step_last (hh : 3<h) (ad : P.length+1=h)
    (v : Valid X) (g : G (X++[r])) (lo : 2≤cutLo r)
    (w : G (last P h U k (X++[r]))) (m : ℕ) :
    rawStep (last P h U k (X++[r])) m =
      (rawStep (X++[r]) m).map (last P h U k) := by
  have l : h+1<start h U k := by unfold start;omega
  exact internal (Two.assignment (by omega : h<h+1) l)
    (V:=many P h U k) (by have := address ad U k;omega) (show 0<h by omega) v g lo w m

theorem simulation (hh : 3<h) (ad : P.length+1=h)
    (v : Valid X) (g : G (X++[r])) (lo : 2≤cutLo r)
    (a : G (last P h U k (X++[r]))) (b : G (last P h U (k+1) (X++[r])))
    (s : rawStep (last P h U (k+1) (X++[r])) n=some Q) :
    ∃ Y, rawStep (X++[r]) n=some Y ∧ Q=last P h U (k+1) Y ∧
      rawStep (last P h U k (X++[r])) n=some (last P h U k Y) := by
  rw [step_last hh ad v g lo b] at s
  obtain ⟨Y,e,q⟩ := Option.map_eq_some_iff.mp s
  exact ⟨Y,e,q.symm,by rw [step_last hh ad v g lo a,e];rfl⟩

#print axioms address
#print axioms append_last
#print axioms internal
#print axioms step_last
#print axioms simulation
end CopyStep
end LogicUnity.Lanes.AstraA9

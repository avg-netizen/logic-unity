import LogicUnity.Lanes.AstraA6.FirstLimitShape
import Mathlib.Data.List.GetD

/-!
# Completion stability of every recursive first limit

The invariant records an actual earlier four-entry row for every suitable
five-entry row. Relative relocation transports both the row and its anchor.
This is a uniform certificate for `AstraA2.Stable`, rather than a finite test
or an assumption that the desired completion is trivial.
-/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

/-- Every suitable row has a local four-entry anchor strictly before the last row. -/
def Anchored (p : Pat) : Prop :=
  ∀ r ∈ p, suitable r.1 = true → ∃ u v w j : ℕ,
    r = ([u,v,w,j,j+1],2) ∧ v<w ∧ 2≤w ∧ w<p.length ∧
      p.getD (w-1) ([],0) = ([u,v,w,w+1],1)

theorem Anchored.stable {p : Pat} (hp : Anchored p) : Stable p := by
  intro tail r hr hs
  obtain ⟨u,v,w,j,rfl,hvw,hw,hlen,hget⟩ := hp r hr hs
  apply triv_T (p ++ tail) hvw
  rw [List.getD_append p tail ([],0) (w-1) (by omega),hget]

/-- Interior rows of the old pattern retain their uniformly translated addresses. -/
theorem getD_rel_interior (c : ℕ) (h p : Pat) (hh : h.length=c+1)
    {w : ℕ} (hw : 2≤w) (hwp : w<p.length) :
    (h ++ rel c p).getD (w+c-1) ([],0) =
      relRow c false (p.getD (w-1) ([],0)) := by
  rw [List.getD_append_right h (rel c p) ([],0) (w+c-1) (by omega)]
  have hi : w+c-1-h.length=w-2 := by omega
  rw [hi,rel]
  rw [List.getD_append _ _ ([],0) (w-2) (by
    simp only [List.length_map,List.length_dropLast,List.length_drop]
    omega)]
  change (((p.drop 1).dropLast).map (relRow c false)).getD (w-2)
      (relRow c false ([],0)) = _
  rw [List.getD_map]
  congr 1
  simp only [List.getD_eq_getElem?_getD,List.getElem?_dropLast,List.length_drop]
  rw [if_pos (by omega),List.getElem?_drop]
  congr 2
  omega

theorem head_getD_one (n : ℕ) : (head n).getD 1 ([],0)=([0,1,2,3],1) := by
  rw [head,paired_history]
  rfl

theorem head_anchored (n : ℕ) : Anchored (head n) := by
  intro r hr hs
  have roots : ∃ j, r=nodeRow 0 j := by
    rw [head,paired_history] at hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (hr | hr) | hr | hr
    · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> simp [suitable] at hs
    · obtain ⟨j,hj⟩ := (PairMoves.history_info n).2.1 r hr hs
      exact ⟨j,hj⟩
    · exact ⟨_,hr⟩
    · subst r
      simp [nodeRow,suitable] at hs
  obtain ⟨j,rfl⟩ := roots
  refine ⟨0,1,2,j,?_,by decide,by decide,?_,head_getD_one n⟩
  · rfl
  · rw [head_length]
    omega

theorem anchored_rel (c a : ℕ) (h xs : Pat)
    (hh : Anchored h) (hhlen : h.length=c+1)
    (hp : Anchored (base ++ xs ++ tailPair a)) :
    Anchored (h ++ rel c (base ++ xs ++ tailPair a)) := by
  let p := base ++ xs ++ tailPair a
  change Anchored (h ++ rel c p)
  intro r hr hs
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨u,v,w,j,rfl,hvw,hw,hwh,hget⟩ := hh r hr hs
    refine ⟨u,v,w,j,rfl,hvw,hw,?_,?_⟩
    · simp only [List.length_append]
      omega
    · rw [List.getD_append h (rel c p) ([],0) (w-1) (by omega),hget]
  · unfold rel at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨s,hmem,rfl⟩ := List.mem_map.mp hr
      have hsp : s∈p := List.mem_of_mem_drop (List.mem_of_mem_dropLast hmem)
      have hss : suitable s.1=true := by simpa [suitable,relRow] using hs
      obtain ⟨u,v,w,j,rfl,hvw,hw,hwp,hget⟩ := hp s hsp hss
      change w < p.length at hwp
      refine ⟨u+c,v+c,w+c,j+c,?_,by omega,by omega,?_,?_⟩
      · simp [relRow_false,Nat.add_right_comm]
      · rw [List.length_append,hhlen,rel_length]
        omega
      · rw [getD_rel_interior c h p hhlen hw hwp,hget]
        simp [relRow_false,Nat.add_right_comm]
    · have hl : (p.drop 1).getLast? = some ([0,1,2,a+4,a+5,a+6],3) := by
        simp [p,base,tailPair,List.getLast?_cons]
      rw [hl] at hr
      simp only [Option.map_some,Option.toList_some,List.mem_singleton] at hr
      subst r
      simp [relRow,suitable] at hs

theorem L1_anchored : Anchored (L 1) := by
  intro r hr hs
  simp only [L,L1,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp [suitable] at hs
  · exact ⟨0,1,2,3,rfl,by decide,by decide,by decide,by decide⟩
  · exact ⟨0,1,2,5,rfl,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,6,7,8,rfl,by decide,by decide,by decide,by decide⟩

/-- The completion certificate is preserved uniformly by the recursive relocation. -/
theorem L_anchored (n : ℕ) : Anchored (L (n+1)) := by
  induction n with
  | zero => exact L1_anchored
  | succ n ih =>
      obtain ⟨xs,hxs⟩ := L_base_tail n
      rw [show n+1+1=n+2 by omega,L_next]
      rw [hxs,lastTwo_eq_tailPair] at ih ⊢
      apply anchored_rel _ _ _ _ (head_anchored _)
      · simp [head_length,Nat.add_assoc]
      · exact ih

/-- All positive recursive first limits are stable under every later extension. -/
theorem L_stable (n : ℕ) : Stable (L (n+1)) := (L_anchored n).stable

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.L_anchored
#print axioms LogicUnity.Lanes.AstraA6.L_stable

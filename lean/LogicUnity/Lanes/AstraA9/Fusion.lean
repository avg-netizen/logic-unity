import LogicUnity.Lanes.AstraA9.Recursion

/-! A pair and the completed frame as a single operation, including
the deletion alternative. For the base frame see block_repeat. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}

def fused (P : Pat) (x y z i : ℕ) (B : Pat) :=
  let F := frame P x y z i
  if Raw.case (F++[w7 x y z i])=.M then
    F++[w4 i (i+1) (i+2)]++B.map (mapRow (double x y z i))
  else F

theorem fusion (p : Book (H++[w4 x y z]++B)) (d : H.length+1=z)
    (l : Live (H++[w4 x y z]++B) (.level x y z)) (e : (H++[w4 x y z]++B).length+1=i) :
    let P := H++[w4 x y z]++B
    let L := P++[w5 x y z i]++[w4 z i (i+1)]
    let C := frame P x y z i++[w7 x y z i]
    let Q := fused P x y z i B
    StepR rawStep C L ∧ StepR rawStep Q C ∧ Book Q ∧ (Ranked L ↔ Ranked Q) ∧
      (Raw.case C=.M → Supports (twoDom x y z) B ∧
        ∀ n, Sim (H++[w4 x y z]) (frame P x y z i++[w4 i (i+1) (i+2)])
          (twoDom x y z) (double x y z i) n) := by
  intro P L C Q
  have v := p.snoc (.root e l)
  have w : Book L := v.snoc (.pair (by simp at e ⊢;omega) ⟨_,_,_,rfl⟩)
  have cap : G C := .cap p e l
  have c : Raw.case L=.M := pair_case p l e
  have m : M L=some C := M_pair p l e
  have r := ranked_iff_child w.valid c m
  refine ⟨⟨0,by rw [rawStep,c];exact m⟩,?_⟩
  have f := frame_book p l e
  by_cases s : Raw.case C=.M
  · have eq : span (frame P x y z i) z i = [w4 x y z]++B := by
      unfold frame P
      rw [List.append_assoc _ [w5 x y z i],List.append_assoc H [w4 x y z]]
      apply span_eq d
      simp at e ⊢;omega
    obtain ⟨xy,yz⟩ := l.ord p
    have zi : z < i := by have : z≤P.length := l.le;unfold P at this;omega
    have a : mapRow (double x y z i) (w4 x y z)=w4 i (i+1) (i+2) := by
      simp [mapRow,w4,double,xy.ne,xy.trans yz,not_lt.mpr xy.le,not_lt.mpr (xy.trans yz).le,
        yz.ne',show ¬ z+1<x by omega,show z+1≠y by omega]
      omega
    have out : Q=frame P x y z i++(span (frame P x y z i) z i).map (mapRow (double x y z i)) := by
      rw [eq,List.map_append,List.map_singleton,a,←List.append_assoc]
      exact if_pos s
    rw [out]
    obtain ⟨mc,b⟩ := M_w7 p l e s
    refine ⟨⟨0,by rw [rawStep,s];exact mc⟩,b,r.trans (ranked_iff_child cap.valid s mc),fun _ => ?_⟩
    have sup := (copy_rule (P:=frame P x y z i) (act7 xy yz zi) (i:=z) (j:=i) rfl rfl
      (by omega) (by simp [frame,P] at e ⊢;omega) s).1
    rw [eq] at sup
    obtain ⟨u,g⟩ := l.split (by simp [Key.endAt,d])
    exact ⟨fun _ b => sup _ (List.mem_append_right _ b),
      cap_sim (p.pre (List.prefix_append _ B) (by simp;omega)) d u g e⟩
  have out : Q=frame P x y z i := if_neg s
  have del : Raw.case C=.del := by
    have len : (frame P x y z i).length≠1 := by have := f.size; change _≤(frame P x y z i).length at this;omega
    unfold C at s ⊢
    rw [Raw.case,if_neg (by simp;omega),w7,kind_concat len] at s ⊢
    simp at s ⊢
    exact s
  rw [out]
  have drop : C.dropLast=frame P x y z i := List.dropLast_concat
  refine ⟨⟨0,by rw [rawStep,del];exact congrArg some drop⟩,f,r.trans ⟨?_,?_⟩,fun h => (s h).elim⟩
  · exact ranked_pre (.plain f) (List.prefix_append ..)
  · rintro ⟨α,t⟩
    exact ⟨α,.del del (by rw [drop];exact t)⟩

/-- The deletion alternative already occurs in the grammar. -/
def extra := base++[w5 0 1 2 3,w6 0 1 2 3 4,w4 3 4 5,w4 3 4 6,w5 3 4 5 7]

theorem deletion_example :
    Book extra ∧ Live extra (.level 3 4 6) ∧
      Raw.case (frame extra 3 4 6 8++[w7 3 4 6 8])=.del := by
  let A := base++[w5 0 1 2 3]++[w6 0 1 2 3 4]
  have b : Book A := frame_book .base Live.seed rfl
  have u : Live A (.link 3 4) := .fresh rfl .edge
  have v := u.add (r:=w4 3 4 5) le_rfl
  have g : Live (A++[w4 3 4 5]) (.level 3 4 5) := .fresh rfl (.entry u.points)
  have q := (b.snoc (.entry rfl u)).snoc (.entry rfl v)
  have t : Live (A++[w4 3 4 5]++[w4 3 4 6]) (.level 3 4 6) := .fresh rfl (.entry v.points)
  exact ⟨q.snoc (.root rfl (g.add le_rfl)),t.add le_rfl,by decide +kernel⟩

#print axioms fusion
#print axioms deletion_example
end LogicUnity.Lanes.AstraA9

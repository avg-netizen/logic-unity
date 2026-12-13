import LogicUnity.Lanes.AstraA8.WideTransport
import LogicUnity.Lanes.AstraA8.Attach

/-! A family with unbounded literal insertion length in one M step. -/
namespace LogicUnity.Lanes.AstraA8.Wide
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open LogicUnity.Lanes.AstraA9
variable {D : Pat} {n : ℕ}

def stair : ℕ → Pat
  | 0 => base++[nodeRow 0 3]
  | n+1 => stair n++[nodeRow (n+3) (n+4)]

theorem stair_length (n) : (stair n).length=n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stair,ih]

theorem stair_prefix (n) : stair 0<+:stair n := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih => exact ih.trans (List.prefix_append ..)

theorem stair_ok (n) : Valid (stair n) ∧ Clean (stair n) := by
  induction n with
  | zero => exact ⟨valid_iff_syntax.mpr (by decide),by simp [Clean,stair,base,nodeRow,fromEnd,Nice]⟩
  | succ n ih =>
    rw [stair,nodeRow,if_neg (by omega)]
    constructor
    · apply valid_snoc ih.1
      rw [stair_length]
      exact ⟨by simp [Increasing,List.pairwise_cons],by simp,rfl,rfl,show StepAllowed 6 3 by unfold StepAllowed;decide⟩
    apply clean_app ih.2
    intro t m
    rw [List.mem_singleton] at m
    subst t
    exact .inr (.inl ⟨_,_,_,by omega,rfl⟩)

theorem stair_path (n) (D : Pat) :
    Path (stair n++D) 1 (n+3) (List.range' 2 (n+1)).reverse := by
  induction n generalizing D with
  | zero => simp [Path,predecessor,stair,base,nodeRow,fromEnd,List.range'_succ]
  | succ n ih =>
    rw [List.range'_concat,List.reverse_append,List.reverse_singleton,List.singleton_append,Path]
    rw [one_mul,show 2+(n+1)=n+3 by omega,stair,List.append_assoc]
    refine ⟨?_,by omega,ih _⟩
    unfold predecessor
    rw [show n+1+3-1=(stair n).length by rw [stair_length];omega]
    simp [List.getD_eq_getElem?_getD,nodeRow,fromEnd]

def trigger (n : ℕ) := w6 2 3 4 (n+5) (n+6)
def fresh (n : ℕ) := w5 0 1 (n+5) (n+6)
def burst (n : ℕ) := stair (n+2)++[trigger n]

theorem burst_valid (n) : Valid (burst n) := by
  apply valid_snoc (stair_ok (n+2)).1
  rw [stair_length]
  exact ⟨by simp [trigger,w6,Increasing,List.pairwise_cons],by simp [trigger,w6],
    rfl,rfl,show StepAllowed 6 3 by unfold StepAllowed;decide⟩

theorem burst_copy (n) : copied (burst n)=some (stair (n+2)++[fresh n]) := by
  have row := rowAt_last (burst_valid n)
  have span : spanRows (stair (n+2)) (trigger n)=[nodeRow 0 3] := by
    obtain ⟨D,e⟩ := stair_prefix (n+2)
    rw [←e];rfl
  apply (copy_iff (burst_valid n) (by rw [stair_length];omega)).mpr
  refine ⟨show 0<3 by decide,?_,?_⟩
  · rw [span]
    intro t m
    rw [List.mem_singleton] at m
    subst t
    change ∀ x∈[0,1,2,3,4], x≤4 ∧ (x<2 ∨ x∈[2] ∨ 3≤x)
    decide
  rw [image,span,List.map_singleton]
  have a : send (trigger n) 3=n+6 := by rw [stair_length] at row;exact send_start row 0
  have b : send (trigger n) 4=n+7 := by rw [stair_length] at row;exact send_start row 1
  change stair (n+2)++[fresh n]=stair (n+2)++[([0,1,n+5,send (trigger n) 3,send (trigger n) 4],2)]
  rw [a,b];rfl

def output (n : ℕ) := stair (n+2)++compBlock (fresh n) (n+6) (List.range' 2 (n+3))

theorem unbounded (n) :
    Valid (burst n) ∧ Raw.case (burst n)=.M ∧ M (burst n)=some (output n) ∧
      (output n).length=(burst n).length+(n+3) := by
  have v := burst_valid n
  have cp := burst_copy n
  have good := copied_valid v cp
  have a := stair_ok (n+2)
  have names_eq : names (stair (n+2)++[fresh n]) (fresh n)=List.range' 2 (n+3) :=
    (names_iff (r:=fresh n) good (show 1<n+5 by omega)
      (show n+5≤_ by simp [stair_length])).mpr (stair_path (n+2) _)
  refine ⟨v,?_,?_,?_⟩
  · have sz : (burst n).length≠2 := by simp [burst,stair_length]
    rw [Raw.case,if_neg sz,cp,if_neg (by simp)]
    simp [kind,stair_length,burst,trigger,w6]
  · have e := (finish_copy v cp).1
    rw [finish_snoc good (clean_stable a.1 a.2) (by simp [suitable,fresh,w5]),names_eq,stair_length] at e
    exact e
  simp [output,burst,comp_block_length,Nat.add_assoc];omega

theorem last_width (n) :
    ∃ P r, output n=P++[r] ∧ r.1.length=2*n+11 ∧ r.2=n+5 := by
  rw [output,faces,←List.append_assoc]
  refine ⟨_,_,rfl,?_,?_⟩ <;> simp [fresh,w5] <;> omega

#print axioms stair_length
#print axioms stair_prefix
#print axioms stair_ok
#print axioms stair_path
#print axioms burst_valid
#print axioms burst_copy
#print axioms unbounded
#print axioms last_width
end LogicUnity.Lanes.AstraA8.Wide

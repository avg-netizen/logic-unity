import LogicUnity.Lanes.AstraA8.Joint
import LogicUnity.Lanes.AstraA7.SavedEscape

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved
open RawPairWords (Word L)
variable {x y z : Config} {U : Pat} {h b i : ℕ} {w : Word}

/-- Four relative addresses precede the argument, with a root at 6. -/
def control (w : Word) :=
  RawPairEncoding.encode ([L.root,.root,.root,.root]++w)

def translate (h b : ℕ) (n : ℕ) :=
  if n=0 then h else if n=1 then b else if n=2 then b+1 else b+(n-4)

theorem translated_root (h b : ℕ) :
    mapRow (translate h b) (rt 6)=row h b (b+1) (b+2) .root := by
  simp [translate,rt,mapRow,row]

theorem render (h b : ℕ) (U : Pat) (w : Word) :
    showAt U h b w=U++[pt h b,face h b (b+1),mapRow (translate h b) (rt 6)]++
      arg h b (b+3) w := by
  simp [translated_root,showAt,chunk,body]

theorem argument_entry (h b i : ℕ) (w : Word) {j : ℕ} (l : j<w.length) :
    (arg h b i w)[j]'(by simpa using l)=letter h b (i+j) w[j] := by
  induction w generalizing i j with
  | nil => simp at l
  | cons a w ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [arg,List.getElem_cons_succ]
      rw [ih _ (by simpa using l),show i+1+j=i+(j+1) by omega]

theorem control_rank (f : OK x) : Ranked (control x.w) := by
  obtain ⟨U,h,b,w⟩ := x
  change Fit U h b w at f
  change Ranked (control w)
  apply RawPairEncoding.pair_patterns_ranked
  intro j lj
  by_cases low : j<4
  · interval_cases j <;> trivial
  have lw : j-4<w.length := by simp at lj;omega
  rw [List.getElem_append_right (by simp;omega)]
  change RawPairEncoding.AllowedL (j+3) w[j-4]
  have m : letter h b (b+3+(j-4)) w[j-4] ∈ showAt U h b w := by
    apply List.mem_append_right
    apply List.mem_append_right
    rw [←argument_entry h b (b+3) w lw]
    exact List.getElem_mem _
  obtain ⟨_,u⟩ := row_mem f.v m
  have ok := f.letters.good _ (List.getElem_mem lw)
  have inc := u.increasing
  generalize w[j-4]=a at ok inc ⊢
  cases a with
  | root => trivial
  | ptr p =>
    refine ⟨ok,?_⟩
    simp [letter,pt,Increasing,List.pairwise_cons,addr] at inc
    split_ifs at inc <;> omega
  | pair q p =>
    refine ⟨ok.1,ok.2,?_⟩
    simp [letter,face,Increasing,List.pairwise_cons,addr] at inc
    split_ifs at inc <;> omega

def frames (D : Config → Prop) : Program :=
  ⟨Config,⟨fun x=>D x ∧ OK x,fun x=>control x.w⟩,code,fun _ t _=>t.2.v⟩

theorem frame_pass {D : Config→Prop} :
    Pass (frames D) ↔ ∀ x, D x → OK x → Ranked (code x) :=
  ⟨fun r x d f=>r x ⟨d,f⟩ (control_rank f),fun r x t _=>r x t.1 t.2⟩

theorem prepend {R : Pat} (step : TransGen (StepR rawStep) Q P)
    (path : ReflTransGen (StepR rawStep) P R) : TransGen (StepR rawStep) Q R := by
  rcases reflTransGen_iff_eq_or_transGen.mp path with e|t
  · rwa [e]
  exact step.trans t

def releaseAt (x : Config) (k : ℕ) := run x.U x.h x.b [] (count k)

theorem releases (f : OK x) (e : x.w=[]) : Branch (code x) (releaseAt x) := by
  obtain ⟨U,h,b,w⟩ := x
  change w=[] at e;subst w
  exact open_root f

/-- The saved-frame analogue of test_exit. No assumption on x.U. -/
theorem saved_exit (f : OK x) (bad : ¬Ranked (code x)) :
    ∃ y, Route y x ∧ OK y ∧ y.w=[] ∧ (∃ k, ¬Ranked (releaseAt y k)) ∧
      ∀ k, TransGen (StepR rawStep) (releaseAt y k) (code x) := by
  suffices ∃ y, Route y x ∧ y.w=[] ∧ ¬Ranked (code y) by
    obtain ⟨y,r,e,no⟩ := this
    have g := (along f r).1
    have u := releases g e
    have fail := mt u.iff_rank.mpr no
    push Not at fail
    exact ⟨y,r,g,e,fail,fun k=>prepend (u.call k) (calls f r)⟩
  induction next_accessible f with
  | intro x _ ih =>
    by_cases e : x.w=[]
    · exact ⟨x,.refl,e,bad⟩
    have a := mt (backward f (fun h=>(e h).elim)) bad
    push Not at a
    obtain ⟨y,d,n⟩ := a
    obtain ⟨z,r,b⟩ := ih y d (f.step d) n
    exact ⟨z,.tail r d,b⟩

def openedRoot (x : Config) (f : OK x) (e : x.w=[]) : Program :=
  ⟨ℕ,⟨fun _=>True,fun _=>control x.w⟩,releaseAt x,
    fun k _ _=>((releases f e).post f.v f.s k).1⟩

def interpret (D : Config→Prop) : Job where
  run := frames D
  ask := fun b=>∃ x y, D x ∧ OK x ∧ Route y x ∧ ∃ (f : OK y) (e : y.w=[]), b=openedRoot y f e
  cover := by
    intro ih
    apply frame_pass.mpr
    intro x d f
    by_contra n
    obtain ⟨y,r,g,e,⟨k,u⟩,_⟩ := saved_exit f n
    exact u (ih _ ⟨x,y,d,f,r,g,e,rfl⟩ k trivial (control_rank g))
  bound := by
    rintro _ _ ⟨x,y,d,f,r,g,e,rfl⟩
    refine ⟨_,⟨x,⟨d,f⟩,control_rank f,rfl⟩,?_⟩
    rintro _ ⟨k,_,_,rfl⟩
    exact prepend ((releases g e).call k) (calls f r)

theorem four_interpret : Acc Request (interpret Entry) ↔ FourTest := by
  rw [acc_iff]
  change Pass (frames Entry) ↔ _
  rw [frame_pass]
  constructor
  · intro a V d b e
    obtain ⟨x,f,w,c,h⟩ := four_state e
    rw [←h];exact a _ ⟨V,d,b,e,f,w,c,h⟩ f
  rintro a x ⟨V,d,b,e,_,_,_,h⟩ _
  rw [h];exact a _ _ _ e

#print axioms translated_root
#print axioms control_rank
#print axioms saved_exit
#print axioms four_interpret
end LogicUnity.Lanes.AstraA8.Joint

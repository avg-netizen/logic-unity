import LogicUnity.Lanes.AstraA9.Depth

/-! Actual transients of all four kinds at arbitrary live depth.
This is a statement of occurrence, without a rank hypothesis. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawOrderedCopy RawTransientClosure RawAffineTransient RawReplicaSweep RawStableFrontier
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two (Assignment image placed)
open LogicUnity.Lanes.AstraA8 (node_run)
open AstraA8 (Fits)
open AstraA8.Five (fits_of_copy copied_of_fits)

structure Hit (n : ℕ) (U : Pat) (r : R) : Prop where
  book : Book U
  path : Under (Floor.bare (n+1)) (U++[r])
  high : 2≤cutLo r
  call : Raw.case (U++[r])=.M

theorem Hit.lift (t : Hit n U r) :
    Hit (n+1) (install (Floor.bare (n+1)) (5+2*n) U) (mapRow (raiseBy (5+2*n)) r) := by
  let h := 5+2*n
  let P := Floor.bare (n+1)
  have path := lift_bare t.path
  rw [install_snoc t.book] at path
  have w := (under_floor _ (under_trans (Two.bare_under _).1 path)).valid
  have z := (install_sim (bare_under_block n) t.book).1
  have v := (under_floor _ (under_trans (Two.bare_under _).1 t.path)).valid
  have row := rowAt_last v
  have a : Assignment (h+2-2) (raiseBy h) := Two.assignment (by omega) (by omega)
  have lo : 2≤cutLo (mapRow (raiseBy h) r) := by
    rw [AstraA8.Five.map_cut row,raise_eq];unfold h;omega
  refine ⟨z,path,lo,?_⟩
  have old := fits_of_copy v t.book.valid (le_trans (by decide) t.high) (Two.possible t.call)
  have ad : (Two.seat P h).length=h+2-2+1 := by
    have d : P.length+1=h := (block_info (bare_under_block n)).2.1
    simp [Two.seat];omega
  have fit : Fits (mapRow (raiseBy h) r)
      (spanRows (install P h U) (mapRow (raiseBy h) r)) := by
    change Fits _ (spanRows (image (Two.seat P h) (raiseBy h) U) _)
    rw [image,a.span t.book.valid row t.high ad]
    intro s m x g
    obtain ⟨q,b,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp g
    obtain ⟨k,e⟩ := old q b y l
    exact ⟨_,by rw [mapRow,a.entry row t.high,e];rfl⟩
  exact Two.high w z.valid row a (by rw [raise_eq];omega)
    (by rw [copied_of_fits w z.valid (le_trans (by decide) lo) fit];simp)

def FourHits (n : ℕ) (U : Pat) (x i : ℕ) : Prop :=
  let W := U++[w5 x (x+1) (x+2) i]
  Hit n U (w5 x (x+1) (x+2) i) ∧
  Hit n W (w4 (x+2) i (i+1)) ∧
  Hit n W (w6 x (x+1) (x+2) i (i+1)) ∧
  Hit n (W++[w6 x (x+1) (x+2) i (i+1)]) (w4 i (i+1) (i+2))

theorem FourHits.lift (t : FourHits n U x i) :
    let h := 5+2*n
    FourHits (n+1) (install (Floor.bare (n+1)) h U) (h+x) (h+i) := by
  obtain ⟨r,p,s,e⟩ := t
  have a := r.lift
  have b := p.lift
  have c := s.lift
  have d := e.lift
  rw [install_snoc s.book] at d
  rw [install_snoc r.book] at b c d
  simp only [FourHits,w4,w5,w6,mapRow,List.map_cons,List.map_nil,raise_eq,←Nat.add_assoc]
    at a b c d ⊢
  exact ⟨a,b,c,d⟩

set_option maxRecDepth 4096 in
theorem seed_hits : FourHits 1 (install (Floor.bare 1) 5 base) 5 8 := by
  let U := install (Floor.bare 1) 5 base
  let W := U++[w5 5 6 7 8]
  let F := W++[w6 5 6 7 8 9]
  have p : Under (Floor.bare 2) (W++[w4 7 8 9]) :=
    lift_bare (n:=0) (U:=Floor.bare 1) .self
  have t : Under (Floor.bare 2) (F++[w7 5 6 7 8]) :=
    .step p ⟨0,by decide +kernel⟩
  have q : Under (Floor.bare 2) (F++[w4 8 9 10]) :=
    .step t ⟨0,by decide +kernel⟩
  have b : Book U := (install_sim (bare_under_block 0) .base).1
  have live : Live U (.level 5 6 7) := by
    have l := (install_sim (bare_under_block 0) .base).2
    exact l _ Live.seed ⟨trivial,trivial,trivial⟩ (by decide)
  have w : Book W := b.snoc (.root rfl live)
  have f : Book F := frame_book b live rfl
  exact ⟨⟨b,.pre p (List.prefix_append ..) w.starts,by decide,by decide +kernel⟩,
    ⟨w,p,by decide,by decide +kernel⟩,⟨w,.pre q (List.prefix_append ..) f.starts,
      by decide,by decide +kernel⟩,⟨f,q,by decide,by decide +kernel⟩⟩

theorem arbitrary_depth (n : ℕ) :
    ∃ U x i, Stack U (n+1) x ∧ FourHits (n+1) U x i := by
  induction n with
  | zero => exact ⟨_,_,_,Stack.lift (bare_under_block 0) .base (.base Live.seed),seed_hits⟩
  | succ n ih =>
    obtain ⟨U,x,i,s,t⟩ := ih
    exact ⟨_,_,_,s.lift (bare_under_block (n+1)) t.1.book,t.lift⟩

#print axioms Hit.lift
#print axioms FourHits.lift
#print axioms seed_hits
#print axioms arbitrary_depth
end LogicUnity.Lanes.AstraA9

import LogicUnity.Lanes.AstraA8.Recurring
import LogicUnity.Lanes.AstraA7.FaceCut

/-! The first-return parameter drop does not re-establish its own premise.
The two selected restoration witnesses below are deliberately separate. -/
namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption Frames Frames.Saved
open RawPairWords (Word L)

namespace Reentry
open Tower.Stack
variable {x y : Point} {z i : Config}

/-- A first singleton has exactly the four-row parent interval. -/
theorem first_gap (g : First i) : i.b = i.h + 4 := by
  obtain ⟨a,_,_,e⟩ := g.parent
  have len := congrArg List.length e
  simp only [List.length_drop,clen,List.length_singleton] at len
  have := g.ok.atU
  have := g.ok.lt
  have := g.ok.pos
  omega

theorem restored_outside_first (g : First i) (lo : y.g < i.h) (hi : i.b < y.b) :
    ¬First (restored y) := by
  intro f
  have a := first_gap g
  have b := first_gap f
  change y.b = y.g + 4 at b
  omega

/-- Retain the actual four requests, preserved history, and strict literal paths. -/
theorem cycle_outside_first (g : First i) {n : ℕ}
    (r : Route z (resumed i n)) (e : z.w = [.ptr 4]) (m k : ℕ) :
    let t : Second z := ⟨i,n,g,r,e⟩
    ∃ b y, Request (interpret (ResumeAt i)) boundaryJob ∧
      Request b (interpret (ResumeAt i)) ∧ Request (lower t m k) b ∧
      Request (interpret (ResumeAt (restored y))) (lower t m k) ∧
      Tower.End y ∧ y.g < i.h ∧ Tower.baseOf z m <+: y.U ∧
      i.b + 3 * count m ≤ y.b ∧ i.b < y.b ∧ ¬First (restored y) ∧
      ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j))
          (code (resumed i n)) ∧
        (resumed (restored y) j).w = (resumed i j).w ∧
        control (resumed (restored y) j).w = control (resumed i j).w := by
  intro t
  obtain ⟨b,y,a,c,d,f,ey,lo,pre,size,hi,path⟩ := cycle g r e m k
  exact ⟨b,y,a,c,d,f,ey,lo,pre,size,hi,restored_outside_first g lo hi,path⟩

/-- Entry histories are reached from the literal two-pair starting pattern. -/
theorem entry_path {a : Config} (e : Entry a) :
    Calls (code a) (Stages.startTape 2) := by
  obtain ⟨U,d,b,s,_,_,_,eq⟩ := e
  let j : Seen ⟨past U d b 1,b,endAt b 1,[],0⟩ :=
    Relation.ReflTransGen.head (.close (k:=0)) s
  have p : Calls (run (past U d b 1) b (endAt b 1) [] 0) (Stages.startTape 2) :=
    (Tower.Nest.from_start j).resolve_left (by simp [start])
  have q : Calls (endFour U d b) (run (past U d b 1) b (endAt b 1) [] 0) := by
    simpa [endFour,triple,past,endAt,Frames.run,batch,rows,cell,List.append_assoc]
      using Tower.Nest.moves_path (close j.ready).1
  rw [eq]
  exact q.trans p

theorem first_path (g : First i) : Calls (code i) (Stages.startTape 2) := by
  obtain ⟨a,e,r,_⟩ := g
  obtain ⟨_,_,_,_,f,_⟩ := id e
  exact (calls f r).trans (entry_path e)

/-- An actual restoration leaves First, with every resumed output strictly
reachable from the literal starting pattern. No rank premise is used. -/
theorem literal_restoration_outside_first :
    ∃ i : Config, First i ∧ ∃ y : Point, Tower.End y ∧
      y.g < i.h ∧ i.b < y.b ∧ ¬First (restored y) ∧
      ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j))
        (Stages.startTape 2) := by
  obtain ⟨U,h,b,s⟩ := inhabited_boundary
  obtain ⟨a,f,⟨w,head⟩,closed,eq⟩ := four_state s
  obtain ⟨i,r,ei⟩ := (singleton f head).1
  have g : First i := ⟨a,⟨U,h,b,s,f,⟨w,head⟩,closed,eq⟩,r,ei⟩
  obtain ⟨u,v⟩ := resume g.ok ei
  obtain ⟨z,path,ez⟩ := (singleton (v 0) (l:=.ptr 4) rfl).1
  obtain ⟨_,y,_,_,_,_,endY,lo,_,_,hi,notFirst,paths⟩ :=
    cycle_outside_first g path ez 0 0
  refine ⟨i,g,y,endY,lo,hi,notFirst,fun j=>?_⟩
  exact prepend (paths j).1 ((u.call 0).to_reflTransGen.trans (first_path g))

/-- This is the separate High witness from next_parent, not the cycle witness. -/
theorem end_without_stock (t : Second z) :
    ∃ y : Point, Tower.End y ∧ y.g < z.h ∧
      Tower.High y.g (y.U.drop (y.g - 1)) ∧ ¬Tower.Stock (restored y) := by
  obtain ⟨y,e,lt,high⟩ := Tower.next_parent t
  refine ⟨y,e,lt,high,?_⟩
  rintro ⟨g,_,gh,c⟩
  exact high.excludes gh (by decide : 1 ≤ 1) c.level

theorem second_path (t : Second z) : Calls (code z) (Stages.startTape 2) := by
  obtain ⟨i,n,f,r,_⟩ := t
  have ei : i.w = [key] := by obtain ⟨_,_,_,e⟩ := f;exact e
  obtain ⟨branch,ready⟩ := resume f.ok ei
  exact (calls (ready n) r).trans ((branch.call n).to_reflTransGen.trans (first_path f))

theorem spill_literal (t : Second z) (m k : ℕ) :
    TransGen (StepR rawStep) (spill z m k) (Stages.startTape 2) := by
  have ez : z.w = [.ptr 4] := by obtain ⟨_,_,_,_,e⟩ := t;exact e
  have f := (at_ptr t.ok ez).2 m
  exact prepend (((open_root f).call k).trans ((at_ptr t.ok ez).1.call m)) (second_path t)

/-- Every generated End retains literal provenance, including its resumed outputs. -/
theorem end_literal (t : Tower.End y) :
    ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j)) (Stages.startTape 2) := by
  obtain ⟨x,s,r,e⟩ := t
  obtain ⟨_,_,a,⟨z,m,k,t,p,ex⟩,eq⟩ := id s
  rw [←Tower.exit_eq ex] at eq
  obtain ⟨fit,path⟩ := route s.1 r
  obtain ⟨ok,showY⟩ := decode fit e
  rw [←showY,eq] at path
  have q : Calls (Tower.tape a) (spill z m k) := by
    rw [←(Tower.initial t m k).2]
    rcases (Donors.path (Tower.initial t m k).1 p).2 with rfl | q
    · exact .refl
    exact q.to_reflTransGen
  intro j
  exact prepend ((resume ok rfl).1.call j)
    (path.trans (q.trans (spill_literal t m k).to_reflTransGen))

/-- The selected failure of Stock also occurs on actual literal paths. -/
theorem literal_restoration_without_stock :
    ∃ z : Config, Second z ∧ ∃ y : Point, Tower.End y ∧ y.g < z.h ∧
      Tower.High y.g (y.U.drop (y.g - 1)) ∧ ¬Tower.Stock (restored y) ∧
      ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j)) (Stages.startTape 2) := by
  obtain ⟨_,_,_,s⟩ := inhabited_boundary
  obtain ⟨z,t,_⟩ := spill_reached s
  obtain ⟨y,e,lo,high,no⟩ := end_without_stock t
  exact ⟨z,t,y,e,lo,high,no,end_literal e⟩

#print axioms first_gap
#print axioms restored_outside_first
#print axioms cycle_outside_first
#print axioms entry_path
#print axioms first_path
#print axioms literal_restoration_outside_first
#print axioms end_without_stock
#print axioms second_path
#print axioms spill_literal
#print axioms end_literal
#print axioms literal_restoration_without_stock
end Reentry
end LogicUnity.Lanes.AstraA8.Joint

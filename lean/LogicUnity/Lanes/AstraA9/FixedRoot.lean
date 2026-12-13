import LogicUnity.Lanes.AstraA9.Growth

/-! A single exact last-row test. Its one M child is a genuine
limit over the same book, targeting the first translated entry. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)

theorem fixed_child (ad : P.length+1=h) (hh : 3<h)
    (p : Book (frame P 0 1 2 h++B))
    (l : Live (frame P 0 1 2 h++B) (.level h (h+1) (h+2)))
    (e : (frame P 0 1 2 h++B).length+1=k)
    (c : Raw.case (frame P 0 1 2 h++B++[w5 h (h+1) (h+2) k])=.M) :
    let Z := frame P 0 1 2 h++B
    M (Z++[w5 h (h+1) (h+2) k])=some (Z++[pt (h+2) k]) ∧
      Raw.case (Z++[pt (h+2) k])=.limit := by
  intro Z
  have eq : span Z (h+1) (h+2)=[pt h (h+1)] :=
    span_eq (H:=P++[rt h]) (B:=[pt h (h+1)]) (by simp [ad]) (by simp [ad]) B
  have act : mapRow (single h (h+1) (h+2) k) (pt h (h+1))=pt (h+2) k := by
    simp [single,mapRow,pt,show 0<h by omega,show 1<h by omega,show 2<h by omega]
    split_ifs <;> omega
  constructor
  · have m := (M_w5 p l e c).1
    change M _=some (Z++(span Z (h+1) (h+2)).map _) at m
    rw [eq,List.map_singleton,act] at m
    exact m
  obtain ⟨D,d⟩ := p.starts
  have start : base++D=Z := d
  rw [←start,show pt (h+2) k=nodeRow (h+2) k by simp [pt,nodeRow],case_node]
  simp

/-- Only consecutive triples at a fresh frame, and only the translated
histories arising from an old base root. -/
def FixedRoot : Prop :=
  ∀ n U, let P := Floor.bare (n+1+1)
         let h := 5+2*(n+1)
         let Z := frame P 0 1 2 h++bodyAt h U
         let X := Z++[w5 h (h+1) (h+2) (Z.length+1)]
         Ranked P → Book U → Under P (U++[w5 0 1 2 (U.length+1)]) →
         Book Z → Live Z (.level h (h+1) (h+2)) →
         Under Floor.F X → Raw.case X=.M → Ranked Z →
         Ranked (Z++[w6 0 1 2 (h+2) (Z.length+1)])

theorem bo_iff_fixed : Ranked Named.bo ↔ FixedRoot := by
  constructor
  · intro r n U P h Z X _ _ _ p l u c _
    have ad : P.length+1=h := (block_info (bare_under_block (n+1))).2.1
    have m := (fixed_child ad (by unfold h;omega) p l rfl c).1
    exact (ranked_iff_child (under_floor _ u).valid c m).mp
      (ranked_under (floor_iff_small.mpr (bo_iff_small.mp r)) u)
  intro ask
  apply bo_iff_bareRoots.mpr
  intro n P h r
  cases n with
  | zero => exact (block_iff (by decide) (bare_under_block 0) r).mp Examples.ranked_two
  | succ n =>
    intro U old a _ Z p l path c rz
    have blockPath := bare_under_block (n+1)
    obtain ⟨s,t,_⟩ := block_steps blockPath
    have u := under_trans (.step (.step blockPath s) t) path
    have m := (fixed_child (P:=P) (B:=bodyAt h U) (h:=h) (block_info blockPath).2.1
      (by unfold h;omega) p l rfl c).1
    exact (ranked_iff_child (under_floor _ u).valid c m).mpr (ask n U r old a p l u c rz)

theorem small_iff_fixed : SmallClosure ↔ FixedRoot := bo_iff_small.symm.trans bo_iff_fixed

#print axioms fixed_child
#print axioms bo_iff_fixed
#print axioms small_iff_fixed
end LogicUnity.Lanes.AstraA9

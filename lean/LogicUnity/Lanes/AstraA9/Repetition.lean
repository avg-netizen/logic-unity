import LogicUnity.Lanes.AstraA9.Embedding

/-! The only remaining repetition begins exactly at the new entry.
The repeated block includes this entry. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two (Assignment image placed)
open LogicUnity.Lanes.AstraA8 (node_run)

def bodyAt (h : ℕ) (U : Pat) :=
  (U.drop 1).map (mapRow (rename h (h+1) (h+2)))

def many (P : Pat) (h : ℕ) (U : Pat) (n : ℕ) :=
  frame P 0 1 2 h++RawTransientClosure.copies (h+2) (bodyAt h U) n

theorem many_one (P h U) : many P h U 1=install P h U := by
  rw [many,copies_one]; rfl

theorem many_prefix (a : i≤j) : many P h U i <+: many P h U j :=
  (List.prefix_append_right_inj _).mpr (RawLimitCofinal.copies_prefix _ _ a)

theorem install_root (hh : 3<h) (ad : P.length+1=h) (vu : Valid U)
    (g : G (install P h (U++[rt (U.length+1)]))) :
    Branch (install P h (U++[rt (U.length+1)])) (fun m => many P h U (2^(m+1))) := by
  let V := P++[rt h]
  let f := rename h (h+1) (h+2)
  let Z := install P h U
  let X := Z++[mapRow f (rt (U.length+1))]
  have eq : install P h (U++[rt (U.length+1)])=X := Two.image_snoc vu _ _ _
  rw [eq] at g ⊢
  have len : V.length+1=h+1 := by simp [V,ad]
  have br := Two.read_call hh (by omega : h<h+1) len vu
    (show Two.ReadAt (U.length+1) (rt (U.length+1)) 2 2 from .inl ⟨rfl,rfl,rfl⟩)
    g.valid g.stable
  have ans : Two.answer U 2 (f 2) (f (U.length+1))=[pt (h+2) (f (U.length+1))] := by
    simp [Two.answer,tr,f,rename]
  change Branch X (fun _ => Z++Two.answer U 2 (f 2) (f (U.length+1))) at br
  rw [ans] at br
  have v := (br.post g.valid g.stable 0).1
  have run (m : ℕ) : rawStep (Z++[pt (h+2) (f (U.length+1))]) m =
      some (many P h U (2^(m+1))) := by
    erw [(node_run (by omega : 3≤h+2) v m).2]
    have cut : h+2-1=(frame P 0 1 2 h).length := by simp [frame];omega
    change some ((frame P 0 1 2 h++bodyAt h U).take (h+2-1)++
      copies (h+2) ((frame P 0 1 2 h++bodyAt h U).drop (h+2-1)) _) = _
    rw [cut,List.take_left,List.drop_left]
    rfl
  have lim := limit_branch run
  refine ⟨fun m => (lim.call m).trans (br.call 0),?_⟩
  rw [br.iff_rank,forall_const,lim.iff_rank]

theorem actual_root (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) :
    Book U ∧ Under Floor.F (install P h (U++[rt (U.length+1)])) ∧
    Branch (install P h (U++[rt (U.length+1)])) (fun m => many P h U (2^(m+1))) := by
  obtain ⟨w,ad,_⟩ := block_info u
  obtain ⟨s,t,_⟩ := block_steps u
  have old : Under Floor.F P :=
    .pre u ((List.prefix_append ..).trans (List.prefix_append ..)) w.starts
  have b := (under_floor _ (under_trans old a)).rootEnd.1
  have v := under_trans (.step (.step u s) t) (install_under hh u a)
  exact ⟨b,v,install_root hh ad b.valid (under_floor _ v)⟩

theorem many_under (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) (n : ℕ) :
    Under (block P h) (many P h U n) := by
  obtain ⟨w,_,_⟩ := block_info u
  obtain ⟨s,t,_⟩ := block_steps u
  have br := (actual_root hh u a).2.2
  have x := under_trans (.step (.step .self s) t) (install_under hh u a)
  have y := under_trans x (Two.under_call (br.call n))
  exact .pre y (many_prefix (by have := Nat.lt_two_pow_self (n:=n+1);omega))
    (w.starts.trans (((List.prefix_append ..).trans (List.prefix_append ..)).trans
      (List.prefix_append ..)))

/-- Append just one more copy, over a ranked book already containing
at least one. For a given receiver the cut never varies. -/
def RepeatAtEntry (P : Pat) (h : ℕ) : Prop :=
  ∀ U, Under P (U++[rt (U.length+1)]) →
    ∀ k, Ranked (many P h U (k+1)) → Ranked (many P h U (k+2))

theorem block_repeat (hh : 3<h) (u : Under Floor.F (block P h)) (r : Ranked P) :
    Ranked (block P h) ↔ RepeatAtEntry P h := by
  have g := under_floor _ u
  constructor
  · exact fun rank U a k _ =>
      (under_ranked g.valid g.stable rank _ (many_under hh u a (k+2))).2.2
  intro test
  apply (block_iff hh u r).mpr
  intro U b a _ Z _ _ _ _ rz
  have all (k : ℕ) : Ranked (many P h U (k+1)) := by
    induction k with
    | zero => rw [many_one]; exact rz
    | succ k ih => exact test U a k ih
  have br := (actual_root hh u a).2.2
  have ad := (block_info u).2.1
  have e : install P h (U++[rt (U.length+1)])=translatedRoot U (P++[rt h]) h (h+1) := by
    rw [install,placed,Two.image_snoc b.valid]
    exact root_map (by simp [ad]) b.valid
  rw [←e]
  apply br.iff_rank.mpr
  intro m
  have pos : 0<2^(m+1) := by positivity
  simpa only [Nat.sub_add_cancel pos] using all (2^(m+1)-1)

def Repetition : Prop :=
  ∀ n, Ranked (Floor.bare (n+1)) → RepeatAtEntry (Floor.bare (n+1)) (5+2*n)

theorem bo_iff_repetition : Ranked Named.bo ↔ Repetition := by
  rw [bo_iff_bareRoots]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro r
  exact (block_iff (by omega) (bare_under_block n) r).symm.trans
    (block_repeat (by omega) (bare_under_block n) r)

#print axioms many_one
#print axioms many_prefix
#print axioms install_root
#print axioms actual_root
#print axioms many_under
#print axioms block_repeat
#print axioms bo_iff_repetition
end LogicUnity.Lanes.AstraA9

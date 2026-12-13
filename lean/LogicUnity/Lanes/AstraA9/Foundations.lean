import LogicUnity.Lanes.AstraA9.RootTest

/-! Fuse the base pair with its completed frame and leading entry. -/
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

def block (P : Pat) (h : ℕ) := P++[w5 0 1 2 h]++[w4 2 h (h+1)]
def install (P : Pat) (h : ℕ) (U : Pat) := placed U (P++[rt h]) h (h+1)

theorem block_info (u : Under Floor.F (block P h)) :
    Book P ∧ P.length+1=h ∧ Live P (.level 0 1 2) := by
  have g := under_floor _ u
  have sz := g.valid.base_len
  generalize e : block P h=X at g
  cases g with
  | cap => have bad := (List.append_singleton_inj.mp e).2; simp [w4,w7] at bad
  | plain b =>
    rw [←e] at b
    have a : 2≤(P++[w5 0 1 2 h]).length := by
      by_contra! bad
      have eq := b.starts.eq_of_length (by
        change 2=(P++[w5 0 1 2 h]++[w4 2 h (h+1)]).length
        simp at bad ⊢;omega)
      have seen : w5 0 1 2 h ∈ base := by rw [eq]; simp [block]
      simp [base,w5] at seen
    exact (b.unsnoc a).1.rootEnd

theorem block_steps (u : Under Floor.F (block P h)) :
    StepR rawStep (Two.top P h) (block P h) ∧
    StepR rawStep (install P h P) (Two.top P h) ∧
    (Ranked (block P h) ↔ Ranked (install P h P)) := by
  obtain ⟨w,ad,l⟩ := block_info u
  have c := pair_case w l ad
  have m := M_pair w l ad
  have cap : G (Two.top P h) := .cap w ad l
  have pre : P <+: Two.seat P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have sz : (Two.seat P h).length+1=h+2 := by simp [Two.seat];omega
  obtain ⟨ca,ma⟩ := big_copy ad pre sz cap.valid cap.stable
    (Or.inl (show largeCap h (h+1)=largeCap h (h+1) ∧ h=h ∧ h+2=h+1+1 from ⟨rfl,rfl,rfl⟩))
  exact ⟨⟨0,by erw [rawStep,c];exact m⟩,⟨0,by erw [rawStep,ca];exact ma⟩,
    (ranked_iff_child (under_floor _ u).valid c m).trans (ranked_iff_child cap.valid ca ma)⟩

theorem install_acts (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (a : Two.ActsOn U) (u : Under Floor.F (install P h U)) :
    Ranked (install P h U) := by
  have g := under_floor _ u
  exact Two.acting_rank a hh ad (strong_root hh) rfl (pointer h (h+1)) rfl g.valid g.stable r

theorem block_iff (hh : 3<h) (u : Under Floor.F (block P h)) (r : Ranked P) :
    Ranked (block P h) ↔ RootTest P (P++[rt h]) h (h+1) := by
  obtain ⟨w,ad,_⟩ := block_info u
  obtain ⟨s,t,e⟩ := block_steps u
  have old : Under Floor.F P :=
    .pre u ((List.prefix_append ..).trans (List.prefix_append ..)) w.starts
  have new := Under.step (.step u s) t
  have lead : install P h base <+: install P h P := by
    obtain ⟨D,d⟩ := w.starts
    change _ <+: placed P _ _ _
    unfold placed
    conv => rhs; arg 3; rw [←d]
    rw [Two.image_add (U:=base) (by decide)]
    exact List.prefix_append ..
  have keep : base <+: install P h base :=
    w.starts.trans (((List.prefix_append ..).trans (List.prefix_append ..)).trans
      (List.prefix_append ..))
  exact e.trans ((placed_iff hh (by omega : h<h+1) (by simp [ad]) old new r).trans
    (and_iff_right (install_acts hh ad r Two.base_acts (.pre new lead keep))))

theorem bare_under_block (n : ℕ) :
    Under Floor.F (block (Floor.bare (n+1)) (5+2*n)) := by
  have u := (Two.bare_under (n+1+1)).1
  rw [Two.bare_step] at u
  unfold block
  rw [List.append_assoc]
  exact u

def BareRoots : Prop :=
  ∀ n, let P := Floor.bare (n+1)
       let h := 5+2*n
       Ranked P → RootTest P (P++[rt h]) h (h+1)

theorem bo_iff_bareRoots : Ranked Named.bo ↔ BareRoots := by
  rw [Two.floor_test]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro r
  have e := Two.bare_probe (n:=n) r
  rw [Two.bare_step] at e
  have eq := block_iff (by omega) (bare_under_block n) r
  unfold block at eq
  rw [List.append_assoc] at eq
  exact e.symm.trans eq

theorem small_iff_pair : SmallClosure ↔ PairClosure := by
  refine ⟨fun s => (small_split.mp s).2.1,fun pair => bo_iff_small.mp (bo_iff_bareRoots.mpr ?_)⟩
  intro n P h r
  have u : Under Floor.F (block P h) := bare_under_block n
  obtain ⟨w,e,l⟩ := block_info u
  have hi : 3<h := by unfold h;omega
  have b := w.snoc (.root e l)
  have a := (strong_root hi).apply e b.valid b.stable r
  exact (block_iff hi u r).mp
    ((ranked_iff_child (under_floor _ u).valid (pair_case w l e) (M_pair w l e)).mpr
      (pair _ _ _ _ _ _ b rfl u a))

theorem small_iff_root : SmallClosure ↔ RootClosure := by
  refine ⟨fun s => (small_split.mp s).2.2.1,fun root => bo_iff_small.mp (bo_iff_bareRoots.mpr ?_)⟩
  intro n P h _ U _ _ _ Z book live path c rz
  obtain ⟨s,t,_⟩ := block_steps (bare_under_block n)
  have u := under_trans (Under.step (.step (bare_under_block n) s) t) path
  exact (ranked_iff_child (under_floor _ u).valid c (M_w5 book live rfl c).1).mpr
    (root _ _ _ _ _ book rfl live u c rz)

#print axioms block_info
#print axioms block_steps
#print axioms install_acts
#print axioms block_iff
#print axioms bare_under_block
#print axioms bo_iff_bareRoots
#print axioms small_iff_pair
#print axioms small_iff_root
end LogicUnity.Lanes.AstraA9

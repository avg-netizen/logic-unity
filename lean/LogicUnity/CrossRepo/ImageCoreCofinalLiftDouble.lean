import LogicUnity.CrossRepo.ImageCoreCofinalLiftExactCounts


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# Two successive prescribed images

Every triple with room after the pivot has a sparse predecessor below
its head. Add this single predecessor to the finite test. It forces
the immediate successor of the pivot to land at the immediate successor
of the head. Thus a wide triple shortens to a two-step roof, and these
wide pins compose.
-/

def Double (a b : Ω) := ∃ z, Fact [a,b,z] 1 ∧ ¬ b ⋖ z

theorem Double.pin (t : Double a b) : Pin a b := ⟨t.choose,t.choose_spec.1⟩

theorem Double.incoming (k : Double a b) (low : ∀ x ∈ F, x < a) :
    ∃ r < a, (∀ x ∈ F, x < r) ∧ Sparse r ∧ Pin r a := by
  obtain ⟨z,t,u⟩ := k
  obtain ⟨p,v,w,q,_,j⟩ := ImageCoreCofinalLift.incoming t u F low
  obtain ⟨r,_,h,m,s⟩ := (show Pin p a from ⟨q,j⟩).least_above w
  exact ⟨r,h.lt,m,s,h⟩

theorem Double.test (k : Double a b) (j : a ⋖ p) (t : b ⋖ q)
    (low : ∀ x ∈ F, x ≤ q) :
    ∃ f, PosCopy a F f ∧ f b = a ∧ f q = p ∧ ∀ x ∈ F, f x ≤ p := by
  obtain ⟨r,ra,_,s,v⟩ := k.incoming (F:=∅) (by simp)
  obtain ⟨z,h,g⟩ := k
  obtain ⟨ab,bz⟩ := triple_shape h
  have qz := (le_of_not_gt fun l => t.2 bz l).lt_of_ne (fun e => g (e ▸ t))
  let G := insert r (insert b (insert q F))
  have sub : F ⊆ G := by intro x i; simp [G,i]
  have ir : r ∈ G := by simp [G]
  have ib : b ∈ G := by simp [G]
  have iq : q ∈ G := by simp [G]
  have lim (x) (i : x ∈ G) : x < z := by
    simp only [G,Finset.mem_insert] at i
    rcases i with e|e|e|e
    exacts [e.trans_lt (ra.trans (ab.trans bz)),e.trans_lt bz,e.trans_lt qz,(low _ e).trans_lt qz]
  obtain ⟨f,w,m,_⟩ := (triple_iff ab bz).mp h _ ib lim
  have u := w.2.2 [r,b,q] 1 (by simp [ir,ib,iq]) ((v.trans ⟨_,h⟩).at_succ t)
  simp only [List.map_cons,List.map_nil,w.2.1 _ ir ra,m] at u
  have next := s.triple_covBy u
  have eq : f q = p := le_antisymm (le_of_not_gt fun e => next.2 j.1 e)
    (le_of_not_gt fun e => j.2 next.1 e)
  refine ⟨f,posCopy_mono_subset w sub,m,eq,?_⟩
  intro x i
  rcases (low _ i).lt_or_eq with e|e
  · exact ((w.1 _ (sub i) _ iq e).trans_eq eq).le
  exact (congrArg f e).trans eq |>.le

theorem Double.at_second (k : Double a b) (j : a ⋖ p) (t : b ⋖ q) (u : q ⋖ z) :
    Fact [a,b,z] 1 := by
  refine (triple_iff k.pin.lt (t.1.trans u.1)).mpr ?_
  intro F _ low
  obtain ⟨f,s,v,_,m⟩ := k.test j t (F:=F) (fun _ i => le_of_not_gt fun e => u.2 e (low _ i))
  have pb := le_of_not_gt fun e => j.2 k.pin.lt e
  exact ⟨f,s,v,fun _ i => (m _ i).trans_lt (pb.trans_lt (t.1.trans u.1))⟩

variable (reg : Reg Ω)

theorem double_iff : Double a b ↔ Fact [a,b,run reg b 2] 1 :=
  ⟨fun k => k.at_second (cov_step reg a) (run_cov reg b 0) (run_cov reg b 1),
    fun h => ⟨_,h,fun e => e.2 (run_cov reg b 0).1 (run_cov reg b 1).1⟩⟩

include reg in
theorem Double.trans (v : Double a b) (w : Double b c) : Double a c := by
  have e := run_cov reg c 1
  have t := run_cov reg c 0
  have u := run_cov reg a 0
  have q := run_cov reg b 0
  have ac := v.pin.lt.trans w.pin.lt
  apply (double_iff reg).mpr
  refine (triple_iff ac (t.1.trans e.1)).mpr ?_
  intro F _ low
  obtain ⟨f,s,fc,_,m⟩ := w.test q t (F:=F) (fun _ i => le_of_not_gt fun l => e.2 l (low _ i))
  have lim (x) (i : x ∈ F.image f) : x ≤ run reg b 1 := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact m _ j
  obtain ⟨g,k,gb,_,n⟩ := v.test u q lim
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have pc := le_of_not_gt fun h => u.2 ac h
  exact ⟨g ∘ f,posCopy_comp v.pin.lt.le s sub k,by simp [fc,gb],
    fun _ i => (n _ (sub _ i)).trans_lt (pc.trans_lt (t.1.trans e.1))⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Double.test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.double_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Double.trans

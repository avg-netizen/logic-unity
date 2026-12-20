import LogicUnity.CrossRepo.ImageCoreCofinalLiftCutWindows

/-!
# Recognizing a pin at a cut by terminal tests

Reach takes care of all tests without a crossing triple.
The rest compare two cuts via their terminal profiles.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}



theorem no_through_at (u : ToPivot d p H) (t : Reach d p) (v : ¬Through H (H.erase p)) :
    Echo d H (H.erase p) := by
  intro F low
  let A := H.erase p
  have high (x) (i : x ∈ A) : d ≤ x ∧ x < p := by
    obtain ⟨n,j⟩ := Finset.mem_erase.mp i
    exact ⟨(u.2 _ j).1,(u.2 _ j).2.lt_of_ne n⟩
  have sf : F ⊆ F ∪ A := Finset.subset_union_left
  have sa : A ⊆ F ∪ A := Finset.subset_union_right
  obtain ⟨f,k,l⟩ := t.2 (F ∪ A) (fun _ i => (Finset.mem_union.mp i).elim
    (fun j => (low _ j).trans_le t.1) (fun j => (high _ j).2))
  have a := posCopy_mono_subset k sa
  have lo (x) (i : x ∈ A) := l _ (sa i)
  refine ⟨f,⟨a.1,lo,fun _ i _ j => (k.2.1 _ (sf j) (low _ j)).symm.trans_lt
    (k.1 _ (sf j) _ (sa i) ((low _ j).trans_le (high _ i).1)),?_,a.2.2,
    fun _ _ s _ i j h => trace_of_no_through v lo a.1 s i j h⟩⟩
  intro x i
  have b : Tests F d x := fun _ _ h =>
    ⟨h.1,lift_fact (t.trim (high _ i).1 (high _ i).2.le) h.2⟩
  exact b.transfer k sf low (sa i)

theorem Cut.pin_iff (reg : Reg Ω) (s : Cut d) (v : d < b) (t : Reach d b) :
    Pin d b ↔ Accepts d d b := by
  refine ⟨fun p _ u _ => p.echo u.2,?_⟩
  intro u
  have e := cov_step reg b
  refine ⟨_,(triple_iff v e.1).mpr ?_⟩
  intro H hb w
  let F := H.filter (· < d)
  let G := H.filter (d ≤ ·)
  have eq : F ∪ G = H := by
    ext x
    simp only [F,G,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun a => a.elim And.left And.left,fun i =>
      (lt_or_ge x d).imp (And.intro i) (And.intro i)⟩
  have up (x) (i : x ∈ H) : x ≤ b := le_of_not_gt fun q => e.2 q (w _ i)
  have lo (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have hi : ToPivot d b G := ⟨Finset.mem_filter.mpr ⟨hb,v.le⟩,fun _ i =>
    ⟨(Finset.mem_filter.mp i).2,up _ (Finset.mem_filter.mp i).1⟩⟩
  have a : Echo d G (G.erase b) :=
    (Classical.em (Through G (G.erase b))).elim (u G hi) (no_through_at hi t)
  obtain ⟨g,k,m,j,r⟩ := a.top_test v.le hi.2 F lo
  have low (y) (i : y ∈ G) : Tests F y (g y) := by
    unfold Tests
    rw [s.low_type lo t (hi.2 _ i).1 (hi.2 _ i).2]
    exact r _ i
  let f (x) := if x < d then x else g x
  have cf : PosCopy d H f := eq ▸
    s.paste lo (fun _ i => (hi.2 _ i).1) (fun _ i _ h => j _ h _ i) k low
  have fb : f b = d := (if_neg v.not_gt).trans m
  refine ⟨f,cf,fb,?_⟩
  intro x hx
  rcases (up x hx).lt_or_eq with l|rfl
  · exact ((cf.1 _ hx _ hb l).trans_eq fb).trans (v.trans e.1)
  exact fb.trans_lt (v.trans e.1)

namespace CutWindow
variable (w : CutWindow d p e q f g)
include w

theorem accepts (k : SamePins d p e f) (t : Pin e q) (u : ToPivot d p H) :
    Echo e H (H.erase p) := by
  have inside (x) (i : x ∈ H.erase p) := u.2 _ (Finset.mem_erase.mp i).2
  refine AtPin.echo (f:=f) ⟨t,?_,?_,?_,?_⟩
  · intro x i
    have v := inside x i
    exact ⟨(w.out _ v.1 v.2).1,
      (w.strict _ _ v.1 (v.2.lt_of_ne (Finset.mem_erase.mp i).1) le_rfl).trans_eq w.finish⟩
  · exact fun _ i _ j v => w.strict _ _ (inside _ i).1 v (inside _ j).2
  · exact fun _ _ h => w.forward_of_pins k (fun _ i => inside _ (h _ i))
  intro xs n h z i j v
  have r : z = p := of_not_not (fun a => j (Finset.mem_erase.mpr ⟨a,i⟩))
  have a := w.forward_of_pins k (zs:=xs ++ [z]) (fun _ b =>
    (List.mem_append.mp b).elim (fun c => inside _ (h _ c))
      (fun c => (List.mem_singleton.mp c).symm ▸ u.2 _ i)) v
  rwa [List.map_append,List.map_singleton,r,w.finish] at a

theorem carries_pin (reg : Reg Ω) (v : TraceLe d e) (k : SamePins d p e f)
    (dp : d < p) (t : Reach e q) (u : Pin d p) : Pin e q := by
  have eq := w.start.symm.trans_lt ((w.strict _ _ le_rfl dp le_rfl).trans_eq w.finish)
  refine (Cut.pin_iff reg w.right eq t).mpr ?_
  intro H i h
  exact v _ _ (Finset.erase_subset _ _) h (w.rev.accepts (w.reverse_pins k) u i)

end CutWindow


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_through_at
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.pin_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CutWindow.carries_pin


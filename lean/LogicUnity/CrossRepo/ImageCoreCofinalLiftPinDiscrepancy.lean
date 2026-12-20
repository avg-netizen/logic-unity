import LogicUnity.CrossRepo.ImageCoreCofinalLiftSimultaneousPins

/-!
# Finite witnesses to a first change of root pin

At a disputed pivot the two closed intervals still have the same
signed table. Both incoming root pins can be tested on the very same
finite subsets of the first interval. Some such subset with a true
triple into the pivot detects the change.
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


def ToPivot (d p : Ω) (H : Finset Ω) :=
  p ∈ H ∧ ∀ x ∈ H, d ≤ x ∧ x ≤ p

def Accepts (e d p : Ω) :=
  ∀ H, ToPivot d p H → Through H (H.erase p) → Echo e H (H.erase p)

namespace Window
variable (w : Window d p e q f g)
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

theorem pin_of_accepts (reg : Reg Ω) (k : SamePins d p e f) (dp : d < p)
    (v : Accepts e d p) : Pin e q := by
  apply pin_of_top_tests reg w.right
    (w.start.symm.trans_lt ((w.strict _ _ le_rfl dp le_rfl).trans_eq w.finish)) w.toQ
  intro G i h
  let H := G.image g
  have sub (x) (j : x ∈ G) : g x ∈ H := Finset.mem_image_of_mem g j
  have u : ToPivot d p H := by
    refine ⟨?_,fun _ j => ?_⟩
    · simpa only [← w.finish,w.gf _ w.toP.1 le_rfl] using sub _ i
    obtain ⟨x,r,rfl⟩ := Finset.mem_image.mp j
    exact w.back _ (h _ r).1 (h _ r).2
  have trace : Echo e H (H.erase p) := by
    by_cases m : Through H (H.erase p)
    · exact v H u m
    have inside (x) (j : x ∈ H.erase p) := u.2 _ (Finset.mem_erase.mp j).2
    refine echo_of_no_through (h:=f) w.right w.toQ m ?_
      (fun _ a _ b l => w.strict _ _ (inside _ a).1 l (inside _ b).2)
      (fun _ _ a => w.forward_of_pins k (fun _ j => inside _ (a _ j)))
    intro x j
    have t := inside _ j
    exact ⟨(w.out _ t.1 t.2).1,
      (w.strict _ _ t.1 (t.2.lt_of_ne (Finset.mem_erase.mp j).1) le_rfl).trans_eq w.finish⟩
  suffices v : Echo e G (G.erase q) from v.top_test w.toQ.1 h
  intro F low
  obtain ⟨r,m⟩ := trace F low
  have gq : g q = p := w.rev.finish
  have ih (x) (a : x ∈ G.erase q) := (Finset.mem_erase.mp a).2
  have sh (x) (a : x ∈ G.erase q) : g x ∈ H.erase p := by
    have b := h _ (ih _ a)
    have l := w.strict' _ _ b.1 (b.2.lt_of_ne (Finset.mem_erase.mp a).1) le_rfl
    exact Finset.mem_erase.mpr ⟨(l.trans_eq gq).ne,sub _ (ih _ a)⟩
  have onH (xs : List Ω) (a : ∀ x ∈ xs, x ∈ G.erase q) (x) (b : x ∈ xs.map g) :
      x ∈ H.erase p := by
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp b
    exact sh _ (a _ j)
  refine ⟨r ∘ g,⟨fun _ a _ b l => m.strict _ (sh _ a) _ (sh _ b)
    (w.strict' _ _ (h _ (ih _ a)).1 l (h _ (ih _ b)).2),fun _ a => m.low _ (sh _ a),
    fun _ a => m.high _ (sh _ a),fun _ a => m.test _ (sh _ a),?_,?_⟩⟩
  · intro xs n a b
    rw [← List.map_map]
    exact m.positive _ _ (onH _ a) (w.rev.forward_of_pins (w.reverse_pins k)
      (fun _ j => h _ (ih _ (a _ j))) b)
  intro xs n a z t o b
  have zq : z = q := of_not_not fun l => o (Finset.mem_erase.mpr ⟨l,t⟩)
  have u' := w.rev.forward_of_pins (w.reverse_pins k) (zs:=xs ++ [z]) (fun _ j =>
    (List.mem_append.mp j).elim (fun s => h _ (ih _ (a _ s)))
      (fun s => (List.mem_singleton.mp s).symm ▸ h _ t)) b
  rw [List.map_append,List.map_singleton,zq,gq] at u'
  rw [← List.map_map]
  exact m.endrow _ _ (onH _ a) _ u.1 (Finset.notMem_erase _ _) u'

theorem pin_iff_accepts (reg : Reg Ω) (k : SamePins d p e f) (dp : d < p) :
    Pin e q ↔ Accepts e d p :=
  ⟨fun t _ u _ => w.accepts k t u,w.pin_of_accepts reg k dp⟩

theorem test_difference (reg : Reg Ω) (v : DivergesAt d p e f y) :
    ∃ H, ToPivot d y H ∧ Through H (H.erase y) ∧
      ¬ (Echo d H (H.erase y) ↔ Echo e H (H.erase y)) := by
  obtain ⟨dy,yp,u,h⟩ := v
  have B := (w.restrict_to dy.le yp.le).pin_iff_accepts reg u dy
  have A : Pin d y ↔ Accepts d d y := by
    have t : Window d y d y id id :=
      ⟨w.left,w.left,w.toP.trim dy.le yp.le,w.toP.trim dy.le yp.le,
        fun _ i j => ⟨i,j⟩,fun _ i j => ⟨i,j⟩,fun _ _ _ l _ => l,fun _ _ _ l _ => l,
        fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    exact t.pin_iff_accepts reg (fun _ _ _ => .rfl) dy
  by_contra! k
  exact h (A.trans ((show Accepts d d y ↔ Accepts e d y from
    ⟨fun s H i j => (k H i j).mp (s H i j),fun s H i j => (k H i j).mpr (s H i j)⟩).trans B.symm))

end Window


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.pin_iff_accepts
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.test_difference

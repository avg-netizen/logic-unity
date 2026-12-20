import LogicUnity.CrossRepo.ImageCoreCofinalLiftBarrierDescent

/-!
# Extending a closed reflection over a cut

A positive map fixing the cut extends by the identity on
every strictly higher point reached from the cut. This allows
reflection all the way to the first roof outside that reach.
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


theorem Cut.extend_low (s : Cut x) (u : OpenReach x p) (bx : b ≤ x)
    (k : PosCopy b G g) (i : x ∈ G) (e : g x = x)
    (v : ∀ y ∈ F, y < x → y ∈ G) (lim : ∀ y ∈ F, y < p) :
    PosCopy b F (fun y => if y < x then g y else y) := by
  let h (y) := if y < x then g y else y
  have low {y} (l : y < x) : h y = g y := if_pos l
  have high {y} (l : x ≤ y) : h y = y := if_neg l.not_gt
  have small (y) (j : y ∈ F) (l : y < x) : g y < x :=
    (k.1 _ (v _ j l) _ i l).trans_eq e
  have mono : ∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z := by
    intro y j z m l
    rcases lt_or_ge z x with a|a
    · rw [low (l.trans a),low a]
      exact k.1 _ (v _ j (l.trans a)) _ (v _ m a) l
    rw [high a]
    rcases lt_or_ge y x with c|c
    · rw [low c]
      exact (small _ j c).trans_le a
    rwa [high c]
  refine ⟨mono,fun _ j l => (low (l.trans_le bx)).trans (k.2.1 _ (v _ j (l.trans_le bx)) l),?_⟩
  intro zs n sub w
  change Fact (zs.map h) n
  by_cases a : ∀ y ∈ zs, x ≤ y
  · rw [List.map_congr_left (f:=h) (g:=id) (fun y j => high (a _ j)),List.map_id]
    exact w
  rcases lt_or_ge zs.length (n+2) with l|l
  · exact (fact_iff_shape_of_len_lt (by simpa using l)).mpr
      ((shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape w))
  push Not at a
  have pre := s w l a
  have ne : zs ≠ [] := by intro j; simp [j] at l
  have down (z) (j : z ∈ zs.dropLast) : z ∈ G :=
    v _ (sub _ (List.mem_of_mem_dropLast j)) (pre _ j)
  have eq := List.map_congr_left (f:=h) (g:=g) (fun _ j => low (pre _ j))
  rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
  have y := sub _ (List.getLast_mem ne)
  have old : Fact (zs.dropLast ++ [zs.getLast ne]) n := by
    rw [List.dropLast_append_getLast ne]; exact w
  rcases lt_or_ge (zs.getLast ne) x with a|a
  · rw [low a,← List.map_singleton,← List.map_append]
    apply k.2.2 _ _ _ old
    intro z j
    exact (List.mem_append.mp j).elim (down _)
      (fun o => (List.mem_singleton.mp o).symm ▸ v _ y a)
  rw [high a]
  have t := u.2 _ a (lim _ y)
  have q := ((s.separates t).terminal pre a le_rfl le_rfl t.1).mp old
  apply lift_fact t
  rw [← e,← List.map_singleton,← List.map_append]
  apply k.2.2 _ _ _ q
  intro z j
  exact (List.mem_append.mp j).elim (down _)
    (fun o => (List.mem_singleton.mp o).symm ▸ i)

theorem Resets.extend_refl (s : Resets b x z) (k : Cut x) (u : OpenReach x p) (bx : b ≤ x)
    (ne : xs ≠ []) (lo : ∀ a ∈ xs, b ≤ a ∧ a < x)
    (r : Refl (BelowR Fact z) xs z l) : Refl (BelowR Fact p) xs p l := by
  intro F lim
  let G := insert x (F.filter (· < x))
  have i : x ∈ G := Finset.mem_insert_self _ _
  have sub (y) (j : y ∈ F) (o : y < x) : y ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨j,o⟩)
  have small (y) (j : y ∈ G) : y ≤ x :=
    (Finset.mem_insert.mp j).elim Eq.le (fun a => (Finset.mem_filter.mp a).2.le)
  obtain ⟨g,w,e,t,h,j⟩ := s.closed bx ne lo r small
  have m := k.extend_low u bx w i e sub lim
  let f (y) := if y < x then g y else y
  have high (y) (a : y ∈ F) : f y < p := by
    unfold f
    split
    · next q => exact (t _ (sub _ a q) q).trans_le u.1
    exact lim _ a
  refine ⟨f,m.1,?_,?_,fun ys n h' v => ⟨m.2.2 _ _ v h'.1,?_⟩⟩
  · intro y a o
    have b := List.head_mem ne
    have l := (o _ b).trans (lo _ b).2
    exact (if_pos l).trans (h _ (sub _ a l) o)
  · intro n a c ia ic q
    have l := (lo _ (List.mem_of_getElem? ic)).2
    exact (if_pos l).trans (j _ _ _ ia ic (sub _ q l))
  intro y a
  obtain ⟨_,o,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? a)
  exact high _ (v _ o)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.extend_low
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Resets.extend_refl

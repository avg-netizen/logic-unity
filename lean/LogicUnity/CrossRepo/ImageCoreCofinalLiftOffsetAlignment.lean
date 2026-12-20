import LogicUnity.CrossRepo.ImageCoreCofinalLiftOffsetMaps

/-!
# Transport of the aligned rows under an offset map

The new upper gap may have a different length. Equality of the
indices selected by each matched pair is exactly what is needed
to preserve the two alignment conditions.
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


variable {reg : Reg Ω} {B : Ω → Ω} {i j w : Ω → ℕ} {P : Ω → Ω → Prop}

namespace OffsetMap
variable (o : OffsetMap G B i j) (s : FreeRuns reg G B i)
  (t : WeightedForest reg F (G.image B) a b d P w f)
local notation "g" => placeSegments reg f B j
include o s t

theorem triple (lim : ∀ z ∈ G, j z ≤ w (B z) + 1)
    (jx : x ∈ G) (jy : y ∈ G) (jz : z ∈ G) (xy : x < y) (yz : y < z) :
    Fact [g x,g y,g z] 1 ↔ B x = x ∧ B y = y ∧ P x y ∧ B z = y ∧ j z ≤ w x + 1 := by
  have ix := Finset.mem_image_of_mem B jx
  have iy := Finset.mem_image_of_mem B jy
  have iz := Finset.mem_image_of_mem B jz
  have roof (e : B z = y) : g z = run reg (f y) (j z) := by rw [placeSegments,e]
  constructor
  · intro h
    have ex : B x = x := by
      apply (o.base s jx).mp
      cases r : j x with
      | zero => rfl
      | succ k =>
        rw [placeSegments,r] at h
        exact (no_triple_succ (run_cov reg _ k) _ _ h).elim
    have ey : B y = y := by
      apply (o.base s jy).mp
      by_contra! v
      have l := (t.root _ ix).lt.le.trans (run_ge reg (f (B x)) (j x))
      exact t.no_inner iy l (Nat.pos_of_ne_zero v) (lim _ jy) ⟨_,h⟩
    rw [o.at_base s jx ex,o.at_base s jy ey] at h
    rw [ex] at ix;rw [ey] at iy
    have p := (t.reach _ ix _ iy xy).mp (show Pin (f x) (f y) from ⟨_,h⟩).reach
    have u := (t.cap _ ix).bound h
    have ez := s.mono jy jz yz.le
    rw [ey] at ez
    have q : B z = y := by
      apply Eq.symm
      exact ez.eq_of_not_lt (fun l => (t.far iy iz l _).not_ge
        ((run_ge reg (f (B z)) (j z)).trans u))
    rw [roof q] at u
    exact ⟨ex,ey,p,q,(run_strict reg _).le_iff_le.mp u⟩
  rintro ⟨ex,ey,p,ez,u⟩
  rw [ex] at ix;rw [ey] at iy
  have l := o.placed_strict s t _ jy _ jz yz
  rw [o.at_base s jy ey,roof ez] at l
  have v := lim _ jz
  rw [ez] at v
  have m : 0 < j z := (run_strict reg (f y)).lt_iff_lt.mp l
  rw [o.at_base s jx ex,o.at_base s jy ey,roof ez]
  obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero m.ne'
  rw [r]
  exact ((t.width _ ix _ iy xy k (by omega)).mpr ⟨p,by omega⟩).row



variable (v : Generated reg c G) (sep : Separates c Set.univ)
include v sep

theorem aligned_iff (sub : ∀ x ∈ zs, x ∈ G) (jx : x ∈ G) (jy : y ∈ G)
    (jz : z ∈ G) (p : Fact [x,y,z] 1) (e : run reg y (m+1) = z)
    (r : j z = n+1) :
    Aligned reg zs l m x y ↔ Aligned reg (zs.map g) l n (g x) (g y) := by
  have mem (k q) (u : zs.dropLast[k]? = some q) :=
    sub _ (List.mem_of_mem_dropLast (List.mem_of_getElem? u))
  have hxy : Width reg m x y := width_iff.mpr (e.symm ▸ p)
  have ex := (s.base jx).mp (s.finite.free jx hxy.pin)
  obtain ⟨ey,ez⟩ := s.starts _ jx _ jy _ jz p
  have endi : i z = m+1 := by
    have h := s.run_eq _ jz
    rw [ez] at h
    exact (run_strict reg _).injective (h.trans e.symm)
  constructor
  · intro h k u a q b
    simp only [← List.map_dropLast,List.getElem?_map,Option.map_eq_some_iff] at q b
    obtain ⟨u,k',rfl⟩ := q
    obtain ⟨a,k'',rfl⟩ := b
    obtain ⟨p',l',u',a'⟩ := h k _ _ k' k''
    have ju := mem _ _ k'
    have ja := mem _ _ k''
    have az : a < z := a'.trans_lt ((run_strict reg y (Nat.lt_succ_of_le l')).trans_eq e)
    have bu := s.lower_segment v sep jx hxy ju ((run_ge reg _ _).trans_eq u'.symm)
      (u'.le.trans ((run_strict reg _).monotone l'))
    have ba := s.upper_segment jx jy jz p ja ((run_ge reg _ _).trans_eq a'.symm) az.le
    have iu := s.run_eq _ ju
    have ia := s.run_eq _ ja
    rw [bu] at iu
    rw [ba] at ia
    have eq := (o.match_iff _ jx _ jy _ jz p _ ju bu _ ja ba az).mp
      (((run_strict reg _).injective (iu.trans u')).trans
        ((run_strict reg _).injective (ia.trans a')).symm)
    refine ⟨j a,Nat.le_of_lt_succ (((o.within s ja jz (ba.trans ez.symm)).mp az).trans_eq r),?_,?_⟩
    · rw [o.at_base s jx ex,placeSegments,bu,eq]
    rw [o.at_base s jy ey,placeSegments,ba]
  intro h k u a q b
  obtain ⟨p',l',u',a'⟩ := h k (g u) (g a)
    (by rw [← List.map_dropLast,List.getElem?_map,q];rfl)
    (by rw [← List.map_dropLast,List.getElem?_map,b];rfl)
  have ju := mem _ _ q
  have ja := mem _ _ b
  obtain ⟨bu,iu⟩ := o.placed_offset s t jx ju ex u'
  obtain ⟨ba,ia⟩ := o.placed_offset s t jy ja ey a'
  have az : a < z := (o.within s ja jz (ba.trans ez.symm)).mpr
    (ia.trans_lt ((Nat.lt_succ_of_le l').trans_eq r.symm))
  have eq := (o.match_iff _ jx _ jy _ jz p _ ju bu _ ja ba az).mpr (iu.trans ia.symm)
  have i' := (s.run_eq _ ju).symm
  have j' := (s.run_eq _ ja).symm
  rw [bu,eq] at i'
  rw [ba] at j'
  exact ⟨_,Nat.le_of_lt_succ (((s.index_lt ja jz (ba.trans ez.symm)).mp az).trans_eq endi),i',j'⟩

end OffsetMap


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.OffsetMap.triple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.OffsetMap.aligned_iff


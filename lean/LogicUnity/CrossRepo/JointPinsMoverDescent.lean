import LogicUnity.CrossRepo.JointPinsNativeClosure
import LogicUnity.CrossRepo.JointPinsOrbit

/-!
# Finite pullbacks descend to native suborders

Only the graph on those points whose old reply lies in the suborder
has to be prescribed. The rest of the response can be chosen anew.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega FactLogic Cardinal
universe u v
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {B : Set X}

def Pulls (f : X → X) := ∀ c (F : Finset X), (∀ p ∈ F, p < f c) → ∃ h : X → X,
  (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧ (∀ a, f a ∈ F → h (f a) = a) ∧
  (∀ p ∈ F, h p < c) ∧
    ∀ m x y, E m x y → (∀ i ≤ m, x i ∈ F ∧ y i ∈ F) → E m (h ∘ x) (h ∘ y)

variable {f g : X → X}

theorem Pulls.comp (u : Pulls f) (v : Pulls g) : Pulls (f ∘ g) := by
  classical
  intro c F l
  obtain ⟨a,m,p,b,r⟩ := u (g c) F l
  have i (x) (hx : x ∈ F) := Finset.mem_image_of_mem a hx
  obtain ⟨d,n,q,t,s⟩ := v c (F.image a) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact b _ hy)
  refine ⟨d ∘ a,fun _ x _ y w => n _ (i _ x) _ (i _ y) (m _ x _ y w),?_,
    fun _ w => t _ (i _ w),fun _ _ _ h w => s _ _ _ (r _ _ _ h w)
      (fun _ z => ⟨i _ (w _ z).1,i _ (w _ z).2⟩)⟩
  intro x e
  have j := p (g x) e
  exact (congrArg d j).trans (q _ (j ▸ i _ e))

theorem Native.pulls (v : Native B) (u : Pulls f) (w : Set.MapsTo f B B) :
    Pulls (w.restrict f B B) := by
  classical
  intro c F l
  let A := F.image Subtype.val
  have mem (x : B) (e : x ∈ F) : x.val ∈ A := Finset.mem_image_of_mem _ e
  have sub (x) (h : x ∈ A.toList) : x ∈ B := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp h)
    exact p.property
  obtain ⟨a,m,p,b,r⟩ := u c.val A (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact l _ hy)
  let K := (A.filter (fun x => a x ∈ B)).toList
  have z : CopyTo c.val A.toList K (K.map a) a := by
    refine ⟨fun _ x _ y => m _ (Finset.mem_toList.mp x) _ (Finset.mem_toList.mp y),rfl,
      fun _ x => b _ (Finset.mem_toList.mp x),?_⟩
    exact fun _ _ _ h q => r _ _ _ h (fun _ e =>
      ⟨Finset.mem_toList.mp (q _ e).1,Finset.mem_toList.mp (q _ e).2⟩)
  have hK (x) (i : x ∈ K) := Finset.mem_filter.mp (Finset.mem_toList.mp i)
  obtain ⟨g,t,j⟩ := v.copies c.val c.property A.toList K (K.map a) sub
    (fun _ i => sub _ (Finset.mem_toList.mpr (hK _ i).1)) (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (hK _ hy).2) ⟨a,z⟩
  have s (x) (l : x ∈ F) := Finset.mem_toList.mpr (mem x l)
  let d (x : B) : B := if e : x ∈ F then ⟨g x.val,j _ (s _ e)⟩ else x
  have e (x) (l : x ∈ F) : (d x).val = g x.val := by simp [d,l]
  refine ⟨d,?_,?_,?_,?_⟩
  · intro x i y k xy
    exact (e x i).trans_lt ((t.order _ (s _ i) _ (s _ k) xy).trans_eq (e y k).symm)
  · intro x k
    have h := p x.val (mem _ k)
    have u : f x.val ∈ K := Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨mem _ k,h.symm ▸ x.property⟩)
    exact Subtype.ext ((e _ k).trans ((List.map_inj_left.mp t.graph _ u).trans h))
  · exact fun _ i => (e _ i).trans_lt (t.bound _ (s _ i))
  · intro n x y h l
    apply (v.rows _ _ _).mpr
    have a' := t.rows _ _ _ ((v.rows _ _ _).mp h)
      (fun _ i => ⟨s _ (l _ i).1,s _ (l _ i).2⟩)
    exact a'.congr (fun _ i => (e _ (l _ i).1).symm) (fun _ i => (e _ (l _ i).2).symm)

theorem Native.mover (v : Native B) (w : Set.MapsTo f B B) {c : B}
    (h : Mover f c.val) : Mover (w.restrict f B B) c := by
  refine ⟨fun _ _ l => h.mono l,fun _ l => Subtype.ext (h.fix _ l),h.moves,?_,
    v.pulls h.back w⟩
  intro n x y t
  exact (v.rows _ _ _).mpr (h.keep _ _ _ ((v.rows _ _ _).mp t))


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Pulls.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Native.pulls
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Native.mover

import LogicUnity.CrossRepo.ImageCoreCofinalLiftLowTargets
import LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen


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
# Roofs beyond the greatest reachable point

A single finite witness prevents a positive copy from lowering the
endpoint of the head's reachable interval. Reflecting a row whose roof
lies above this endpoint, with the witness included, gives an earlier
head with exactly the same endpoint. All strictly earlier roofs of the
same pair beyond the endpoint again lie beyond that same endpoint,
with every positive relation among them retained.
-/

open ImageCoreReachMaxAndMinimalScreen
variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg
local notation "E" => reachMax reg

def Beyond (reg : Reg Ω) (a b z : Ω) :=
  a < (leastPosCoreI reg) ∧ Fact [a,b,z] 1 ∧ reachMax reg a < z

theorem Beyond.pin (v : Beyond reg a b z) : Pin a b := ⟨_,v.2.1⟩

theorem Beyond.gap (v : Beyond reg a b z) : crest reg b ≤ E a := by
  have u : crest reg b ≤ z := by
    by_contra! e
    obtain ⟨_,q⟩ := before_crest e
    obtain ⟨n,_,t⟩ := run_index (triple_shape v.2.1).2 q
    have h := v.2.1
    rw [← t] at h
    have r := reach_le_reachMax reg v.1 (width_iff.mpr h).cover
    exact v.2.2.not_ge (t.symm.le.trans r)
  exact reach_le_reachMax reg v.1 (Wide.some reg v.2.1 u).reach

theorem Beyond.wide (v : Beyond reg a b z) : Wide reg a b :=
  Wide.some reg v.2.1 (v.gap.trans v.2.2.le)

/-- A witness through the last reachable point whose image cannot
lie strictly below that point. -/
def Wall (reg : Reg Ω) (a : Ω) (F : Finset Ω) :=
  (∀ x ∈ F, x ≤ reachMax reg a) ∧ ∀ f, PosCopy a F f → ¬(∀ x ∈ F, f x < reachMax reg a)

theorem exists_wall (v : a < D) : ∃ F, Wall reg a F := by
  by_contra! w
  have no := (reachBound_mem reg v).2
  apply no
  refine ⟨(lt_reachBound reg v).le,?_⟩
  intro F low
  have u : ∀ x ∈ F, x ≤ E a :=
    fun _ i => le_of_not_gt fun h => (reachMax_covBy_reachBound reg v).2 h (low _ i)
  have yes : ∃ f, PosCopy a F f ∧ ∀ x ∈ F, f x < E a := by
    by_contra! t
    exact w F ⟨u,fun f k l => by obtain ⟨x,i,m⟩ := t f k; exact (l x i).not_ge m⟩
  obtain ⟨f,k,m⟩ := yes
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have lim (x) (i : x ∈ F.image f) : x < E a := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact m _ j
  obtain ⟨g,h,u⟩ := (reach_reachMax reg v).2 _ lim
  exact ⟨g ∘ f,posCopy_comp le_rfl k sub h,fun _ i => u _ (sub _ i)⟩

theorem Wall.eq (v : Wall reg a F) (u : a < D) (k : Pin r a)
    (l : ∀ x ∈ F, x < a → x < r) : E r = E a := by
  have rd := k.lt.trans u
  refine le_antisymm ?_ (reach_le_reachMax reg rd (k.reach.trans (reach_reachMax reg u)))
  by_contra! e
  obtain ⟨g,j,t⟩ := (reach_reachMax reg rd).2 F (fun _ i => (v.1 _ i).trans_lt e)
  exact v.2 g ⟨j.1,fun _ i w => j.2.1 _ i (l _ i w),j.2.2⟩
    (fun _ i => ((t _ i).trans k.lt).trans_le (le_reachMax reg u))

theorem Wall.prevent (v : Wall reg a F) (k : PosCopy a H f) (s : F ⊆ H)
    (i : x ∈ H) (u : E a < x) : E a < f x := by
  by_contra! e
  exact v.2 f (posCopy_mono_subset k s) (fun _ j =>
    (k.1 _ (s j) _ i ((v.1 _ j).trans_lt u)).trans_le e)

/-- Lower the head while retaining all earlier roofs beyond its
reach, on the same side of the very same endpoint. -/
theorem Beyond.reflect (v : Beyond reg a b z) (low : ∀ x ∈ F, x < a)
    (small : ∀ x ∈ G, x < z) :
    ∃ r < a, (∀ x ∈ F, x < r) ∧ Pin r a ∧ E r = E a ∧
      ∃ f, PosCopy a G f ∧ f a = r ∧ f b = a ∧ (∀ x ∈ G, f x < z) ∧
        (∀ x ∈ G, E a < x → E a < f x) ∧
        ∀ x ∈ G, Beyond reg a b x → Beyond reg r a (f x) := by
  obtain ⟨W,t⟩ := exists_wall v.1
  obtain ⟨ab,bz⟩ := triple_shape v.2.1
  let H := insert a (insert b (W ∪ (F ∪ G)))
  have ia : a ∈ H := by simp [H]
  have ib : b ∈ H := by simp [H]
  have sw : W ⊆ H := by intro x i; simp [H,i]
  have sf : F ⊆ H := by intro x i; simp [H,i]
  have sg : G ⊆ H := by intro x i; simp [H,i]
  have lim (x) (i : x ∈ H) : x < z := by
    simp only [H,Finset.mem_insert,Finset.mem_union] at i
    rcases i with i|i|i|i|i
    exacts [i.trans_lt (ab.trans bz),i.trans_lt bz,(t.1 _ i).trans_lt v.2.2,
      (low _ i).trans (ab.trans bz),small _ i]
  have first := v.wide 0
  let y := run reg b 1
  have yz : y < z := ((run_lt_crest reg b 1).trans_le v.gap).trans v.2.2
  have s : H ⊆ insert y H := Finset.subset_insert _ _
  obtain ⟨f,k,e,m⟩ := (triple_iff ab bz).mp v.2.1 (insert y H) (s ib)
    (fun _ i => (Finset.mem_insert.mp i).elim (fun h => h.trans_lt yz) (lim _))
  have pin : Pin (f a) a := by
    have h := k.2.2 [a,b,y] 1 (by simp [ia,ib]) first.row
    exact ⟨f y,by simpa only [List.map_cons,List.map_nil,e] using h⟩
  have nearby (x) (i : x ∈ H) (l : x < a) :=
    (k.2.1 _ (s i) l).symm.trans_lt (k.1 _ (s i) _ (s ia) l)
  have eq := t.eq v.1 pin (fun _ i => nearby _ (sw i))
  have keep (x) (i : x ∈ G) := t.prevent k (sw.trans s) (s (sg i))
  refine ⟨_,pin.lt,fun _ i => nearby _ (sf i) (low _ i),pin,eq,f,
    posCopy_mono_subset k (sg.trans s),rfl,e,fun _ i => m _ (s (sg i)),keep,?_⟩
  intro x i h
  have u := k.2.2 [a,b,x] 1 (by simp [ia,ib,sg i]) h.2.1
  exact ⟨pin.lt.trans v.1,by simpa only [List.map_cons,List.map_nil,e] using u,
    eq.trans_lt (keep _ i h.2.2)⟩

theorem Beyond.earlier (v : Beyond reg a b z) (w : Beyond reg a b x) (l : x < z) :
    Accum a (fun r => E r = E a ∧ ∃ y, Beyond reg r a y) := by
  intro F low
  obtain ⟨r,u,t,_,e,f,_,_,_,_,_,k⟩ := v.reflect low (G:={x}) (by simpa)
  exact ⟨r,u,t,e,f x,k _ (Finset.mem_singleton_self _) w⟩

theorem Beyond.active (v : Beyond reg a b z) (t : Active z) :
    Accum a (fun r => E r = E a ∧ ∃ y, Beyond reg r a y) := by
  obtain ⟨_,l,k,_,h⟩ := t.recurring (tests_empty z z) (by simp) v.2.1 v.2.2
  exact v.earlier ⟨v.1,h,l⟩ k

def FirstBeyond (reg : Reg Ω) (a : Ω) :=
  (∃ b z, Beyond reg a b z) ∧ ∀ r < a, reachMax reg r = reachMax reg a → ∀ b z, ¬Beyond reg r b z

theorem Beyond.first (v : Beyond reg a b z) :
    ∃ r ≤ a, E r = E a ∧ FirstBeyond reg r := by
  let S := {r | E r = E a ∧ ∃ b z, Beyond reg r b z}
  have j : a ∈ S := ⟨rfl,b,z,v⟩
  let r := wellFounded_lt.min S ⟨a,j⟩
  have k : r ∈ S := wellFounded_lt.min_mem S _
  exact ⟨r,wellFounded_lt.min_le j,k.1,k.2,fun _ l e p q t =>
    wellFounded_lt.not_lt_min S ⟨e.trans k.1,p,q,t⟩ l⟩

theorem FirstBeyond.unique (u : FirstBeyond reg a) (v : Beyond reg a b z)
    (w : Beyond reg a b x) : z = x := by
  have k : ¬ Accum a (fun r => E r = E a ∧ ∃ y, Beyond reg r a y) := by
    intro h
    obtain ⟨r,l,_,e,y,t⟩ := h ∅ (by simp)
    exact u.2 _ l e _ y t
  rcases lt_trichotomy z x with l|l|l
  exacts [(k (w.earlier v l)).elim,l,(k (v.earlier w l)).elim]

theorem FirstBeyond.inactive (u : FirstBeyond reg a) (v : Beyond reg a b z) : ¬Active z := by
  intro t
  obtain ⟨r,l,_,e,y,h⟩ := v.active t ∅ (by simp)
  exact u.2 _ l e _ y h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Beyond.gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Beyond.reflect
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Beyond.first
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstBeyond.unique
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstBeyond.inactive

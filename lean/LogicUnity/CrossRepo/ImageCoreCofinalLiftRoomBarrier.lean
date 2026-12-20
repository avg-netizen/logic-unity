import LogicUnity.CrossRepo.ImageCoreCofinalLiftRoomLoss

/-!
# All later placements in the first component share one endpoint

A finite positive diagram may fit into many overlapping pinned
intervals. Once the first head is chosen, every such interval
starting within its reach has the very same right endpoint.
Its left endpoint can be reset to the first head by an incoming
pin. All other placements start strictly beyond the component.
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


theorem Fits.lower_room (u : Pin x q) (v : Fits G y r) (w : Pin y r)
    (l : x ≤ y) (m : r < q) (low : ∀ z ∈ F, z < x) (reg : Reg Ω) :
    ∃ a < x, PinRoom G a ∧ (∀ z ∈ F, z < a) ∧ Tests F x a := by
  obtain ⟨f,j,s,h⟩ := v
  have k := room_pinned w j
  have t : Rooted y (RoomSet y r G f) id := ⟨posCopy_id _ _,fun _ _ => id⟩
  obtain ⟨g,b,c,i,e⟩ := t.shift k.start k.high u l (fun _ a =>
    (k.range.2 _ a).2.trans_lt m) low reg
  exact ⟨g y,c _ k.start,room_image w j s h b,i,e⟩

theorem FirstRoom.barrier (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (w : Pin y r) (h : Fits G y r) (by' : b ≤ y) (t : Tests F d y) (reg : Reg Ω) :
    (r = q ∧ (x = y ∨ Pin x y)) ∨ stepUp reg q < y := by
  have xy := v.least y by' t ⟨r,w,h⟩
  rcases lt_or_ge (stepUp reg q) y with a|a
  · exact .inr a
  have e := v.endpoint reg u k
  have m := e.last (e.cover.trim ((reachRoot_le reg x).trans xy) a) w
  have eq : r = q := m.eq_or_lt.elim id (fun z => by
    obtain ⟨p,j⟩ := v.prev
    obtain ⟨a,c,h',g,l⟩ := h.lower_room u w xy z (F:=insert p F) (fun _ i =>
      ((Finset.mem_insert.mp i).elim (fun e => e.trans_lt j.1) (v.low _)).trans_le v.above) reg
    have ba : b ≤ a := le_of_not_gt fun o => j.2 (g _ (Finset.mem_insert_self _ _)) o
    have s : Tests F d a :=
      fun _ _ e => l.subset (Finset.subset_insert _ _) _ _ (v.test _ _ e)
    exact (c.not_ge (v.least _ ba s h')).elim)
  exact .inl ⟨eq,xy.eq_or_lt.imp_right (fun l => u.ancestor l (eq ▸ w.reach))⟩

def BeforeNextRoom (reg : Reg Ω) (d q z : Ω) (G F : Finset Ω) :=
  ∀ y, stepUp reg q < y → y < z → Tests F d y → ¬PinRoom G y

def Resets (b x z : Ω) :=
  ∃ A : Finset Ω, (∀ a ∈ A, a < z) ∧ x ∈ A ∧
    ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → x = f x ∨ Pin x (f x)

theorem FirstRoom.resets (v : FirstRoom d b x G F) (u : Pin x q) (k : Fits G x q)
    (reg : Reg Ω) (m : stepUp reg q < z) (n : BeforeNextRoom reg d q z G F) :
    Resets b x z := by
  obtain ⟨a,j⟩ := v.prev
  obtain ⟨f,h,r,t⟩ := k
  have w := room_pinned u h
  let H := RoomSet x q G f
  let A := insert a (F ∪ insert (stepUp reg q) H)
  have sub : H ⊆ A := by
    intro p i
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem i))
  have sf : F ⊆ A := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have ia : a ∈ A := Finset.mem_insert_self _ _
  have iq : stepUp reg q ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have qz := (cov_step reg q).1.trans m
  have bz := v.above.trans_lt (u.lt.trans qz)
  refine ⟨A,?_,sub w.start,?_⟩
  · intro p i
    simp only [A,Finset.mem_insert,Finset.mem_union] at i
    rcases i with l|l|l|l
    exacts [l.trans_lt (j.1.trans bz),(v.low _ l).trans bz,l.trans_lt m,
      (w.range.2 _ l).2.trans_lt qz]
  intro g e l
  have px := e.2.1 _ ia j.1
  have bg : b ≤ g x := le_of_not_gt fun s => j.2 (px.symm.trans_lt
    (e.1 _ ia _ (sub w.start) (j.1.trans_le v.above))) s
  have tg := v.test.transfer e sf v.low (sub w.start)
  have p : Pin (g x) (g q) :=
    ⟨_,e.2.2 [x,q,stepUp reg q] 1 (by simp [sub w.start,sub w.range.1,iq])
      (u.at_succ (cov_step reg q))⟩
  have onA (y) (i : y ∈ G) : f y ∈ A :=
    sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)))
  have fit : Fits G (g x) (g q) := by
    refine ⟨g ∘ f,fun _ i => ⟨?_,e.1 _ (onA _ i) _ (sub w.range.1) (h _ i).2⟩,
      fun _ i _ y m => e.1 _ (onA _ i) _ (onA _ y) (r _ i _ y m),?_⟩
    · exact (h _ i).1.lt_or_eq.elim (fun s => (e.1 _ (sub w.start) _ (onA _ i) s).le)
        (fun s => (congrArg g s).le)
    intro xs n s a
    rw [← List.map_map]
    apply e.2.2 _ _ _ (t _ _ s a)
    intro y i
    obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
    exact onA _ (s _ j)
  exact ((v.barrier u ⟨f,h,r,t⟩ p fit bg tg reg).resolve_right
    (fun j => n _ j (l _ (sub w.start)) tg ⟨_,p,fit⟩)).2


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fits.lower_room
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.barrier
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstRoom.resets


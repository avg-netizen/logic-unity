import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstEndpoint

/-!
# Positive placements across a missing signed interval

If a signed interval cannot be copied below the positive core,
each rooted placement in a late stopped component gives two
alternatives. Either its full positive diagram, including its pins,
already occurs before the missing endpoint, or the two intervals
disagree on a root pin strictly before one of them runs out.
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


def OccursBefore (d : Ω) (G : Finset Ω) (p z : Ω) :=
  ∃ f, Rooted d G f ∧ d ≤ f d ∧ f p < z

def Dispute (d z r t : Ω) :=
  ∃ u ≤ z, ∃ v ≤ t, ∃ f g y, Window d u r v f g ∧ DivergesAt d u r f y

theorem Dispute.contact {t : Ω} (h : Dispute d z r t) : Contact d ∨ Contact r := by
  obtain ⟨_,_,_,_,_,_,_,w,v⟩ := h
  exact (w.difference_contact v).imp And.left And.left

theorem Dispute.finite {t : Ω} (reg : Reg Ω) (h : Dispute d z r t) :
    ∃ y < z, ∃ H, ToPivot d y H ∧ Through H (H.erase y) ∧
      ¬ (Echo d H (H.erase y) ↔ Echo r H (H.erase y)) := by
  obtain ⟨_,a,_,_,_,_,y,w,v⟩ := h
  exact ⟨y,v.2.1.trans_le a,w.test_difference reg v⟩

theorem Window.carry_placement (w : Window r x e y g h)
    (t : SamePins r x e g) (k : PinnedTop d G p) (v : Rooted d G f)
    (low : r ≤ f d) (top : f p < x) :
    Rooted d G (g ∘ f) ∧ e ≤ g (f d) ∧ g (f p) < y := by
  have lim (z) (i : z ∈ G) : r ≤ f z ∧ f z < x :=
    ⟨low.trans (k.last v _ i).1,(k.last v _ i).2.trans_lt top⟩
  refine ⟨⟨⟨fun _ i _ j l => w.strict _ _ (lim _ i).1 (v.1.1 _ i _ j l) (lim _ j).2.le,
    fun _ i l => (l.not_ge (k.high _ i)).elim,?_⟩,?_⟩,
    (w.out _ low (lim _ k.start).2.le).1,
    (w.strict _ _ (lim _ k.range.1).1 top le_rfl).trans_eq w.finish⟩
  · intro xs n a b
    rw [← List.map_map]
    apply w.forward_of_pins t _ (v.1.2.2 _ _ a b)
    intro z i
    obtain ⟨m,j,rfl⟩ := List.mem_map.mp i
    have l := lim _ (a _ j)
    exact ⟨l.1,l.2.le⟩
  intro z i l
  have m := v.2 _ i l
  exact w.transport_pin t m (low.trans_lt m.lt) (lim _ i).2

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem Gap.compare_placement {t : Ω} (v : Gap D O (Set.Ioo b D) z)
    (br : b < r) (td : t < D) (s : Stopped r) (m : Reach r t)
    (k : PinnedTop D G p) (u : Rooted D G f) (low : r ≤ f D) (top : f p < t) :
    OccursBefore D G p z ∨ Dispute D z r t := by
  have a : Reach D z := ⟨v.ge,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  rcases compare ((least_blocks reg).stopped reg) s a m with c|c
  · obtain ⟨q,l,g,h,w⟩ := c
    by_cases e : SamePins D z r g
    · obtain ⟨H,j,no⟩ := v
      exact (no g (w.copy_of_pins reg e j) (fun _ i =>
        let o := w.out _ (j _ i).1 (j _ i).2
        ⟨br.trans_le o.1,o.2.trans_lt (l.trans_lt td)⟩)).elim
    obtain ⟨y,d⟩ := divergence e
    exact .inr ⟨z,le_rfl,q,l,g,h,y,w,d⟩
  obtain ⟨q,l,g,h,w⟩ := c
  by_cases e : SamePins r t D g
  · obtain ⟨b,i,j⟩ := w.carry_placement e k u low top
    exact .inl ⟨_,b,i,j.trans l⟩
  obtain ⟨y,d⟩ := divergence e
  exact .inr ⟨q,l.le,t,le_rfl,h,g,g y,w.rev,w.reverse_difference d⟩

open ImageCoreReachMaxAndMinimalScreen

theorem Gap.first_placement {c : Ω} (v : Gap D O (Set.Ioo b D) z)
    (bc : b ≤ c) (cd : c < D) (low : ∀ t ∈ F, t ≤ c) (k : PinnedTop D G p)
    (absent : ¬OccursBefore D G p z) :
    ∃ a f r, c < a ∧ FirstPlacement D a p G F f ∧
      Inside F c D r ∧ ExactEnd reg r (f p) ∧ stepUp reg (f p) < D ∧
      r ≤ f D ∧ Dispute D z r (stepUp reg (f p)) := by
  obtain ⟨a,f,l,m,j⟩ := ImageCoreCofinalLift.first_placement reg k low cd
  let r := reachRoot reg (f D)
  have ar : a ≤ r := stopped_root_after reg m.stop m.place.above
  have e := m.endpoint reg
  have rd : r < D := e.below.trans_lt j
  have td := (reach_le_reachMax reg rd e.cover).trans_lt (reachMax_lt_D reg rd)
  have t := (reach_tests reg m.stop ar m.low (reach_reachRoot reg _)).mpr m.place.test
  have rD : r ≤ f D := reachRoot_le reg _
  have g := v.compare_placement reg (bc.trans_lt (l.trans_le ar)) td e.stop e.cover k
    m.place.rooted rD (cov_step reg _).1
  exact ⟨a,f,r,l,m,⟨l.trans_le ar,rd,t⟩,e,td,rD,g.resolve_left absent⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Dispute.finite
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.carry_placement
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.compare_placement
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.first_placement


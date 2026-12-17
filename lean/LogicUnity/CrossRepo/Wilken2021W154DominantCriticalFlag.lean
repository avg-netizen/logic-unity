import LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer

namespace LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W150QuotientCriticalFlags
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W151StackCriticalWindows
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
noncomputable section

def Dominant {C : Block} (a : O) (r : Stack C) (z : O) : Prop :=
  IsEps a ∧ a∈r.bases ∧ a≤z ∧ chiExt (baseΩ a) z=1 ∧
    ∀ b∈r.bases, a < b → chiExt (baseΩ b) z=0

theorem chi_self {a : O} (ae : IsEps a) : chiExt (baseΩ a) a=1 := by
  rw [chiExt_of_ne (lt_infOp (.inr ae)).ne]
  simpa only [baseΩ_zero] using (chi_Omega0 (Ω := baseΩ a))

theorem eps_of_competitor {C : Block} {r : Stack C} (L : r.Legal) {a b : O}
    (ae : IsEps a) (m : b∈r.bases) (ab : a < b) : IsEps b :=
  (r.bases_E L b m).resolve_left (fun h => (one_lt_of_eps ae).not_ge (ab.le.trans h.le))

theorem equality_is_critical {C : Block} {r : Stack C} (L : r.Legal) {a : O}
    (H : Dominant a r r.base) : r.base=a := by
  refine ((r.bases_le L a H.2.1).lt_or_eq.resolve_left ?_).symm
  intro lt
  exact zero_ne_one ((H.2.2.2.2 _ r.base_mem lt).symm.trans
    (chi_self (eps_of_competitor L H.1 r.base_mem lt)))

theorem epsilon_dominant {C : Block} (s : State C) {a : O} (H : Dominant a s.stack s.x)
    (xe : IsEps s.x) (up : s.stack.base < s.x) :
    let y := s.enter.cap
    y ≠ 0 ∧ Dominant a s.enter (tEnd y) := by
  let y := s.enter.cap
  have W := epsilon_inherited_flags s xe up H.2.1 H.1
  have χ : chiExt (baseΩ a) (tEnd y)=1 := W.2.2.1.trans H.2.2.2.1
  have al : a ≤ tEnd y := base_le_of_chi ((chiExt_of_ne
    ((tEnd_le W.1).trans_lt W.2.1).ne).symm.trans χ)
  change y ≠ 0 ∧ Dominant a s.enter (tEnd y)
  refine ⟨W.1,H.1,List.mem_cons_of_mem _ H.2.1,al,χ,?_⟩
  intro b bM ab
  rcases List.mem_cons.1 bM with eq | bM
  · subst b
    exact W.2.2.2 H.2.2.2.1
  · have G := epsilon_inherited_flags s xe up bM (eps_of_competitor s.legal H.1 bM ab)
    exact G.2.2.1.trans (H.2.2.2.2 b bM ab)

theorem quotient_dominant {C : Block} (s : State C) {a : O} (H : Dominant a s.stack s.x)
    (xp : IsAddPrincipal s.x) (ne : ¬ IsEps s.x) (up : s.stack.base < s.x) :
    let y := log ω (s.x/s.stack.base)
    y ≠ 0 ∧ tEnd y < s.x ∧ Dominant a s.stack (tEnd y) := by
  let y := log ω (s.x/s.stack.base)
  have bp : IsAddPrincipal s.stack.base := by
    rcases s.stack.baseE s.legal with q | q
    · rw [q]; exact ⟨isPrincipal_add_one,one_ne_zero⟩
    · exact epsP₁₉ q
  have ins {b : O} (m : b∈s.stack.bases) : s.x < infOp b := by
    have bE := s.stack.bases_E s.legal b m
    have B : C.floor ≤ b := (mem_bases_iff.1 m).elim (fun eq => eq.ge)
      (fun m => (inner_ref_data s.legal b m).1.le)
    have X := s.inside.trans_eq (s.stack.shared_inf s.legal)
    have F := infOp_eq_of_mem_Ico C.floorE bE B ((s.stack.bases_le s.legal b m).trans_lt (up.trans X))
    exact X.trans_eq F.symm
  have W := quotient_flags H.1 bp xp ne up (ins H.2.1)
  have χ := W.2.2.trans H.2.2.2.1
  have al : a ≤ tEnd y := base_le_of_chi
    ((chiExt_of_ne (W.2.1.trans (ins H.2.1)).ne).symm.trans χ)
  refine ⟨W.1,W.2.1,H.1,H.2.1,al,χ,?_⟩
  intro b bM ab
  exact (quotient_flags (eps_of_competitor s.legal H.1 bM ab) bp xp ne up (ins bM)).2.2.trans
    (H.2.2.2.2 b bM ab)

theorem dominant_filter {C D : Block} (s : State C) (t : State D) {a : O}
    (H : Dominant a s.stack t.x) (below : t.x < infOp s.stack.base) (bt : t.stack.base ≤ t.x)
    (F : t.stack.fullRefs=s.stack.fullRefs.filter (fun b => decide (b ≤ t.x))) :
    Dominant a t.stack t.x := by
  have fa : C.floor ≤ a := (mem_bases_iff.1 H.2.1).elim (fun e => e.ge)
    (fun h => (inner_ref_data s.legal a h).1.le)
  have E := bases_filter s t (fa.trans H.2.2.1) below bt F
  exact ⟨H.1,(E a).2 ⟨H.2.1,H.2.2.1⟩,H.2.2.1,H.2.2.2.1,
    fun b bm ab => H.2.2.2.2 b ((E b).1 bm).1 ab⟩

#print axioms equality_is_critical
#print axioms epsilon_dominant
#print axioms quotient_dominant
#print axioms dominant_filter
end
end LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag

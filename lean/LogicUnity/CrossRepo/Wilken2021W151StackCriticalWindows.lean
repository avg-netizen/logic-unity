import LogicUnity.CrossRepo.Wilken2021W150QuotientCriticalFlags
namespace LogicUnity.CrossRepo.Wilken2021W151StackCriticalWindows
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa (segmentLambda)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (log_notzero)
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W147AlphaPlusWindowClosure
open LogicUnity.CrossRepo.Wilken2021W148LambdaWindowCommute
open LogicUnity.CrossRepo.Wilken2021W149LambdaCriticalFlags
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
noncomputable section

theorem ref_is_base {C : Block} {r : Stack C} {a : O} (h : a∈r.refs) : a∈r.bases := by
  induction r with
  | unit => simp [Stack.refs] at h
  | push p b ih =>
    rcases List.mem_append.1 h with hm | hm
    · exact List.mem_cons_of_mem _ (ih hm)
    · exact List.mem_cons.2 (.inl (List.mem_singleton.1 hm))

theorem base_is_ref {C : Block} {r : Stack C} {a : O} (h : a∈r.bases)
    (fa : C.floor < a) : a∈r.refs := by
  induction r with
  | unit =>
    have e : a=C.floor := by simpa [Stack.bases] using h
    exact (fa.ne' e).elim
  | push p b ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [Stack.refs]
    · exact List.mem_append.2 (.inl (ih h))

private theorem fresh_cap {C : Block} {a : O} (ae : IsEps a)
    (fa : C.floor < a) (ai : a < infOp C.floor) :
    lambdaOp (baseΩ C.floor) (baseΩ a) a < alphaPlus (baseΩ C.floor) a := by
  let L := baseLadder C.floorE
  let A := baseLadder (.inr ae)
  exact lambdaOp_lt_alphaPlus' L A (baseΩ_zero a) (evalTheta C.floorE (epsP₁₉ ae) fa.le ai)

theorem all_ancestral_windows {C : Block} {r : Stack C} (ok : r.Legal) :
    ∀ a∈r.refs, r.cap < alphaPlus (baseΩ C.floor) a := by
  induction r with
  | unit => simp [Stack.refs]
  | push p b ih =>
    have bl : p.base < b := ok.2.2.1
    have bi : b < infOp C.floor := ok.2.2.2.1.trans_eq (p.shared_inf ok.1)
    have fb : C.floor < b := (p.floor_le ok.1).trans_lt bl
    have be : IsEps b := ok.2.1
    have cf : (Stack.push p b).cap = lambdaOp (baseΩ C.floor) (baseΩ b) b := by
      cases p with
      | unit => rfl
      | push q c =>
        have cm : c ∈ (Stack.push q c).refs := by simp [Stack.refs]
        have cb : b < alphaPlus (baseΩ C.floor) c :=
          ok.2.2.2.2.2.trans_lt (ih ok.1 c cm)
        obtain ⟨fc,ci⟩ := inner_ref_data ok.1 c cm
        exact (lambda_window C.floorE ok.1.2.1 be fc ci bl cb).symm
    intro a h
    rcases List.mem_append.1 h with am | am
    · have ab : a < b := (p.bases_le ok.1 a (ref_is_base am)).trans_lt bl
      have aw := ok.2.2.2.2.2.trans_lt (ih ok.1 a am)
      obtain ⟨fa,ai⟩ := inner_ref_data ok.1 a am
      have ae : IsEps a := (p.bases_E ok.1 a (ref_is_base am)).resolve_left
        (fun one => fa.not_ge (one.symm ▸ (Stack.base_one_le (r := (Stack.unit : Stack C)) trivial)))
      rw [cf,lambda_window C.floorE ae be fa ai ab aw]
      exact (nested_epsilon_window C.floorE ae be fa ai ab aw).1
    · rw [List.mem_singleton] at am
      rw [am,cf]
      exact fresh_cap be fb bi

theorem epsilon_inherited_flags {C : Block} (s : State C) (xe : IsEps s.x)
    (up : s.stack.base < s.x) {a : O} (am : a∈s.stack.bases) (ae : IsEps a) :
    let y := s.enter.cap
    y ≠ 0 ∧ y < infOp a ∧
    chiExt (baseΩ a) (tEnd y) = chiExt (baseΩ a) s.x ∧
    (chiExt (baseΩ a) s.x = 1 → chiExt (baseΩ s.x) (tEnd y) = 0) := by
  change s.enter.cap ≠ 0 ∧ s.enter.cap < infOp a ∧
    chiExt (baseΩ a) (tEnd s.enter.cap) = chiExt (baseΩ a) s.x ∧
    (chiExt (baseΩ a) s.x = 1 → chiExt (baseΩ s.x) (tEnd s.enter.cap) = 0)
  have Q := mu_data s xe up
  rw [← Q.2.1]
  have bound {r : Stack C} (L : r.Legal) {b : O} (bm : b∈r.bases) : C.floor ≤ b := by
    induction r with
    | unit =>
      have e : b=C.floor := by simpa [Stack.bases] using bm
      exact e.ge
    | push p c ih =>
      rcases List.mem_cons.1 bm with rfl | m
      · exact (p.floor_le L.1).trans L.2.2.1.le
      · exact ih L.1 m
  have fa := bound s.legal am
  exact segment_flags ae xe fa ((s.stack.bases_le s.legal a am).trans_lt up)
    (s.inside.trans_eq (s.stack.shared_inf s.legal))
    (fun h => s.cap.trans_lt (all_ancestral_windows s.legal a (base_is_ref am h)))

#print axioms all_ancestral_windows
#print axioms epsilon_inherited_flags
end
end LogicUnity.CrossRepo.Wilken2021W151StackCriticalWindows

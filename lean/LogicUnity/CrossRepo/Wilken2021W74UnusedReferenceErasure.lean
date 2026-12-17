import LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit

namespace LogicUnity.CrossRepo.Wilken2021W74UnusedReferenceErasure
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth
open LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit

private theorem refs_le {r : Stack} (h : r.Legal) : ∀ t ∈ r.refs, t ≤ r.base := by
  induction r with
  | unit => simp [Stack.refs]
  | push r a ih =>
    intro t ht
    simp only [Stack.refs,List.mem_append,List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact (ih h.1 t ht).trans h.2.2.1.le
    · exact le_rfl

private theorem last_refs (r : Stack) : evalLast r.refs = r.base := by
  cases r <;> simp [evalLast,Stack.refs,Stack.base,List.getLast?_append]

private theorem takeWhile_append_false (x a : O) (h : ¬ a < x) (l : List O) :
    (l ++ [a]).takeWhile (fun b => decide (b < x)) = l.takeWhile (fun b => decide (b < x)) := by
  induction l with
  | nil => simp [h]
  | cons b t ih => by_cases e : b < x <;> simp [e,ih]

private theorem takeWhile_full (x : O) (l : List O) (h : ∀ b ∈ l, b < x) :
    l.takeWhile (fun b => decide (b < x)) = l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have e := h b (List.mem_cons_self ..)
    simp [e,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem cut_erase {r : Stack} (ok : r.Legal) {a x : O} (lt : x < a) (core : x < infOp 1) :
    kappaCut 0 0 (Stack.push r a).refs x = kappaCut 0 0 r.refs x := by
  have seg := upsilonSeg_eq_zero_iff.2 (core.trans_eq upsilon_one.symm)
  unfold kappaCut
  simp only [segPrefix,List.nil_append, Nat.cast_zero,add_zero,upsilon_zero,last_refs,Stack.base,
    lt.not_gt,false_and,if_false,seg]
  change (if 1 < x then (r.refs ++ [a]).takeWhile _ else []) =
    (if r.base < x ∧ r.refs ≠ [] then r.refs else if 1 < x then r.refs.takeWhile _ else [])
  rw [takeWhile_append_false x a lt.not_gt]
  split <;> rename_i q
  · split
    · rename_i fast
      exact takeWhile_full x r.refs (fun b hb => (refs_le ok b hb).trans_lt fast.1)
    · simp
  · have n : ¬(r.base < x ∧ r.refs ≠ []) := fun h => q ((r.base_one_le ok).trans_lt h.1)
    simp [n]

theorem principal_erase {s t : State} {a : O} (st : s.stack = .push t.stack a)
    (xt : s.x=t.x) (lt : s.x < a) (p : IsAddPrincipal s.x) :
    principalκ s = principalκ t := by
  obtain ⟨rs,x,hs,cs,bs⟩ := s
  obtain ⟨rt,y,ht,ct,bt⟩ := t
  change rs = .push rt a at st
  change x=y at xt
  subst rs
  subst y
  change x < a at lt
  change IsAddPrincipal x at p
  have core : x < infOp 1 := bt.trans_eq (rt.shared_inf ht)
  have eq := cut_erase ht lt core
  cases rt with
  | unit =>
    change localKappaPrincipal 0 0 (Stack.push .unit a).refs x = kappaPrincipal x
    have G := kappa_equals_segment_eval (m := 0) (l := 0) (Or.inl rfl) p
      (by simpa [upsilon_zero] using p.2.bot_lt)
      (by simpa [upsilon_one] using core.le)
    have E : kappaCut 0 0 Stack.unit.refs x = [] := by
      have seg := upsilonSeg_eq_zero_iff.2 (core.trans_eq upsilon_one.symm)
      simp [kappaCut,Stack.refs,segPrefix,seg]
    simp [localKappaPrincipal,eq,E,G,segPrefix]
  | push r b =>
    change localKappaPrincipal 0 0 (Stack.push (.push r b) a).refs x =
      localKappaPrincipal 0 0 (Stack.push r b).refs x
    simp only [localKappaPrincipal,eq]

private theorem parent_dst {s t : State} {a : O} (st : s.stack = .push t.stack a)
    (xt : s.x=t.x) (z : s.x ≠ 0) (lt : s.x < s.stack.base) :
    (parentCall s z lt).dst=t := by
  obtain ⟨rs,x,hs,cs,bs⟩ := s
  obtain ⟨rt,y,ht,ct,bt⟩ := t
  change rs = .push rt a at st
  change x=y at xt
  subst rs
  subst y
  rfl

theorem erase_above (x : O) : ∀ (s t : State) (a : O), s.x=x → t.x=x →
    s.stack = .push t.stack a → x < a → kappaDepth s = kappaDepth t := by
  induction x using WellFounded.induction Ordinal.lt_wf with
  | _ x ih =>
    intro s t a sx tx st xa
    have lt : s.x < a := sx ▸ xa
    have L : s.x < s.stack.base := by simpa [st,Stack.base] using lt
    have E : s.x=t.x := sx.trans tx.symm
    by_cases zx : x=0
    · rw [kappaDepth_unfold s,kappaDepth_unfold t,body,body]
      simp [selectPlan,sx,tx,zx]
    have sz : s.x≠0 := sx ▸ zx
    have tz : t.x≠0 := tx ▸ zx
    by_cases p : IsAddPrincipal x
    · have sp : IsAddPrincipal s.x := sx ▸ p
      have tp : IsAddPrincipal t.x := tx ▸ p
      have ke := principal_erase st E lt sp
      by_cases one : x=1
      · rw [kappaDepth_unfold s,kappaDepth_unfold t,body,body]
        have P : IsAddPrincipal (1:O) := ⟨isPrincipal_add_one,one_ne_zero⟩
        simp [selectPlan,sx,tx,one,P,ke]
      · have s1 : 1 < s.x := (one_le_iff_pos.2 (pos_iff_ne_zero.2 sz)).lt_of_ne
          (fun e => one (sx.symm.trans e.symm))
        rw [kappaDepth_parent s sp s1 L, parent_dst st E sz L,ke]
        cases h : kappaDepth t with
        | mk k d =>
          have first : (kappaDepth t).1 = principalκ t := by
            by_cases simple : t.x=1 ∨ t.x=t.stack.base
            · rw [kappaDepth_unfold t,body]
              simp [selectPlan,tz,tp,simple]
            · by_cases low : t.x < t.stack.base
              · rw [kappaDepth_unfold t,body]
                simp [selectPlan,tz,tp,simple,low]
              · have above : t.stack.base < t.x := (le_of_not_gt low).lt_of_ne
                  (fun e => simple (.inr e.symm))
                by_cases ep : IsEps t.x
                · rw [kappaDepth_epsilon t ep above]
                · rw [kappaDepth_log t tp above ep]
          simp [h] at first
          simp [first]
    · have sp : ¬IsAddPrincipal s.x := sx ▸ p
      have tp : ¬IsAddPrincipal t.x := tx ▸ p
      let S := chosenCut s sz sp
      let T := chosenCut t tz tp
      have ⟨ge,de⟩ : S.g=T.g ∧ S.d=T.d := cut_same_ordinal E sz sp tz tp
      have ⟨gl,dl⟩ : S.g<s.x ∧ S.d<s.x := intrinsic_children_lt s sz sp
      have g := ih S.g (gl.trans_eq sx) (s.cut S.g S.gle) (t.cut T.g T.gle) a
        rfl ge.symm st (gl.trans lt)
      have d := ih S.d (dl.trans_eq sx) (s.cut S.d S.dle) (t.cut T.d T.dle) a
        rfl de.symm st (dl.trans lt)
      rw [kappaDepth_sum s sz sp,kappaDepth_sum t tz tp]
      change ((kappaDepth (s.cut S.g S.gle)).total + (kappaDepth (s.cut S.d S.dle)).1,
        (kappaDepth (s.cut S.d S.dle)).2) = _
      rw [g,d]

end LogicUnity.CrossRepo.Wilken2021W74UnusedReferenceErasure

open LogicUnity.CrossRepo.Wilken2021W74UnusedReferenceErasure
#print axioms cut_erase
#print axioms principal_erase
#print axioms erase_above

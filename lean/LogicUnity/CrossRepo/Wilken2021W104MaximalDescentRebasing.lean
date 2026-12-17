import LogicUnity.CrossRepo.Wilken2021W103AllPrincipalFiniteTails
import LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock

namespace LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF hiding normalize
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut (intrinsic_additive_cut)
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock (mu_data)
noncomputable section

def termRank {C : Block} (s : State C) (x : O) : ℕ :=
  scopedLength (refScope s.stack.bases) s.stack.base x

theorem endpoint_length_le {C : Block} (s : State C) {x : O} (b : x ≤ s.x) (z : x≠0) :
    termRank s (tEnd x)  ≤  termRank s x ∧ (¬ IsAddPrincipal x → termRank s (tEnd x) < termRank s x) := by
  induction x using Ordinal.lt_wf.induction with
  | _ x ih =>
    by_cases p : IsAddPrincipal x
    · rw [tEnd_of_principal p.1 p.2]
      exact ⟨le_rfl,fun h => (h p).elim⟩
    · let t := s.cut x b
      let A := chosenCut t z p
      have lt : A.d < x := by
        obtain ⟨_,ed⟩ := intrinsic_additive_cut t z p
        change A.d=x-ω^log ω x at ed
        rw [ed]
        exact sub_omega0_opow_log_lt z
      have I := (ih A.d lt (A.dle.trans b) A.dpos.ne').1
      have D : termRank s A.d < termRank s x := A.d_smaller
      have eq : tEnd x=tEnd A.d := by
        have e : A.g+A.d=x := A.sum_eq
        rw [← e,tEnd_add _ A.dpos.ne']
      exact ⟨(eq ▸ I.trans_lt D).le,fun _ => eq ▸ I.trans_lt D⟩

private theorem bucket_above {S : List O} {x T : O} (h : ∀ a∈S,T ≤ a) (b : x < T) :
    bucket S x=floorBase x := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [bucket,if_neg (fun q => (b.trans_le (h a (by simp))).not_ge q.1)]
    exact ih (fun y hy => h y (by simp [hy]))

/-- Changing to the lower greedy floor does not change the actual
canonical code when every active reference is above the input. -/
theorem lower_floor_same_code {C : Block} (s : State C) {x : O} (low : x < C.floor) :
    scopedLength (refScope [floorBase x]) (floorBase x) x = termRank s x := by
  let T := C.floor
  let a := floorBase x
  let S := s.stack.bases
  have ae : IsE1 a := floorBase_IsE1 x
  by_cases z : x=0
  · subst x
    have h0 : Canon (refScope [floorBase 0]) (floorBase 0) (.hole 0) := .nil _
    have h1 : Canon (refScope S) s.stack.base (.hole 0) := .nil _
    exact (scopedLength_eq h0).trans (scopedLength_eq h1).symm
  have aT : a < T := (floorBase_le (pos_iff_ne_zero.2 z)).trans_lt low
  have access (r : Stack C) (ok : r.Legal) : ∀ b∈r.bases,T ≤ b := by
    induction r with
    | unit =>
      intro b hb
      have h : b=C.floor := by simpa [Stack.bases] using hb
      exact h.symm.le
    | push p a ih =>
      intro b hb
      simp only [Stack.bases,List.mem_cons] at hb
      rcases hb with rfl|q
      · exact (Stack.floor_le ok.1).trans ok.2.2.1.le
      · exact ih ok.1 _ q
  have high : ∀ b∈S,T ≤ b := access s.stack s.legal
  have tc : s.stack.base < ω₁ := s.stack.countable_base s.legal
  have ax : a < ω₁ := aT.trans C.small
  have xc : x < ω₁ := low.trans C.small
  have ap : ∀ t∈[a], IsE1 t := fun t ht => (List.mem_singleton.1 ht).symm ▸ ae
  obtain ⟨c,⟨H,e⟩,_⟩ := canonical_in_interval (reference_policy [a] ap) ae ax (floorBase_cover x)
  have R : Canon (refScope S) a c := by
    apply canon_repolicy_below (reference_policy [a] ap) le_rfl _ H
    intro t ta y
    by_cases yt : y < t
    · rw [refScope,if_pos yt,refScope,if_pos yt,
        bucket_above high ((yt.trans_le ta).trans aT),bucket,
        if_neg (fun p => (yt.trans_le ta).not_ge p.1)]
      rfl
    · rw [refScope,if_neg yt,refScope,if_neg yt]
  have K : Canon (refScope S) s.stack.base c := by
    apply recontextualize R (e.trans_lt xc)
    intro y pos le
    have yx : y ≤ x := le.trans_eq e
    have yT := yx.trans_lt low
    rw [refScope,if_pos (yT.trans_le (Stack.floor_le s.legal)),bucket_above high yT]
    by_cases ya : y < a
    · rw [refScope,if_pos ya,bucket_above high (ya.trans aT)]
    · rw [refScope,if_neg ya]
      exact greedy_floor_stable (le_of_not_gt ya) yx
  change scopedLength (refScope [a]) a x=scopedLength (refScope S) s.stack.base x
  calc
    _ = scopedLength (refScope [a]) a (val c) := congrArg _ e.symm
    _ = termLength c := scopedLength_eq H
    _ = scopedLength (refScope S) s.stack.base (val c) := (scopedLength_eq K).symm
    _ = _ := congrArg _ e

theorem lambda_cross_floor_descent {C : Block} (s : State C) (e : IsEps s.x)
    (up : s.stack.base < s.x)
    (below : tEnd (epsilonCall s e up).dst.x < C.floor) :
    let z := tEnd (epsilonCall s e up).dst.x
    scopedLength (refScope [floorBase z]) (floorBase z) z < termRank s s.x := by
  let t := (epsilonCall s e up).dst
  have E := epsilonCall_shape s e up
  have L := LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda.canonical_lambda_drop
    s.stack.base_mem (s.stack.bases_le s.legal) (s.stack.bases_E s.legal)
    e up s.inside ((s.inside.trans_eq (s.stack.shared_inf s.legal)).trans
      (infOp_lt_omega1 C.floorE C.small))
  have dec : termRank t t.x < termRank s s.x := by
    unfold termRank
    rw [show t.stack=s.enter from E.1,show t.x=lambdaOp (baseΩ s.stack.base) (baseΩ s.x) s.x from E.2]
    change scopedLength (refScope (s.x::s.stack.bases)) s.x _ < _
    omega
  have nz : t.x≠0 := ((epsP₁₉ e).2.bot_lt.trans_le
    (show s.x≤t.x from (mu_data s e up).2.2.2.1)).ne'
  dsimp only
  rw [lower_floor_same_code t below]
  exact ((endpoint_length_le t le_rfl nz).1).trans_lt dec

end
/-- A suffix of unused epsilon references may be removed in one pass. -/
inductive Prunes {C : Block} (x : O) : Stack C → Stack C → Prop where
  | keep (r : Stack C) : Prunes x r r
  | drop {a : O} {r t : Stack C} : x < a → Prunes x r t → Prunes x (.push r a) t

theorem prune_length {C : Block} {x : O} {r t : Stack C}
    (ok : r.Legal) (inside : x < infOp r.base) (h : Prunes x r t) :
    scopedLength (refScope r.bases) r.base x=scopedLength (refScope t.bases) t.base x := by
  induction h with
  | keep r => rfl
  | @drop a r t low step ih =>
    have domain : x < infOp r.base := low.trans ok.2.2.2.1
    have ac : a < ω₁ := (Stack.push r a).countable_base ok
    obtain ⟨c,⟨P,E⟩,_⟩ := canonical_in_interval (reference_policy r.bases (r.bases_E ok.1))
      (r.baseE ok.1) (r.countable_base ok.1) domain
    have L := promote_low_length r.base_mem (r.bases_le ok.1) (r.bases_E ok.1)
      ok.2.2.1 ok.2.2.2.1 ac P (E.symm ▸ low)
    rw [E] at L
    exact L.trans (ih ok.1 domain)

end LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
#print axioms endpoint_length_le
#print axioms lower_floor_same_code
#print axioms lambda_cross_floor_descent
#print axioms prune_length

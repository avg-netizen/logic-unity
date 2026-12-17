import LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence

namespace LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open Ordinal Order
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence

noncomputable section

/-- The largest named base at or below the parameter in its υ segment;
fall back to the segment base. -/
def bucket : List O → O → O
  | [],p => floorBase p
  | a::S,p => if a≤p ∧ floorBase a=floorBase p then max a (bucket S p) else bucket S p

def refScope (S : List O) (τ p : O) : O := if p<τ then bucket S p else τ

private theorem bucket_floor (S : List O) (p : O) : floorBase p≤bucket S p := by
  induction S with
  | nil => exact le_rfl
  | cons a S ih =>
    rw [bucket]
    split
    · exact ih.trans (le_max_right _ _)
    · exact ih

private theorem bucket_le {S : List O} {p x : O} (hf : floorBase p≤x)
    (hs : ∀ a∈S, a≤p → floorBase a=floorBase p → a≤x) : bucket S p≤x := by
  induction S with
  | nil => exact hf
  | cons a S ih =>
    have H := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    rw [bucket]
    split
    · rename_i h
      exact max_le (hs a (by simp) h.1 h.2) H
    · exact H

private theorem le_bucket {S : List O} {a p : O} (ha : a∈S) (hp : a≤p) (e : floorBase a=floorBase p) :
    a≤bucket S p := by
  induction S with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b S ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · rw [bucket,if_pos ⟨hp,e⟩]
      exact le_max_left _ _
    · have q := ih h
      rw [bucket]
      split
      · exact q.trans (le_max_right _ _)
      · exact q

private theorem bucket_mem {S : List O} {p : O} :
    bucket S p=floorBase p ∨ bucket S p∈S := by
  induction S with
  | nil => exact .inl rfl
  | cons a S ih =>
    rw [bucket]
    split
    · rcases le_total a (bucket S p) with h | h
      · rw [max_eq_right h]
        exact ih.imp id (List.mem_cons_of_mem _)
      · rw [max_eq_left h]
        exact .inr (by simp)
    · exact ih.imp id (List.mem_cons_of_mem _)

theorem refScope_stay (S : List O) {τ p : O} (h : τ≤p) : refScope S τ p=τ := if_neg h.not_gt

theorem bucket_admissible {S : List O} (hs : ∀ a∈S, IsE1 a) {p : O} (p0 : 0<p) :
    IsE1 (bucket S p) ∧ bucket S p≤p ∧ p < infOp (bucket S p) := by
  have hi : IsE1 (bucket S p) := (bucket_mem (S := S) (p := p)).elim
    (fun h => h.symm ▸ floorBase_IsE1 p) (fun h => hs _ h)
  have b := bucket_le (S := S) (floorBase_le p0) (fun _ _ h _ => h)
  let z := upsilonSeg p
  have eq : infOp (bucket S p)=upsilon (z.1+z.2+1) :=
    infOp_eq_upsilon_succ hi ((le_max_left _ _).trans (bucket_floor _ _))
      (b.trans_lt (upsilonSeg_spec p).2.2)
  exact ⟨hi,b,eq.symm ▸ (upsilonSeg_spec p).2.2⟩

private theorem bucket_stable {S : List O} {x p : O} (l : bucket S p≤x) (h : x≤p) :
    bucket S x=bucket S p := by
  have e := greedy_floor_stable ((bucket_floor _ _).trans l) h
  refine le_antisymm (bucket_le (e.symm ▸ bucket_floor S p) ?_) (bucket_le (e ▸ bucket_floor S x) ?_)
  · intro a ha ax he
    exact le_bucket ha (ax.trans h) (he.trans e)
  · intro a ha ap he
    exact le_bucket ha ((le_bucket ha ap he).trans l) (he.trans e.symm)

theorem reference_policy (S : List O) (hs : ∀ a∈S, IsE1 a) : ScopePolicy (refScope S) := by
  refine ⟨fun _ _ => refScope_stay S,?_,?_⟩
  · intro τ p p0 h
    rw [refScope,if_pos h]
    exact bucket_admissible hs p0
  · intro τ p x p0 hp x0 hx
    simp only [refScope,if_pos hp,if_pos (hx.trans_lt hp)]
    by_cases b : x<bucket S p
    · rw [if_pos b]
    · rw [if_neg b,bucket_stable (le_of_not_gt b) hx]

theorem refScope_append_inactive {S : List O} {a τ x : O} (h : a≥τ) :
    refScope (a::S) τ x=refScope S τ x := by
  by_cases xτ : x<τ
  · rw [refScope,if_pos xτ,refScope,if_pos xτ,bucket,if_neg (fun e => (xτ.trans_le h).not_ge e.1)]
  · rw [refScope,if_neg xτ,refScope,if_neg xτ]

private theorem floor_between {τ x : O} (l : τ≤x) (h : x < infOp τ) (ht : IsE1 τ) :
    floorBase x=floorBase τ := by
  let s := upsilonSeg τ
  have d := upsilonSeg_spec τ
  have u : x<upsilon (s.1+s.2+1) := by
    rw [←infOp_eq_upsilonSeg ht]; exact h
  have e := upsilonSeg_unique d.1 (d.2.1.trans l) u
  unfold floorBase
  rw [e]

/-- The old last reference is selected throughout the interval it formerly
controlled. Adding the new reference changes no selector below that root. -/
theorem promotion_policy {S : List O} {τ a x : O}
    (τs : τ∈S) (hs : ∀ t∈S,t≤τ) (ht : IsE1 τ)
    (_la : τ<a) (ua : a < infOp τ) (xx : x<a) :
    refScope (a::S) a x=refScope S τ x := by
  rw [refScope_append_inactive (S := S) (a := a) (τ := a) le_rfl]
  by_cases p : x<τ
  · rw [refScope,if_pos xx,refScope,if_pos p]
  · have f := floor_between (le_of_not_gt p) (xx.trans ua) ht
    rw [refScope,if_pos xx,refScope,if_neg p]
    apply le_antisymm
    · exact bucket_le (by rw [f]; exact floorBase_le (by
          rcases ht with e | e
          · rw [e]; exact zero_lt_one
          · exact zero_lt_one.trans (one_lt_of_eps e)))
        (fun t tm _ _ => hs t tm)
    · exact le_bucket τs (le_of_not_gt p) f.symm

/-- Changing a policy above a bound cannot change existing canonical parses:
all child scopes descend weakly, even when their argument values are large. -/
theorem canon_repolicy_below {old new : O → O → O} (S : ScopePolicy old)
    {T τ : O} (lo : τ≤T) (agree : ∀ t≤T, ∀ x, old t x=new t x)
    {c : Code} (h : Canon old τ c) : Canon new τ c := by
  induction h with
  | nil τ => exact .nil τ
  | @cons τ a r e ca d sa ha hr f ia ir =>
    have b : a.base≤τ := by
      rw [sa]
      split
      · by_cases l : a.value<τ
        · have p : 0<a.value := thetaLim_pos (baseLadder e) _ _
          exact (S.descend _ _ p l).2.1.trans l.le
        · rw [S.stay _ _ (le_of_not_gt l)]
      · exact le_rfl
    exact .cons e ca d (by simpa only [agree τ lo] using sa) (ia (b.trans lo)) (ir lo) f

/-- A low literal parameter transported by ι is the identical fully
resolved canonical term in the extended reference context. -/
theorem promote_low_parameter {S : List O} {τ a : O} {c : Code}
    (τs : τ∈S) (hs : ∀ t∈S,t≤τ) (bases : ∀ t∈S,IsE1 t)
    (la : τ<a) (ua : a < infOp τ) (ac : a<ω₁)
    (C : Canon (refScope S) τ c) (e : val c<a) :
    Canon (refScope (a::S)) a c := by
  have R := canon_repolicy_below (reference_policy S bases) (T := τ) le_rfl
    (fun t h x => (refScope_append_inactive (S := S) (a := a) (τ := t) (h.trans la.le)).symm) C
  refine recontextualize R (e.trans ac) ?_
  intro x x0 hx
  exact (promotion_policy τs hs (bases τ τs) la ua (hx.trans_lt e)).trans
    (refScope_append_inactive (S := S) (a := a) (τ := τ) la.le).symm

theorem promote_low_length {S : List O} {τ a : O} {c : Code}
    (τs : τ∈S) (hs : ∀ t∈S,t≤τ) (bases : ∀ t∈S,IsE1 t)
    (la : τ<a) (ua : a < infOp τ) (ac : a<ω₁)
    (C : Canon (refScope S) τ c) (e : val c<a) :
    scopedLength (refScope (a::S)) a (val c)=scopedLength (refScope S) τ (val c) := by
  rw [scopedLength_eq (promote_low_parameter τs hs bases la ua ac C e),scopedLength_eq C]


theorem bucket_exact (S : List O) (p : O) :
    IsGreatest { b | b=floorBase p ∨ (b∈S ∧ b≤p ∧ floorBase b=floorBase p) } (bucket S p) := by
  refine ⟨?_,?_⟩
  · induction S with
    | nil => exact .inl rfl
    | cons a S ih =>
      rw [bucket]
      by_cases h : a≤p ∧ floorBase a=floorBase p
      · rw [if_pos h]
        rcases le_total a (bucket S p) with l | l
        · rw [max_eq_right l]
          rcases ih with e | ⟨e,f,g⟩
          · exact .inl e
          · exact .inr ⟨List.mem_cons_of_mem _ e,f,g⟩
        · rw [max_eq_left l]
          exact .inr ⟨by simp,h⟩
      · rw [if_neg h]
        rcases ih with e | ⟨e,f,g⟩
        · exact .inl e
        · exact .inr ⟨List.mem_cons_of_mem _ e,f,g⟩
  · intro b
    rintro (rfl | ⟨m,h,e⟩)
    · exact bucket_floor S p
    · exact le_bucket m h e

end
end LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy

#print axioms LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.bucket_exact
#print axioms LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.bucket_admissible
#print axioms LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.reference_policy
#print axioms LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.promotion_policy
#print axioms LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.canon_repolicy_below
#print axioms LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.promote_low_parameter
#print axioms LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.promote_low_length

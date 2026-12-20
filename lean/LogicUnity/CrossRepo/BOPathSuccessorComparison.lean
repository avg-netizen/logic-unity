import LogicUnity.CrossRepo.BOPathSuccessorNames

/-!
# The same bounded path comparison works in the presence of deletion

An unconsumed prefix need only be weakly lower. Once the longer
cursor reaches its designated successor call there is an immediate
witness of strictness over every proper prefix.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


structure Ready (P : Pat) : Prop where
  valid : Valid P
  stable : Stable P
  ranked : Ranked P

theorem Ready.child (h : Ready P) (e : rawStep P i=some Q) : Ready Q := by
  obtain ⟨_,r⟩ := h.ranked
  obtain ⟨_,_,d⟩ := rank_below_call r ⟨_,e⟩
  exact ⟨raw_call_valid h.valid e,raw_stable h.valid h.stable ⟨_,e⟩,_,d⟩

theorem move_right (d : Nested P Q) (l : P.length < Q.length) (q : Ready Q)
    (e : rawStep Q i = some R) : Nested P R := by
  have f : P <+: Q.dropLast := List.prefix_of_prefix_length_le (d.prefix l.le)
    (List.dropLast_prefix Q) (by rw [List.length_dropLast];omega)
  exact .inl (f.trans (RawStablePrefixAccess.stable_step_prefix q.valid q.stable ⟨_,e⟩))

theorem before_nil (d : Nested P Q) (l : P.length<Q.length) (p : Ready P) (q : Ready Q)
    (r : Names P xs a) (t : Names Q [] b) : a<b := by
  obtain ⟨_,z⟩ := p.ranked
  have w := (DotConeDescent.strict_prefix_iff_paid q.valid q.stable z t.result.nil
    (d.prefix l.le) p.valid.base_len).mpr ⟨[],Q,rfl,fun e=>l.ne (congrArg List.length e),t.nil.1⟩
  exact (r.lt z).trans_le (Order.lt_succ_iff.mp w)

theorem after_step (t : Names P [] b) (r : Names P (i::xs) a) : a<b := by
  obtain ⟨Q,e,z⟩ := r.tail
  have y : i=0 ∧ P.dropLast=Q := by simpa [rawStep,t.nil.1] using e
  exact z.lt (y.2 ▸ t.nil.2)

theorem scan_iff (p : Ready P) (q : Ready Q) (d : Nested P Q)
    (r : Names P xs a) (t : Names Q ys b) (h : xs.length + ys.length ≤ k) :
    scan k P Q xs ys = true ↔ a < b := by
  induction k generalizing P Q xs ys with
  | zero =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs ys
    simp only [scan,decide_eq_true_eq]
    refine ⟨fun l => before_nil d l p q r t,fun l => ?_⟩
    rcases lt_trichotomy P.length Q.length with f|f|f
    · exact f
    · have e := d.equal f
      subst Q
      exact (l.ne (r.unique t)).elim
    · exact (l.asymm (before_nil d.symm f q p t r)).elim
  | succ k ih =>
    by_cases l : P.length < Q.length
    · rw [scan.eq_def]; dsimp only; rw [if_pos l]
      cases ys with
      | nil => exact iff_of_true rfl (before_nil d l p q r t)
      | cons j js =>
        obtain ⟨R,e,u⟩ := t.tail
        simpa [e] using ih p (q.child e) (move_right d l q e) r u (by simp at h;omega)
    rw [scan.eq_def]; dsimp only; rw [if_neg l]
    by_cases g : Q.length < P.length
    · rw [if_pos g]
      cases xs with
      | nil => exact iff_of_false (by simp) (before_nil d.symm g q p t r).not_gt
      | cons i is =>
        obtain ⟨R,e,u⟩ := r.tail
        simpa [e] using ih (p.child e) q (move_right d.symm g p e).symm u t (by simp at h;omega)
    rw [if_neg g]
    have eq := d.equal (by omega)
    subst Q
    cases xs with
    | nil => exact iff_of_false (by simp) (Order.lt_succ_iff.mp (t.lt r.result.nil)).not_gt
    | cons i is =>
      cases ys with
      | nil => exact iff_of_true (by simp [drops,t.nil.1]) (after_step t r)
      | cons j js =>
        obtain ⟨A,e,u⟩ := r.tail
        obtain ⟨B,f,v⟩ := t.tail
        simpa [e,f] using ih (p.child e) (p.child f) (siblings e f) u v (by simp at h;omega)

theorem earlier_iff (p : Ready P) (r : Names P xs a) (t : Names P ys b) :
    earlier P xs ys = true ↔ a < b :=
  scan_iff p p (.inl List.prefix_rfl) r t le_rfl

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.child
#print axioms LogicUnity.CrossRepo.BOPath.Successor.before_nil
#print axioms LogicUnity.CrossRepo.BOPath.Successor.after_step
#print axioms LogicUnity.CrossRepo.BOPath.Successor.scan_iff
#print axioms LogicUnity.CrossRepo.BOPath.Successor.earlier_iff

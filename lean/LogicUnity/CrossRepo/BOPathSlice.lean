import LogicUnity.CrossRepo.BOPathCompare

/-!
# From a higher endpoint to any lower one

As in comparison, advance the longer tape first. The moment the
higher address runs out, a prefix of its endpoint can follow a
suffix of the lower address. The prefix itself is reached by
repeated zero calls.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


theorem slice {P Q R U : Pat} {xs ys : List ℕ} (p : Root P) (q : Root Q) (d : Nested P Q)
    (wx : walk rawStep P xs = some R) (wy : walk rawStep Q ys = some U)
    (r : HasRankRaw R a) (t : HasRankRaw U b) (lt : b < a) :
    ∃ D zs, D <+: R ∧ Root D ∧ zs <:+ ys ∧ walk rawStep D zs = some U := by
  by_cases l : P.length < Q.length
  · cases ys with
    | nil =>
      have g := d.lt l p q (show Result P xs a from ⟨_,wx,r⟩)
        (Result.nil (P:=Q) (a:=b) ⟨_,wy,t⟩)
      exact (g.asymm lt).elim
    | cons j js =>
      obtain ⟨V,e,v⟩ := Option.bind_eq_some_iff.mp wy
      obtain ⟨D,zs,h,u,s,w⟩ := slice p (q.child e) (d.right l q e) wx v r t lt
      exact ⟨D,zs,h,u,s.trans (List.suffix_cons _ _),w⟩
  cases xs with
  | nil =>
    have e : P = R := Option.some.inj wx
    subst R
    exact ⟨Q,ys,d.symm.prefix (le_of_not_gt l),q,List.suffix_rfl,wy⟩
  | cons i is =>
    obtain ⟨V,e,v⟩ := Option.bind_eq_some_iff.mp wx
    by_cases g : Q.length < P.length
    · exact slice (p.child e) q (d.symm.right g p e).symm v wy r t lt
    have eq := d.equal (by omega)
    subst Q
    cases ys with
    | nil =>
      have h := Result.le ((Result.cons (i:=i) (a:=a) (xs:=is) ⟨_,v,r⟩ e))
        (Result.nil (P:=P) (a:=b) ⟨_,wy,t⟩)
      exact lt.not_ge h |>.elim
    | cons j js =>
      obtain ⟨A,f,z⟩ := Option.bind_eq_some_iff.mp wy
      obtain ⟨D,zs,h,u,s,w⟩ := slice (p.child e) (p.child f) (siblings e f) v z r t lt
      exact ⟨D,zs,h,u,s.trans (List.suffix_cons _ _),w⟩
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf; subst_vars; simp only [List.length_cons]; omega

theorem zero_step (p : Root P) (d : Root D) (f : D <+: P) (l : D.length < P.length) :
    ∃ R, rawStep P 0 = some R ∧ D <+: R := by
  have a : ∃ R, rawStep P 0 = some R := by
    obtain ⟨_,r⟩ := p.ranked
    obtain ⟨_,t⟩ := d.ranked
    have g := Nested.lt (.inl f) l d p (xs:=[]) ⟨D,rfl,t⟩ r
    cases r with
    | zero c => exact (not_lt_zero g).elim
    | del c _ | succ c _ => exact ⟨P.dropLast, by simp [rawStep,c]⟩
    | @trans _ A _ c e _ => exact ⟨A,by simp [rawStep,c,e]⟩
    | lim _ qs c e _ => exact ⟨qs 0,by simp [rawStep,c,e]⟩
  obtain ⟨R,e⟩ := a
  have h : D <+: P.dropLast := List.prefix_of_prefix_length_le f (List.dropLast_prefix P)
    (by rw [List.length_dropLast];omega)
  exact ⟨R,e,h.trans (RawStablePrefixAccess.stable_step_prefix p.valid p.stable ⟨_,e⟩)⟩

theorem to_prefix (p : Root P) (d : Root D) (f : D <+: P) :
    ∃ n, walk rawStep P (List.replicate n 0) = some D := by
  obtain ⟨_,r⟩ := p.ranked
  have acc := raw_calls_accessible r
  clear r
  induction acc with
  | intro P _ ih =>
    rcases f.length_le.eq_or_lt with eq|l
    · exact ⟨0,by simp [walk,f.eq_of_length_le eq.ge]⟩
    obtain ⟨R,e,u⟩ := zero_step p d f l
    obtain ⟨n,g⟩ := ih R ⟨_,e⟩ (p.child e) u
    exact ⟨n+1,by simp [List.replicate_succ,walk,e,g]⟩

theorem via_zeros (p : Root P) (wx : walk rawStep P xs = some R)
    (wy : walk rawStep P ys = some U)
    (r : HasRankRaw R a) (t : HasRankRaw U b) (lt : b < a) :
    ∃ n k, k ≤ ys.length ∧ walk rawStep R (List.replicate n 0 ++ ys.drop k) = some U := by
  obtain ⟨D,zs,f,d,⟨is,rfl⟩,w⟩ := slice p p (.inl List.prefix_rfl) wx wy r t lt
  have h := p.reached (ConeDownJointStack.walk_iff.mp ⟨_,wx⟩)
  obtain ⟨n,g⟩ := to_prefix h d f
  exact ⟨n,is.length,by simp,by simp [walk_append,g,w]⟩


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.slice
#print axioms LogicUnity.CrossRepo.BOPath.zero_step
#print axioms LogicUnity.CrossRepo.BOPath.to_prefix
#print axioms LogicUnity.CrossRepo.BOPath.via_zeros


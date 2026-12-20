import LogicUnity.CrossRepo.BOPathLive

/-!
# Comparison of arbitrary live addresses on the BO cone

The two cursors are literal tapes, always comparable by prefix.
Advance the longer cursor. It preserves the entire shorter tape as
a prefix. At equal lengths the tapes are identical, and any two
of their children are again comparable by prefix.

No computation of ordinal names and no unbounded search occurs here.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

def Nested (P Q : Pat) := P <+: Q ∨ Q <+: P

theorem Nested.symm (d : Nested P Q) : Nested Q P := Or.symm d

theorem Nested.prefix (d : Nested P Q) (l : P.length ≤ Q.length) : P <+: Q := by
  rcases d with f|f
  · exact f
  · rw [f.eq_of_length_le l]

theorem Nested.equal (d : Nested P Q) (l : P.length = Q.length) : P = Q :=
  (d.prefix l.le).eq_of_length_le l.ge

theorem Nested.right (d : Nested P Q) (l : P.length < Q.length) (q : Root Q)
    (e : rawStep Q i = some R) : Nested P R := by
  have f : P <+: Q.dropLast := List.prefix_of_prefix_length_le (d.prefix l.le)
    (List.dropLast_prefix Q) (by rw [List.length_dropLast];omega)
  exact .inl (f.trans (RawStablePrefixAccess.stable_step_prefix q.valid q.stable ⟨_,e⟩))

theorem Nested.lt (d : Nested P Q) (l : P.length < Q.length) (p : Root P) (q : Root Q)
    (r : Result P xs a) (t : HasRankRaw Q b) : a < b := by
  obtain ⟨u,h⟩ := p.ranked
  have k := prefix_gap q.valid q.stable q.free t h (d.prefix l.le) p.valid.base_len l
  exact (r.le h).trans_lt ((lt_add_one _).trans_le k)

theorem siblings (e : rawStep P i = some Q) (f : rawStep P m = some R) : Nested Q R := by
  cases tag : Raw.case P with
  | zero => simp [rawStep,tag] at e
  | limit =>
    have a : E P (i+1) = some Q := by simpa [rawStep,tag] using e
    have b : E P (m+1) = some R := by simpa [rawStep,tag] using f
    exact (le_total (i+1) (m+1)).imp
      (fun l => DotConeDescent.E_prefix_at l a b) (fun l => DotConeDescent.E_prefix_at l b a)
  | del | successor | M =>
    have h : i = m := by
      by_cases u : i=0 <;> by_cases v : m=0 <;> simp_all [rawStep]
    subst m
    rw [Option.some.inj (e.symm.trans f)]
    exact .inl List.prefix_rfl

def scan : ℕ → Pat → Pat → List ℕ → List ℕ → Bool
  | 0,P,Q,_,_ => decide (P.length < Q.length)
  | k+1,P,Q,xs,ys =>
    if P.length < Q.length then
      match ys with
      | [] => true
      | j::js => scan k P ((rawStep Q j).getD Q) xs js
    else if Q.length < P.length then
      match xs with
      | [] => false
      | i::is => scan k ((rawStep P i).getD P) Q is ys
    else
      match xs,ys with
      | [],_ => false
      | _,[] => drops P xs
      | i::is,j::js => scan k ((rawStep P i).getD P) ((rawStep Q j).getD Q) is js

theorem scan_iff (p : Root P) (q : Root Q) (d : Nested P Q)
    (r : Result P xs a) (t : Result Q ys b) (h : xs.length + ys.length ≤ k) :
    scan k P Q xs ys = true ↔ a < b := by
  induction k generalizing P Q xs ys with
  | zero =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs ys
    simp only [scan,decide_eq_true_eq]
    refine ⟨fun l => d.lt l p q r t.nil,fun l => ?_⟩
    rcases lt_trichotomy P.length Q.length with f|f|f
    · exact f
    · have e := d.equal f
      subst Q
      exact (l.ne (r.unique t)).elim
    · exact (l.asymm (d.symm.lt f q p t r.nil)).elim
  | succ k ih =>
    by_cases l : P.length < Q.length
    · rw [scan.eq_def]; dsimp only; rw [if_pos l]
      cases ys with
      | nil => exact iff_of_true rfl (d.lt l p q r t.nil)
      | cons j js =>
        obtain ⟨R,e,u⟩ := t.tail
        simpa [e] using ih p (q.child e) (d.right l q e) r u (by simp at h;omega)
    rw [scan.eq_def]; dsimp only; rw [if_neg l]
    by_cases g : Q.length < P.length
    · rw [if_pos g]
      cases xs with
      | nil => exact iff_of_false (by simp) (d.symm.lt g q p t r.nil).not_gt
      | cons i is =>
        obtain ⟨R,e,u⟩ := r.tail
        simpa [e] using ih (p.child e) q (d.symm.right g p e).symm u t (by simp at h;omega)
    rw [if_neg g]
    have eq := d.equal (by omega)
    subst Q
    cases xs with
    | nil => exact iff_of_false (by simp) (t.le r.nil).not_gt
    | cons i is =>
      cases ys with
      | nil => exact drops_iff p t.nil r
      | cons j js =>
        obtain ⟨A,e,u⟩ := r.tail
        obtain ⟨B,f,v⟩ := t.tail
        simpa [e,f] using ih (p.child e) (p.child f) (siblings e f) u v (by simp at h;omega)

def earlier (P : Pat) (xs ys : List ℕ) : Bool := scan (xs.length + ys.length) P P xs ys

theorem earlier_iff (p : Root P) (r : Result P xs a) (t : Result P ys b) :
    earlier P xs ys = true ↔ a < b :=
  scan_iff p p (.inl List.prefix_rfl) r t le_rfl

theorem bo_compare (r : Result Named.bo xs a) (t : Result Named.bo ys b) :
    earlier Named.bo xs ys = true ↔ a < b := earlier_iff bo r t


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.siblings
#print axioms LogicUnity.CrossRepo.BOPath.scan_iff
#print axioms LogicUnity.CrossRepo.BOPath.earlier_iff
#print axioms LogicUnity.CrossRepo.BOPath.bo_compare


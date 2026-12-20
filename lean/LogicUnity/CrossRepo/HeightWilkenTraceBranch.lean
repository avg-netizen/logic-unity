import LogicUnity.CrossRepo.HeightWilkenTraceFocusCopy

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# Local rules for assembling the marked path

A branch chooses the root or a child. Choosing the root uses a
vacant child path with marked ordinal zero. Choosing a later sibling
adds the whole current subtree to the complete prefix instead.
-/

def vacant (q : TailCode Trace) : Descriptor Trace := ((.nil,q),[])
def branch (j : ℕ) (p : Descriptor Trace) (q : TailCode Trace) : Descriptor Trace :=
  ((.nil,q),(j,p.1)::p.2)

def sibling (j : ℕ) (t : Trace) (p : Descriptor Trace) : Descriptor Trace :=
  ((.cons j t p.1.1,p.1.2),p.2)

variable {p : Descriptor Trace} {q : TailCode Trace}

theorem TailRun.weaken (h : TailRun R A i q u y) (l : v ≤ u) :
    TailRun R A i q v y := by
  obtain ⟨e,t,r⟩ := h
  exact ⟨e,t.weaken l,r⟩

theorem good_branch (ji : j ≤ i) (hj : j < N)
    (s : GoodSide N (j+1) p.1) (f : GoodPath N (j+1) p.2)
    (e : p.2 = [] → p.1.1 = .nil) (r : GoodTail N i q) :
    GoodMark N i (branch j p q) :=
  ⟨⟨trivial,r⟩,⟨ji,hj,s,f,e⟩,List.cons_ne_nil _ _⟩

theorem good_root (ji : j ≤ i) (hj : j < N)
    {b : TailCode Trace} (t : GoodTail N (j+1) b) (r : GoodTail N i q) :
    GoodMark N i (branch j (vacant b) q) :=
  good_branch ji hj ⟨trivial,t⟩ trivial (fun _ => rfl) r

theorem GoodMark.branch (ji : j ≤ i) (hj : j < N)
    (v : GoodMark N (j+1) p) (r : GoodTail N i q) :
    GoodMark N i (HeightWilkenTrace.branch j p q) :=
  good_branch ji hj v.1 v.2.1 (fun h => (v.2.2 h).elim) r

theorem GoodMark.sibling (ji : j ≤ i) (hj : j < N)
    (t' : Legal N (j+1) t) (v : GoodMark N i p) :
    GoodMark N i (HeightWilkenTrace.sibling j t p) :=
  ⟨⟨⟨ji,hj,t',v.1.1⟩,v.1.2⟩,v.2⟩

theorem marked_vacant :
    Marked R A i (vacant q) u y x ↔ TailRun R A i q u y ∧ x = 0 := by
  constructor
  · rintro ⟨_,_,l,z,r⟩
    cases z with
    | nil w => exact ⟨r.weaken (l.le.trans w),rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨u,u,.nil le_rfl,.nil le_rfl,r⟩

theorem marked_branch :
    Marked R A i (branch j p q) u y x ↔
      ∃ c d z, j ≤ i ∧ u < c ∧ Links R A j c ∧
        Marked R (install A j c) (j+1) p c d z ∧
        R 1 c d ∧ TailRun R A i q d y ∧ x = max c z := by
  constructor
  · rintro ⟨_,_,l,z,r⟩
    cases z with
    | cons ji h k t f a row dy =>
      exact ⟨_,_,_,ji,l.le.trans_lt h,k,⟨_,_,t,f,a⟩,row,r.weaken dy,rfl⟩
  · rintro ⟨c,d,z,ji,h,k,⟨e,w,t,f,a⟩,row,r,rfl⟩
    exact ⟨u,d,.nil le_rfl,.cons ji h k t f a row le_rfl,r⟩

theorem marked_sibling :
    Marked R A i (sibling j t p) u y x ↔
      ∃ c d, j ≤ i ∧ u < c ∧ Links R A j c ∧
        Play R (install A j c) (j+1) t c d ∧
        R 1 c d ∧ Marked R A i p d y x := by
  constructor
  · rintro ⟨_,_,l,z,r⟩
    cases l with
    | cons ji h k a row b =>
      exact ⟨_,_,ji,h,k,a,row,_,_,b,z,r⟩
  · rintro ⟨c,d,ji,h,k,a,row,⟨e,w,b,z,r⟩⟩
    exact ⟨e,w,.cons ji h k a row b,z,r⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.good_root
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.GoodMark.branch
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.GoodMark.sibling
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.marked_vacant
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.marked_branch
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.marked_sibling


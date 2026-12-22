import LogicUnity.CrossRepo.PointerCoverParseTape

/-!
# Decidable partial comparison and well-foundedness on raw tapes
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
variable {s v : Events} {e : Event} {kids : Fin d → Mixed} {xs : List ℕ}
variable {B D : Pat} {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}

/-- No source diagrams, truth predicates or rank witnesses are inputs. -/
def compareTapes (B D U V : Pat) : Option Ordering := do
  let p ← decode B U
  let q ← decode D V
  pure (p.cmp q)

theorem compare_iff : compareTapes B D U V = some r ↔
    ∃ p q, decode B U = some p ∧ decode D V = some q ∧ p.cmp q = r := by
  cases a : decode B U <;> cases b : decode D V <;> simp [compareTapes,a,b]

theorem compare_domain (g : Product.Segment T) (k : Product.Segment S) :
    (compareTapes (T 5) (S 5) U V).isSome = true ↔ InLanguage T U ∧ InLanguage S V := by
  rw [← decode_spec g,← decode_spec k,compareTapes]
  cases decode (T 5) U <;> cases decode (S 5) V <;> simp

theorem compare_correct (g : Jumps T F) (k : Jumps S F)
    (h : compareTapes (T 5) (S 5) U V = some r) :
    Valid U ∧ Valid V ∧ ∃ x y : K, HasRankRaw U x ∧ HasRankRaw V y ∧ r.Compares x y := by
  obtain ⟨p,q,a,b,rfl⟩ := compare_iff.mp h
  obtain ⟨i,j⟩ := literal g a
  obtain ⟨l,m⟩ := literal k b
  exact ⟨i,l,_,_,j,m,cmp_spec g p q⟩

theorem compare_spec (g : Jumps T F) (k : Jumps S F)
    (h : compareTapes (T 5) (S 5) U V = some r)
    (a : HasRankRaw U x) (b : HasRankRaw V y) : r.Compares x y := by
  obtain ⟨p,q,u,v,rfl⟩ := compare_iff.mp h
  rw [← unique g u a,← unique k v b]
  exact cmp_spec g p q

theorem compare_recovery (g : Jumps T F) (k : Jumps S F) (a : p.legal) (b : q.legal) :
    compareTapes (T 5) (S 5) (p.tape T) (q.tape S) = some (p.cmp q) := by
  obtain ⟨p',u⟩ := Option.isSome_iff_exists.mp (accepted g.toSegment a)
  obtain ⟨q',v⟩ := Option.isSome_iff_exists.mp (accepted k.toSegment b)
  refine compare_iff.mpr ⟨p',q',u,v,?_⟩
  have e := unique g u (Mixed.literal g p a).2
  have f := unique k v (Mixed.literal k q b).2
  cases t : p.cmp q
  · rw [cmp_lt_iff g,e,f]; exact (cmp_lt_iff g _ _).mp t
  · rw [cmp_eq_iff g,e,f]; exact (cmp_eq_iff g _ _).mp t
  · rw [cmp_gt_iff g,e,f]; exact (cmp_gt_iff g _ _).mp t

/-- The strict relation is well-founded even if the two supplied blocks
are unrelated. Its raw rank interpretation uses the supported-base
hypotheses of compare_spec. -/
theorem compare_wf :
    WellFounded (fun a b : Pat × Pat => compareTapes a.1 b.1 a.2 b.2 = some .lt) := by
  let f := fun a : Pat × Pat => (decode a.1 a.2).getD .seed
  apply Subrelation.wf _ (InvImage.wf f Mixed.exactLt_wf)
  intro a b h
  obtain ⟨p,q,u,v,w⟩ := compare_iff.mp h
  change (f a).exactLt (f b) = true
  simp [f,u,v,Mixed.exactLt,w]

def compareQi := compareTapes (epsStep 5) (epsStep 5)

theorem compareQi_recovery (a : p.legal) (b : q.legal) :
    compareQi (p.tape epsStep) (q.tape epsStep) = some (p.cmp q) :=
  compare_recovery epsilon_jump epsilon_jump a b

#print axioms compare_domain
#print axioms compare_correct
#print axioms compare_spec
#print axioms compare_recovery
#print axioms compare_wf
#print axioms compareQi_recovery

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

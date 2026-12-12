import LogicUnity.Lanes.AstraA8.FlatExit

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved
open RawPairWords (Word L names ren att blocks Clear)
namespace Flat
variable {h b i p q n k : ℕ} {U : Pat} {w v : Word} {l : L}

variable {x z : Config}

def batchWord (h b k : ℕ) := L.ptr h :: List.replicate k (.pair h b)

theorem batch_write (h b k : ℕ) :
    write (b+1) (List.replicate k (.pair h b))=batch h b [] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_add,plus,ih,batch]
    simp [write,emit,cell,rows]

theorem initial (f : OK x) (e : x.w=[]) (k : ℕ) :
    let w := batchWord x.h x.b (count k+1)
    Stage x.U x.h x.b w ∧ Acc RawPairWords.StepR (padded x.b w) ∧
    showWord x.U x.b w=releaseAt x k := by
  intro w
  have eq : showWord x.U x.b w=releaseAt x k := by
    simp [showWord,w,batchWord,write,emit,batch_write,releaseAt,Frames.run]
  have u := (releases f e).post f.v f.s k
  rw [←eq] at u
  have a := f.pos
  have b := f.lt
  refine ⟨⟨a,b,f.atU,?_,⟨_,rfl⟩,u.1,u.2⟩,RawPairWords.good_accessible _ ?_,eq⟩
  · intro l m
    rcases List.mem_cons.mp m with rfl|m
    · simp [names]
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
    simp [names]
  intro l m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
    trivial
  rcases List.mem_cons.mp m with rfl|m
  · exact a.le
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
  exact ⟨a.le,b⟩

def reopen (U : Pat) (h b : ℕ) (v : Word) (m : ℕ) :=
  let Z := showWord U b v
  Z.take (h-1)++RawTransientClosure.copies h (Z.drop (h-1)) (2^(m+1))

theorem reopen_branch (g : Stage U h b (v++[.ptr h])) :
    Branch (showWord U b (v++[.ptr h])) (reopen U h b v) := by
  apply limit_branch
  intro m
  have a := g.valid
  rw [Flat.snoc] at a ⊢
  exact (node_run g.lo.le a m).2

theorem old_interval (g : Stage U h b (v++[.ptr h])) :
    (showWord U b v).drop (h-1)=U.drop (h-1)++write b v ∧
    0<(U.drop (h-1)).length := by
  have a := g.addr
  have c := g.lt
  have := g.lo
  exact ⟨List.drop_append_of_le_length (by omega),by rw [List.length_drop];omega⟩

def across (x : Config) (v : Word) (g : Stage x.U x.h x.b (v++[.ptr x.h])) : Program :=
  ⟨ℕ,⟨fun _=>True,fun _=>control x.w⟩,reopen x.U x.h x.b v,
    fun i _ _=>((reopen_branch g).post g.valid g.stable i).1⟩

/-- The next operator accepts the whole family, including the two
returned triples. It stops when the limit reaches into the old U. -/
def continueAt (x : Config) (f : OK x) (e : x.w=[]) : Job where
  run := openedRoot x f e
  ask := fun a=>∃ k v, ∃ g : ExitAt x.U x.h x.b (releaseAt x k) v, a=across x v g.1
  cover := by
    intro paid k _ ax
    by_contra no
    obtain ⟨s,a,eq⟩ := Flat.initial f e k
    change ¬Ranked (releaseAt x k) at no
    rw [←eq] at no
    obtain ⟨v,g,n⟩ := exit s a no
    rw [eq] at g
    exact n ((reopen_branch g.1).iff_rank.mpr fun m=>paid _ ⟨k,v,g,rfl⟩ m trivial ax)
  bound := by
    rintro _ _ ⟨k,v,g,rfl⟩
    refine ⟨_,⟨k,trivial,control_rank f,rfl⟩,?_⟩
    rintro _ ⟨m,_,_,rfl⟩
    exact prepend ((reopen_branch g.1).call m) g.2

theorem linked (t : Second z) (m : ℕ) :
    ∃ y, Request (interpret (ResumeAt y)) boundaryJob ∧
      ∃ f : OK (bare z m), Request (continueAt (bare z m) f rfl) (interpret (ResumeAt y)) := by
  obtain ⟨y,_,a,b,ask,out⟩ := spill_request t m
  have f := (at_ptr t.ok (by obtain ⟨_,_,_,_,eq⟩ := t;exact eq)).2 m
  refine ⟨y,a,f,b,ask,fun P=>(out P).trans ?_⟩
  exact ⟨fun ⟨k,h⟩=>⟨k,trivial,control_rank f,h⟩,fun ⟨k,_,_,h⟩=>⟨k,h⟩⟩

def AcrossTest := ∀ z, Second z → ∀ m k v,
    let x := bare z m
    ExitAt x.U x.h x.b (spill z m k) v → ∀ n, Ranked (reopen x.U x.h x.b v n)

theorem across_iff : FourTest ↔ AcrossTest := by
  rw [spill_test]
  constructor
  · intro a z t m k v x g n
    have f := (at_ptr t.ok (by obtain ⟨_,_,_,_,eq⟩ := t;exact eq)).2 m
    have b := ((releases f rfl).post f.v f.s k).1
    have r := (ranked_iff_acc b).mp (a z t m k)
    have u := reopen_branch g.1
    apply (ranked_iff_acc (u.post g.1.valid g.1.stable n).1).mpr
    exact acc_transGen_iff.mp ((acc_transGen_iff.mpr r).inv (prepend (u.call n) g.2))
  intro a z t m k
  have f := (at_ptr t.ok (by obtain ⟨_,_,_,_,eq⟩ := t;exact eq)).2 m
  have pass : Pass (continueAt (bare z m) f rfl).run := by
    apply Job.cover
    rintro _ ⟨j,v,g,rfl⟩ n _ _
    exact a z t m j v g n
  exact pass k trivial (control_rank f)

#print axioms initial
#print axioms linked
#print axioms across_iff
end Flat
end LogicUnity.Lanes.AstraA8.Joint

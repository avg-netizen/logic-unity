import LogicUnity.Lanes.AstraA8.FixedSampling

/-! Exact alternative with separated contexts and stable signatures.
The moving-address test fixes the same exceptional name throughout. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open RawRelativeClosure
variable {x y : Checked} {w : ℕ → Checked}

theorem Checked.out_len (x : Checked) : x.output.length=x.op.K.length+x.arg.length := by
  simp [Checked.output,Op.out]

theorem Checked.outside (b : ¬Acc Growth x) (y : Checked) : ¬Under y.op.K x.output := by
  intro h
  have d : Below y.op.K x.output := by
    generalize x.output=U at h ⊢
    induction h with
    | self => exact .self
    | pre _ p t ih => exact .pre ih p t
    | step _ e ih => exact .step ih e
  have k := six_closed.pre y.six (List.prefix_append ..) y.test.right
  exact Checked.bad_output b (below_rank k.1 k.2.1 y.test.start d).2.2.1

theorem fixed_outside (h : ∀ n, FixedCut (w (n+1)) (w n)) (i : ℕ) (y : Checked) :
    ¬Under y.op.K (w i).output := by
  apply Checked.outside
  exact not_acc_iff_exists_descending_chain.mpr
    ⟨fun j=>w (i+j),rfl,fun j=>(h (i+j)).1⟩

theorem fixed_sample (h : ∀ n, FixedCut (w (n+1)) (w n)) :
    ∃ v : ℕ → Checked, (∀ n, ∃ k, v n=w k) ∧ (∀ n, Spaced (v (n+1)) (v n)) ∧
      (∀ i, i≤(v 0).op.H.length →
        Sampled (fun n=>(v n).op.f i) (fun n=>(v n).output.length)) := by
  obtain ⟨m,p⟩ := fixed_stable h
  let u := fun n=>w (m+n)
  have hu (n) : FixedCut (u (n+1)) (u n) := h (m+n)
  let f : ℕ → ℕ → ℕ := fun i n=>if i=0 then (u n).op.K.length else (u n).op.f (i-1)
  obtain ⟨g,l,d⟩ := sample_many f (fun n=>(u n).output.length) ((u 0).op.H.length+2)
  refine ⟨u ∘ g,fun i=>⟨m+g i,rfl⟩,?_,?_⟩
  · have grow : ∀ i j, i<j → (u (g i)).output.length < (u (g j)).op.K.length := by
      rcases d 0 (by omega) with same|go
      · obtain ⟨n,lt⟩ := fixed_unbounded hu (u (g 0)).op.K.length
        have e : (u (g 0)).op.K.length=(u (g (n+1))).op.K.length := same 0 (n+1)
        have k := (fixed_chain hu (show n<g (n+1) from
          Nat.lt_of_succ_le (l.id_le _))).1.2.2.2.1.length_le
        omega
      exact go
    intro n
    exact ⟨fixed_chain hu (l (Nat.lt_succ_self n)),
      (p (m+g n) (by omega)).trans (p (m+g (n+1)) (by omega)).symm,
      grow n (n+1) (by omega),fixed_outside hu _ _⟩
  intro i le
  change i≤(u (g 0)).op.H.length at le
  rw [fixed_head hu] at le
  exact d (i+1) (by omega)

theorem spaced_choice (h : ∀ n, Spaced (w (n+1)) (w n))
    (s : ∀ i, i≤(w 0).op.H.length →
      Sampled (fun n=>(w n).op.f i) (fun n=>(w n).output.length)) :
    (∀ n, Stationary (w (n+1)) (w n)) ∨
    ∃ i, ∀ n, MovingName i (w (n+2)) (w (n+1)) := by
  have e (n) := (h n).1
  by_cases all : ∀ i, i≤(w 0).op.H.length → ∀ n m,(w n).op.f i=(w m).op.f i
  · left
    exact fun n=>⟨h n,fun i le=>all i (by rwa [fixed_head e n] at le) _ _⟩
  push Not at all
  obtain ⟨i,li,n,m,ne⟩ := all
  have drift := (s i li).resolve_left (fun c=>ne (c n m))
  have active (k) : (w (k+1)).op.H.length+1<(w (k+1)).op.f i := by
    have lt : (w k).output.length<(w (k+1)).op.f i := drift k (k+1) (by omega)
    have a := (e k).1.2.1.length_le
    rw [Checked.input,List.length_append] at a
    have pos : 0<(w k).arg.length := by
      obtain ⟨t,mt,_⟩ := (e k).2.1.1
      exact List.length_pos_of_mem mt
    rw [Checked.out_len] at lt
    rw [←(e k).2.2.2.1]
    omega
  right
  refine ⟨i,fun k=>⟨h (k+1),by rwa [fixed_head e],active k,
    drift _ _ (Nat.lt_succ_self _),?_⟩⟩
  intro j lj neq
  rw [fixed_head e] at lj
  rcases s j lj with c|d
  · exact c _ _
  have high : (w 1).op.H.length+1<(w 1).op.f j := by
    have lt : (w 0).output.length<(w 1).op.f j := d 0 1 (by decide)
    have a := (e 0).1.2.1.length_le
    rw [Checked.input,List.length_append] at a
    obtain ⟨t,mt,_⟩ := (e 0).2.1.1
    have pos := List.length_pos_of_mem mt
    rw [Checked.out_len] at lt
    rw [fixed_head e 1];omega
  exact (neq ((e 0).1.singleLate j i (by rwa [fixed_head e 1])
    (by rwa [fixed_head e 1]) high (active 0))).elim

theorem fixed_iff :
    WellFounded FixedCut ↔ WellFounded Stationary ∧ ∀ i, WellFounded (MovingName i) := by
  refine ⟨fun w=>⟨w.mono fun _ _ h=>h.1.1,fun _=>w.mono fun _ _ h=>h.1.1⟩,?_⟩
  rintro ⟨a,b⟩
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨w,h⟩
  obtain ⟨v,_,g,s⟩ := fixed_sample h
  rcases spaced_choice g s with e|⟨i,e⟩
  · exact (wellFounded_iff_isEmpty_descending_chain.mp a).false ⟨v,e⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp (b i)).false ⟨fun n=>v (n+1),e⟩

def Remote (y x : Checked) :=
  FreshCut y x ∧ x.output.length<y.op.H.length ∧ ¬Under y.op.K x.output

theorem separated_iff : LateClosure Six ↔ WellFounded Stationary ∧
    (∀ i, WellFounded (MovingName i)) ∧ WellFounded Remote := by
  refine ⟨fun h=>?_,?_⟩
  · obtain ⟨f,g⟩ := alternatives_iff.mp h
    exact ⟨(fixed_iff.mp f).1,(fixed_iff.mp f).2,g.mono fun _ _ e=>e.1⟩
  rintro ⟨a,b,r⟩
  have f := fixed_iff.mpr ⟨a,b⟩
  apply growth_iff.mpr
  constructor
  intro x
  induction x using r.induction with
  | h x ih =>
    by_contra bad
    obtain ⟨y,d,n,l⟩ := growth_far f x.output.length bad
    have k := d.2.2.2.1
    have p := (List.prefix_append y.op.H y.arg).trans d.2.2.1
    have len := x.out_len
    exact n (ih y ⟨⟨d,Checked.exposed bad,Checked.exposed n,
      List.prefix_of_prefix_length_le k p (by omega),by omega⟩,by omega,Checked.outside bad y⟩)

#print axioms Checked.out_len
#print axioms Checked.outside
#print axioms fixed_outside
#print axioms fixed_sample
#print axioms spaced_choice
#print axioms fixed_iff
#print axioms separated_iff
end LogicUnity.Lanes.AstraA8.Transform

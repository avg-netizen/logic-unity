import LogicUnity.Lanes.AstraA8.SeparatedCuts

/-! Localize all three separated tests to one transient frontier.
The new histories extend the ranked prefix past the original end,
with a smaller budget at the formerly terminal row. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open RawRelativeClosure RawBoundaryCore RawBoundaryCompletion RawProtectedBoundary
variable {P Q X : Pat} {x y : Checked} {w : ℕ → Checked}

def Past (X : Pat) (x : Checked) :=
  Under X x.output ∧ ¬Under X.dropLast x.output ∧
  X.dropLast<+:x.op.K ∧ X.length<x.op.K.length ∧
  Less (atBudget x.op.K X.dropLast.length) (atBudget X X.dropLast.length)

def LocalCut (X : Pat) (R : Checked → Checked → Prop) (y x : Checked) :=
  R y x ∧ Past X x ∧ Past X y

def CutTests (X : Pat) :=
  WellFounded (LocalCut X Stationary) ∧ (∀ i, WellFounded (LocalCut X (MovingName i))) ∧
  WellFounded (LocalCut X Remote)

theorem below_under : Below P Q ↔ Under P Q := by
  constructor
  · intro d
    induction d with
    | self => exact .self
    | pre _ p b h => exact .pre h p b
    | step _ e h => exact .step h e
  intro d
  induction d with
  | self => exact .self
  | pre _ p b h => exact .pre h p b
  | step _ e h => exact .step h e

theorem Below.chain (a : Below X P) (b : Below P Q) : Below X Q := by
  induction b with
  | self => exact a
  | pre _ p t h => exact .pre h p t
  | step _ e h => exact .step h e

theorem Switch.below (e : Switch y x) : Below x.output y.output := by
  obtain ⟨z,p,d,_⟩ := e
  refine Below.chain ?_ d.below
  clear d
  induction p with
  | refl => exact .self
  | tail _ a ih => exact Below.chain a.1.below ih

theorem switch_subchain (h : ∀ n, Switch (w (n+1)) (w n)) {i j : ℕ} (l : i<j) :
    TransGen Switch (w j) (w i) := by
  induction j,l using Nat.le_induction with
  | base => exact .single (h _)
  | succ k _ ih => exact .head (h k) ih

theorem switch_growth (h : ∀ n, Switch (w (n+1)) (w n)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, Growth (w (g (n+1))) (w (g n)) := by
  let v := fun i n : ℕ=>if i=0 then (w n).op.H.length else (w n).arg.length
  obtain ⟨g,m,p⟩ := sample_many v (fun i=>(w i).input.length) 2
  refine ⟨fun n=>g (n+1),strictMono_nat_of_lt_succ (fun n=>m (Nat.lt_succ_self _)),?_⟩
  intro n
  let i := g (n+1)
  let j := g (n+2)
  have d := switch_subchain h (show i<j from m (Nat.lt_succ_self _))
  obtain ⟨k,r⟩ := switch_path d
  have t := (switch_path (switch_subchain h (show 0 < i from
    Nat.lt_of_le_of_lt (Nat.zero_le _) (m (Nat.lt_succ_self n))))).2
  have mono (a : ℕ) (l : a<2) : v a i ≤ v a j := by
    rcases p a l with c|b
    · exact le_of_eq (c _ _)
    have e : (w i).input.length < v a j := b _ _ (Nat.lt_succ_self _)
    rw [Checked.input,List.length_append] at e
    exact le_trans (by unfold v;split <;> omega : v a i≤(w i).op.H.length+(w i).arg.length) e.le
  have le : (w i).op.H.length≤(w j).op.H.length := mono 0 (by decide)
  have arg : (w i).arg.length≤(w j).arg.length := mono 1 (by decide)
  have sub := List.prefix_of_prefix_length_le (t.trans k) r
    (by simp only [Checked.input,List.length_append];exact Nat.add_le_add le arg)
  exact ⟨d,t,r,k,List.prefix_of_prefix_length_le ((List.prefix_append ..).trans sub)
    (List.prefix_append ..) le,sub,arg⟩

theorem growth_chain (h : ∀ n, Growth (w (n+1)) (w n)) {i j : ℕ} (l : i<j) :
    Growth (w j) (w i) := by
  induction j,l using Nat.le_induction with
  | base => exact h _
  | succ k _ ih => exact (h k).trans ih

theorem CutTests.stop (t : CutTests X) (h : ∀ n, Growth (w (n+1)) (w n))
    (live : ∀ n, Past X (w n)) : False := by
  have no (i) : ¬Acc Growth (w i) := not_acc_iff_exists_descending_chain.mpr
    ⟨fun j=>w (i+j),rfl,fun j=>h (i+j)⟩
  obtain ⟨g,m,e⟩ := sample_one (fun n=>(w n).op.H.length) (fun n=>(w n).output.length)
  have gr (i) := growth_chain h (m (Nat.lt_succ_self i))
  rcases e with c|d
  · have f (i) : FixedCut (w (g (i+1))) (w (g i)) := by
      have eq := (gr i).2.2.2.2.1.eq_of_length (c i (i+1))
      have p := (gr i).2.2.2.2.2.1
      rw [Checked.input,Checked.input,eq,List.prefix_append_right_inj] at p
      exact ⟨gr i,Checked.exposed (no _),Checked.exposed (no _),eq,p⟩
    obtain ⟨v,sub,a,s⟩ := fixed_sample (w:=w ∘ g) f
    have inside (n) : Past X (v n) := by obtain ⟨j,r⟩ := sub n;rw [r];exact live _
    rcases spaced_choice a s with k|⟨i,k⟩
    · exact (wellFounded_iff_isEmpty_descending_chain.mp t.1).false
        ⟨v,fun n=>⟨k n,inside _,inside _⟩⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp (t.2.1 i)).false
      ⟨fun n=>v (n+1),fun n=>⟨k n,inside _,inside _⟩⟩
  apply (wellFounded_iff_isEmpty_descending_chain.mp t.2.2).false
  refine ⟨w ∘ g,fun i=>⟨?_,live _,live _⟩⟩
  change Remote (w (g (i+1))) (w (g i))
  have l : (w (g i)).output.length<(w (g (i+1))).op.H.length := d i _ (Nat.lt_succ_self i)
  have k := (gr i).2.2.2.1
  have p := (List.prefix_append _ _).trans (gr i).2.2.1
  have len := (w (g i)).out_len
  exact ⟨⟨gr i,Checked.exposed (no _),Checked.exposed (no _),
    List.prefix_of_prefix_length_le k p (by omega),by omega⟩,l,Checked.outside (no _) _⟩

theorem CutTests.pay (t : CutTests X) (s : Six X) (a : Ranked X.dropLast)
    (b : base<+:X.dropLast) (go : StepR rawStep x.output X)
    (eq : x.op.K=X.dropLast) : A x.output := by
  by_contra no
  obtain ⟨u,start,step⟩ := not_acc_iff_exists_descending_chain.mp
    (fun ok=>no (@Checked.switch_iff x |>.mp ok))
  have reach (i) : Below x.output (u i).output := by
    induction i with
    | zero => rw [start];exact .self
    | succ n ih => exact Below.chain ih (step n).below
  obtain ⟨g,_,h⟩ := switch_growth step
  have far : ∃ n,X.length<(u (g n)).op.K.length := by
    by_contra! cap
    have wf := bounded_cuts (R:=fun y x=>Growth y x ∧ y.op.K.length≤X.length)
      (fun e=>e.1) X.length (fun e=>e.2)
    exact (wellFounded_iff_isEmpty_descending_chain.mp wf).false ⟨u ∘ g,fun i=>⟨h i,cap _⟩⟩
  obtain ⟨n,hn⟩ := far
  apply t.stop (w:=fun i=>u (g (n+i))) (fun i=>h (n+i))
  intro i
  let y := u (g (n+i))
  have bad : ¬Acc Growth y := not_acc_iff_exists_descending_chain.mpr
    ⟨fun j=>u (g (n+i+j)),rfl,fun j=>h (n+i+j)⟩
  have len : X.length<y.op.K.length := by
    cases i with
    | zero => exact hn
    | succ k => exact hn.trans_le (growth_chain (w:=u ∘ g) h
        (show n<n+(k+1) by omega)).2.2.2.1.length_le
  have sk := six_closed.pre s (List.dropLast_prefix X) b
  have kp : X.dropLast<+:x.output := by rw [←eq];exact List.prefix_append ..
  have d : Below x.output y.output := reach _
  obtain ⟨_,keep,_,weak⟩ := Below.live x.six kp ((ranked_iff_acc sk.1).mp a) d
    (Checked.bad_output bad)
  have ky : y.op.K<+:y.output := List.prefix_append ..
  have old := s.1.base_len
  have fit : X.dropLast.length<y.op.K.length := by rw [List.length_dropLast];omega
  have live : X.dropLast.length<x.output.length := by
    by_contra! sh
    apply no
    rw [←kp.eq_of_length_le sh];exact (ranked_iff_acc sk.1).mp a
  have same : X.take X.dropLast.length=x.output.take X.dropLast.length := by
    have a1 := List.dropLast_prefix X
    generalize X.dropLast=T at a1 kp ⊢
    obtain ⟨L,h1⟩ := a1
    obtain ⟨D,h2⟩ := kp
    rw [←h1,←h2,List.take_left,List.take_left]
  have down := (boundary_budget s.1 (by rw [List.length_dropLast];omega) live same go).2
    (by rw [List.length_dropLast];omega)
  change Past X y
  refine ⟨below_under.mp (Below.chain (.step .self go) d), Checked.history_escape s a b bad,
    List.prefix_of_prefix_length_le keep ky fit.le,len,?_⟩
  rw [atBudget_prefix ky fit]
  exact weak.strict down

theorem CutTests.close (t : CutTests X) (s : Six X) (m : Raw.case X=.M)
    (a : Ranked X.dropLast) : Ranked X := by
  have size : 2<X.length := by
    have := s.1.base_len
    by_contra! le
    simp [Raw.case,show X.length=2 by omega] at m
  have v := s.1.dropLast size
  rcases nil_or_last X with rfl|⟨W,q,rfl⟩
  · simp at size
  rw [List.dropLast_concat] at v a
  have hi : 3≤hd q := by
    have u := rowAt_last s.1
    rcases s.2.1 q (by simp) (by rw [u.own];have := v.base_len;omega) with
      ⟨i,j,rfl⟩|⟨p,i,j,lo,rfl⟩|h
    · exact ((root_case v.starts).1 m).elim
    · unfold Raw.case at m
      rw [kind_concat (by have := v.base_len;omega)] at m
      simp at m
      split_ifs at m
    exact h.1
  apply (ranked_iff_acc s.1).mpr
  by_contra no
  have f : Failure W q := ⟨v,s,(ranked_iff_acc v).mp a,no⟩
  obtain ⟨test,six,bad⟩ := f.copy hi
  have go := (copy_test v s.1 s.2.1 f.start hi (bad_fit s.1 v f.start no hi)).2
  exact bad (t.pay (x:=⟨_,_,test,six⟩) s (by rwa [List.dropLast_concat])
    (by rw [List.dropLast_concat];exact v.starts) go (List.dropLast_concat ..).symm)

theorem relative_cuts (s : Six P) :
    Ranked P ↔ ∀ X, Under P X → Raw.case X=.M → Ranked X.dropLast → CutTests X := by
  constructor
  · intro a X d _ _
    have good (x : Checked) (h : Past X x) : Acc Growth x := by
      by_contra bad
      have p := Below.chain (below_under.mpr d) (below_under.mpr h.1)
      exact Checked.bad_output bad
        (below_rank s.1 s.2.1 ((ranked_iff_acc s.1).mp a) p).2.2.1
    have wf : WellFounded (LocalCut X Growth) := by
      have aux (x) (ok : Acc Growth x) : Acc (LocalCut X Growth) x := by
        induction ok with
        | intro _ _ ih => exact .intro _ fun _ e=>ih _ e.1
      exact ⟨fun _=>.intro _ fun y e=>aux _ (good y e.2.2)⟩
    exact ⟨wf.mono fun _ _ e=>⟨e.1.1.1.1,e.2⟩,
      fun _=>wf.mono fun _ _ e=>⟨e.1.1.1.1,e.2⟩,wf.mono fun _ _ e=>⟨e.1.1.1,e.2⟩⟩
  intro t
  apply ranked_of_under s.1 (clean_stable s.1 s.2.1)
  intro X d _ _ m a
  exact (t X d m a).close (Below.six s (below_under.mpr d)) m a

theorem relative_cuts_iff : LateClosure Six ↔
    ∀ X, Six X → Raw.case X=.M → Ranked X.dropLast → CutTests X := by
  constructor
  · intro l X s
    exact (relative_cuts s).mp ((clean_iff_lateClosure six_closed).mpr l X s.1 s.2.1 s) X .self
  intro h W q _ _ _ s _ m _ a
  have r : Ranked (W++[q]).dropLast := by rwa [List.dropLast_concat]
  exact (h _ s m r).close s m r

#print axioms below_under
#print axioms Below.chain
#print axioms Switch.below
#print axioms switch_subchain
#print axioms switch_growth
#print axioms growth_chain
#print axioms CutTests.stop
#print axioms CutTests.pay
#print axioms CutTests.close
#print axioms relative_cuts
#print axioms relative_cuts_iff
end LogicUnity.Lanes.AstraA8.Transform

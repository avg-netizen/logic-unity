import LogicUnity.Lanes.AstraA8.ReentryObstruction
import LogicUnity.Lanes.AstraA7.TreeReturn
import LogicUnity.Lanes.AstraA7.FaceReturn
import LogicUnity.Lanes.AstraA7.StemReturn

/-! Finite tree certificates replace the level-one stock invariant.
The lower parameter survives local saved routes, including empty arguments.
The evaluator opens roots at that parameter; it does not establish a new
tree certificate at the resulting root's lower cut. -/
namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption Frames Frames.Saved
open RawPairWords (Word L)

namespace Reentry
open Tower.Nest
variable {x y i z : Config} {g : ℕ}

def TreeAt (g : ℕ) (x : Config) : Prop :=
  3 < g ∧ g < x.h ∧ ∃ t, Has t g x.h (x.U.drop (x.h - 1))

def TreeStock (x : Config) : Prop := ∃ g, TreeAt g x

theorem first_tree_stock (f : First i) : TreeStock i := by
  obtain ⟨g,hg,gh,e⟩ := f.parent
  refine ⟨g,hg,gh,Tree.leaf [key],?_⟩
  rw [e]
  exact .base (by simp [Legal,key,legal,slot])

/-- Has permits the saved child to have an empty argument. -/
theorem tree_stock_step (f : OK x) (a : TreeAt g x) (s : Tower.Local 3 x.w)
    (r : Next y x) : TreeAt g y ∧ Tower.Local 3 y.w := by
  cases r with
  | @apply U h b w l m _ =>
    change Fit U h b (w ++ [l]) at f
    change Tower.Local 3 (w ++ [l]) at s
    have u := s l (List.mem_append_right _ (List.mem_singleton_self _))
    cases l with
    | root => exact False.elim u
    | pair q p =>
      simp only [Saved.child,if_neg (show p ≠ 4 by have := u.2.2;omega)]
      exact ⟨a,s.left.put_ok u.2.2 u.2.1⟩
    | ptr p =>
      rcases u with rfl | hp
      · obtain ⟨hg,gh,t,ht⟩ := a
        have ad := f.atU
        have hh := f.pos
        have hb := f.lt
        change Has t g h (U.drop (h - 1)) at ht
        have adr : h + (U.drop (h - 1)).length = b := by
          rw [List.length_drop]
          omega
        have c : Has (Tree.leaf w) h (h + (U.drop (h - 1)).length)
            (chunk h b w) := by
          rw [adr]
          exact .base (s.left.legal le_rfl)
        have copied := ht.copies c hh (count m)
        rw [adr] at copied
        refine ⟨⟨hg,gh,repeatChild t (Tree.leaf w) (count m),?_⟩,s.left⟩
        change Has _ g h ((U ++ copies b (chunk h b w) (count m)).drop (h - 1))
        rw [List.drop_append_of_le_length (by omega)]
        exact copied
      simp only [Saved.child,if_neg (show p ≠ 4 by omega)]
      exact ⟨a,s.left.rep_ok hp m⟩

theorem tree_stock_route (f : OK x) (a : TreeAt g x) (s : Tower.Local 3 x.w)
    (r : Route y x) : TreeAt g y ∧ Tower.Local 3 y.w := by
  induction r using ReflTransGen.head_induction_on with
  | refl => exact ⟨a,s⟩
  | head d p ih => exact tree_stock_step (along f p).1 ih.1 ih.2 d

theorem tree_stock_resumed (a : TreeAt g i) (n : ℕ) : TreeAt g (resumed i n) := a

theorem first_tree_route (f : First i) (n : ℕ) (r : Route y (resumed i n)) :
    ∃ g, 3 < g ∧ g < i.h ∧ TreeAt g y ∧ y.h = i.h ∧
      Tower.Local 3 y.w ∧ Calls (code y) (Stages.startTape 2) := by
  obtain ⟨g,a⟩ := first_tree_stock f
  have ei : i.w = [key] := by obtain ⟨_,_,_,e⟩ := f;exact e
  have ready := (resume f.ok ei).2 n
  obtain ⟨cert,loc⟩ := tree_stock_route ready (tree_stock_resumed a n)
    (local_resume i n) r
  have same : i.h = y.h := (Tower.local_save (local_resume i n) r).2.1
  exact ⟨g,a.1,a.2.1,cert,same.symm,loc,
    (calls ready r).trans (((resume f.ok ei).1.call n).to_reflTransGen.trans (first_path f))⟩

theorem tree_donor (f : OK z) (a : TreeAt g z) (m : ℕ) :
    ∃ t, Has t g z.h (Tower.donor z m) := by
  obtain ⟨_,_,t,ht⟩ := a
  have ad := f.atU
  have hh := f.pos
  have hb := f.lt
  have adr : z.h + (z.U.drop (z.h - 1)).length = z.b := by
    rw [List.length_drop]
    omega
  have c : Has (Tree.leaf []) z.h (z.h + (z.U.drop (z.h - 1)).length)
      (chunk z.h z.b []) := by
    rw [adr]
    exact .base (by simp [Legal])
  have copied := ht.copies c hh (count m)
  rw [adr] at copied
  refine ⟨repeatChild t (Tree.leaf []) (count m),?_⟩
  unfold Tower.donor Tower.baseOf saved
  rw [List.drop_append_of_le_length (by omega)]
  exact copied

theorem tree_spill (f : OK z) (a : TreeAt g z) (e : z.w = [.ptr 4]) (m k : ℕ) :
    ∃ t, Has t g z.h (Tower.block z.h (Tower.donor z m) (Tower.give (Tower.donor z m) k)) ∧
      Tower.tape (Tower.startAt z m k) = spill z m k := by
  obtain ⟨t,ht⟩ := tree_donor f a m
  exact ⟨_,.arg ht (Tower.give_ok _ ht.wide _) (by simp [Tower.give]),
    (Tower.initial_ptr f e m k).2⟩

def TreeTerminal (g : ℕ) (x : Config) (V : Pat) :=
  AtRoot (x.U.take (x.h - 1)) g (code x) V

theorem tree_finish (f : OK x) (a : TreeAt g x) :
    (∃ V, TreeTerminal g x V) ∧
    (Ranked (code x) ↔ ∀ V, TreeTerminal g x V → Ranked (showAt V g (V.length + 1) [])) := by
  obtain ⟨hg,gh,t,ht⟩ := a
  have ad := f.atU
  have hh := f.pos
  have hb := f.lt
  have adr : x.h + (x.U.drop (x.h - 1)).length = x.b := by
    rw [List.length_drop]
    omega
  have c : Has (Tree.leaf x.w) x.h (x.h + (x.U.drop (x.h - 1)).length)
      (chunk x.h x.b x.w) := by
    rw [adr]
    exact .base f.letters
  have eq : x.U.take (x.h - 1) ++ (x.U.drop (x.h - 1) ++ chunk x.h x.b x.w) = code x := by
    rw [←List.append_assoc,List.take_append_drop]
    rfl
  have pos : (x.U.take (x.h - 1)).length + 1 = x.h := by
    rw [List.length_take]
    omega
  have result := finish (Has.child ht c) hg gh pos
    (by rw [eq];exact f.v) (by rw [eq];exact f.s)
  rwa [eq] at result

def treeRoot (g : ℕ) (V : Pat) : Config := ⟨V,g,V.length + 1,[]⟩

/-- The earlier-cut retained B defeats even arbitrary finite tree stock.
This is the A7 Back family, not an identification of every evaluator output. -/
theorem back_without_tree_stock {U V : Pat} {h b : ℕ} (a : Back U h b V) :
    ¬TreeStock (treeRoot (slotB b) V) := by
  rintro ⟨g,_,_,t,ht⟩
  obtain ⟨n,level⟩ := ht.level
  exact outside_all a g n (level n le_rfl)

/-- There are valid literal bare-root returns with no finite-tree stock at
their cut, and every opened output retains strict literal provenance. -/
theorem literal_root_without_tree_stock :
    ∃ x : Config, OK x ∧ x.w = [] ∧ ¬TreeStock x ∧
      Calls (code x) (Stages.startTape 2) ∧
      ∀ k, TransGen (StepR rawStep) (releaseAt x k) (Stages.startTape 2) := by
  obtain ⟨U,h,b,cut⟩ := inhabited_cut
  obtain ⟨V,a⟩ := (to_root cut 0).1
  have f : OK (treeRoot (slotB b) V) := a.fit
  have p : Calls (code (treeRoot (slotB b) V)) (Stages.startTape 2) := by
    obtain ⟨_,m,r⟩ := a
    exact r.2.2.trans (((enter_branch cut).1.call m).to_reflTransGen.trans (cut_path cut))
  exact ⟨_,f,rfl,back_without_tree_stock a,p,
    fun k => prepend ((releases f rfl).call k) p⟩

/-- The canonical bare root of a retained-stem terminal. -/
def stemRoot (h b : ℕ) (W : Pat) : Config :=
  ⟨W ++ [face h b (W.length + 1)],W.length + 1,W.length + 1 + 1,[]⟩

theorem stem_root_without_tree_stock (h b : ℕ) (W : Pat) :
    ¬TreeStock (stemRoot h b W) := by
  rintro ⟨g,_,_,t,ht⟩
  have size := ht.wide
  change 3 ≤ ((W ++ [face h b (W.length + 1)]).drop (W.length + 1 - 1)).length at size
  simp at size

/-- Every terminal in the stronger A7 normal form has exactly one retained
row at its root cut. Its own literal root therefore lacks finite-tree stock.
No identification with a treeEvaluate output is asserted. -/
theorem stem_bare_root_literal {U V W E : Pat} {h b : ℕ} (a : Back U h b V)
    (e : StemBareEnds (prior U h b) h b
      (showAt V (slotB b) (V.length + 1) []) W E) :
    code (stemRoot h b W) = W ++ E ∧ OK (stemRoot h b W) ∧
      ¬TreeStock (stemRoot h b W) ∧
      Calls (code (stemRoot h b W)) (Stages.startTape 2) ∧
      ∀ k, TransGen (StepR rawStep) (releaseAt (stemRoot h b W) k) (Stages.startTape 2) := by
  have eq : code (stemRoot h b W) = W ++ E := by
    rw [e.2]
    simp [code,stemRoot,showAt,List.append_assoc]
  obtain ⟨v,s,p⟩ := stem_terminal_literal a e.1
  have f : OK (stemRoot h b W) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change 3 < W.length + 1
      have hp := e.1.1.pre.length_le
      have ad := (Seen.ready a.1).addr
      have len : (prior U h b).length + 1 = slotB b := by
        simp [prior,slotB]
        omega
      unfold slotB at len
      omega
    · change W.length + 1 < W.length + 1 + 1
      omega
    · simp [stemRoot]
    · simp [stemRoot,Legal]
    · change Valid (code (stemRoot h b W))
      rwa [eq]
    · change Stable (code (stemRoot h b W))
      rwa [eq]
  have path : Calls (code (stemRoot h b W)) (Stages.startTape 2) := by rwa [eq]
  exact ⟨eq,f,stem_root_without_tree_stock h b W,path,
    fun k => prepend ((releases f rfl).call k) path⟩

theorem literal_stem_root_without_tree_stock :
    ∃ U h b V, Back U h b V ∧ ∃ W E,
      StemBareEnds (prior U h b) h b (showAt V (slotB b) (V.length + 1) []) W E ∧
      code (stemRoot h b W) = W ++ E ∧ OK (stemRoot h b W) ∧
      ¬TreeStock (stemRoot h b W) ∧
      Calls (code (stemRoot h b W)) (Stages.startTape 2) ∧
      ∀ k, TransGen (StepR rawStep) (releaseAt (stemRoot h b W) k) (Stages.startTape 2) := by
  obtain ⟨U,h,b,cut⟩ := inhabited_cut
  obtain ⟨V,a⟩ := (to_root cut 0).1
  obtain ⟨W,E,e⟩ := stem_bare_terminal_exists a
  exact ⟨U,h,b,V,a,W,E,e,stem_bare_root_literal a e⟩

/-- Evaluate a whole eligible family through its common lower tree parameter. -/
def treeEvaluate (g : ℕ) (D : Config → Prop) (stock : ∀ x, D x → TreeAt g x) : Job where
  run := frames D
  ask := fun p => ∃ x, D x ∧ OK x ∧ ∃ V, ∃ t : TreeTerminal g x V,
    p = openedRoot (treeRoot g V) t.2.1 rfl
  cover := by
    intro ih
    apply frame_pass.mpr
    intro x d f
    apply (tree_finish f (stock x d)).2.mpr
    intro V t
    apply (releases (x:=treeRoot g V) t.2.1 rfl).iff_rank.mpr
    intro k
    exact ih _ ⟨x,d,f,V,t,rfl⟩ k trivial (control_rank (x:=treeRoot g V) t.2.1)
  bound := by
    rintro _ _ ⟨x,d,f,V,t,rfl⟩
    refine ⟨code x,⟨x,⟨d,f⟩,control_rank f,rfl⟩,?_⟩
    rintro _ ⟨k,_,_,rfl⟩
    exact prepend ((releases (x:=treeRoot g V) t.2.1 rfl).call k) t.2.2

theorem tree_request (g : ℕ) (D : Config → Prop) (stock : ∀ x, D x → TreeAt g x)
    {a : Job} (r : Request a (treeEvaluate g D stock)) :
    ∃ x, D x ∧ g < x.h ∧ ∃ V, ∃ t : TreeTerminal g x V,
      ∀ P, Produces (openedRoot (treeRoot g V) t.2.1 rfl) P ↔ Produces a.run P := by
  obtain ⟨_,⟨x,d,_,V,t,rfl⟩,eq⟩ := r
  exact ⟨x,d,(stock x d).2.1,V,t,eq⟩

theorem first_tree_evaluator (f : First i) :
    ∃ g, 3 < g ∧ g < i.h ∧
      ∃ stock : ∀ x, ResumeAt i x → TreeAt g x,
        Request (treeEvaluate g (ResumeAt i) stock) boundaryJob ∧
        ∀ a, Request a (treeEvaluate g (ResumeAt i) stock) →
          ∃ V, ∃ fit : OK (treeRoot g V),
            (∀ P, Produces (openedRoot (treeRoot g V) fit rfl) P ↔ Produces a.run P) ∧
            ∀ k, TransGen (StepR rawStep) (releaseAt (treeRoot g V) k) (Stages.startTape 2) := by
  obtain ⟨g,hg⟩ := first_tree_stock f
  let stock : ∀ x, ResumeAt i x → TreeAt g x := by
    rintro x ⟨n,rfl⟩
    exact tree_stock_resumed hg n
  refine ⟨g,hg.1,hg.2.1,stock,⟨frames (ResumeAt i),⟨i,f,rfl⟩,fun _=>Iff.rfl⟩,?_⟩
  intro a r
  obtain ⟨x,⟨n,rfl⟩,_,V,t,eq⟩ := tree_request g (ResumeAt i) stock r
  refine ⟨V,t.2.1,eq,fun k=>?_⟩
  have ei : i.w = [key] := by obtain ⟨_,_,_,e⟩ := f;exact e
  exact prepend ((releases (x:=treeRoot g V) t.2.1 rfl).call k)
    (t.2.2.trans (((resume f.ok ei).1.call n).to_reflTransGen.trans (first_path f)))

theorem tree_evaluator_iff (f : First i) (g : ℕ)
    (stock : ∀ x, ResumeAt i x → TreeAt g x) :
    Acc Request (treeEvaluate g (ResumeAt i) stock) ↔ Ranked (code i) := by
  rw [acc_iff]
  change Pass (frames (ResumeAt i)) ↔ Ranked (code i)
  rw [frame_pass]
  have ei : i.w = [key] := by obtain ⟨_,_,_,e⟩ := f;exact e
  obtain ⟨branch,ready⟩ := resume f.ok ei
  constructor
  · intro all
    exact branch.iff_rank.mpr (fun n => all _ ⟨n,rfl⟩ (ready n))
  intro ranked x d _
  obtain ⟨n,rfl⟩ := d
  exact branch.iff_rank.mp ranked n

#print axioms first_tree_stock
#print axioms tree_stock_step
#print axioms tree_stock_route
#print axioms tree_stock_resumed
#print axioms first_tree_route
#print axioms tree_donor
#print axioms tree_spill
#print axioms tree_finish
#print axioms back_without_tree_stock
#print axioms literal_root_without_tree_stock
#print axioms stem_root_without_tree_stock
#print axioms stem_bare_root_literal
#print axioms literal_stem_root_without_tree_stock
#print axioms treeEvaluate
#print axioms tree_request
#print axioms first_tree_evaluator
#print axioms tree_evaluator_iff
end Reentry
end LogicUnity.Lanes.AstraA8.Joint

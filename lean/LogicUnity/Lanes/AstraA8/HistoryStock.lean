import LogicUnity.Lanes.AstraA8.TreeReentry
import LogicUnity.Lanes.AstraA7.ActivationReturn

/-! Keep the earlier parsing cut separately from the current parameter.
A saved context must absorb every legal history at the current parameter.
This invariant also allows a singleton face and a change of parameter
during a saved route. -/
namespace LogicUnity.Lanes.AstraA8.Joint.Reentry
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption Frames Frames.Saved
open Tower.Nest Tower.Nest.Activation
open RawPairWords (Word L)

variable {g h b c : ℕ} {U V W D E K : Pat} {x y : Config} {t : Plan}

structure Accepts (g : ℕ) (U : Pat) (h : ℕ) (K : Pat) : Prop where
  pos : 3<g
  lower : g<U.length+1
  cut : U.length+1≤h
  extend : ∀ V, History h K V →
    ∃ t D, Shape t g (U.length+1) (U.length+1) D ∧ V=U++D

def HistoryStock (x : Config) := ∃ g U, Accepts g U x.h x.U

theorem Accepts.lt (a : Accepts g U h K) : g<h := a.lower.trans_le a.cut

theorem Accepts.keep (a : Accepts g U h K) (r : History h K V) : Accepts g U h V :=
  ⟨a.pos,a.lower,a.cut,fun W s=>a.extend W (r.trans s)⟩

theorem Accepts.full (z : Shape t g b b D) (hg : 3<g) (gb : g<b) (ad : U.length+1=b) :
    Accepts g U b (U++D) := by
  subst b
  exact ⟨hg,gb,le_rfl,fun _ r=>History.attach z rfl r⟩

theorem Accepts.face (z : Shape t g b b D) (hg : 3<g) (gb : g<b) (ad : U.length+1=b)
    (atK : K=U++D) :
    Accepts g U (K.length+1) (K++[Frames.face g b (K.length+1)]) := by
  have size : K.length+1=b+D.length := by rw [atK,List.length_append];omega
  have lt : b<K.length+1 := by have := z.pos;omega
  refine ⟨hg,by omega,by omega,?_⟩
  intro V r
  have s : Shape Plan.single g b (K.length+1) [Frames.face g b (K.length+1)] := .face lt
  obtain ⟨i,F,k,e⟩ : ∃ i F,Shape i g b (K.length+1) F ∧ V=K++F := by
    clear size lt atK
    induction r with
    | nil => exact ⟨_,_,s,rfl⟩
    | @snoc V E u _ p ih =>
      obtain ⟨i,F,k,rfl⟩ := ih
      rw [List.length_append,show K.length+F.length+1=K.length+1+F.length by omega] at p
      exact ⟨_,_,.child k p,List.append_assoc ..⟩
  rw [size] at k
  rw [ad]
  exact ⟨_,_,.save z k,by rw [e,atK,List.append_assoc]⟩

theorem tree_accepts (f : OK x) (a : TreeAt g x) :
    Accepts g (x.U.take (x.h-1)) x.h x.U := by
  obtain ⟨hg,gh,t,z⟩ := a
  have ad : (x.U.take (x.h-1)).length+1=x.h := by
    have := f.atU
    have := f.lt
    rw [List.length_take];omega
  simpa using Accepts.full (.old z) hg gh ad

theorem tree_stock_weaker (f : OK x) (a : TreeStock x) : HistoryStock x := by
  obtain ⟨g,r⟩ := a
  exact ⟨_,_,tree_accepts f r⟩

theorem terminal_stock (a : Terminal U g b V W E) :
    Accepts g U (stemRoot g b W).h (stemRoot g b W).U ∧
    ¬TreeStock (stemRoot g b W) := by
  obtain ⟨_,_,z,e,_⟩ := a.reparse
  obtain ⟨hg,gb,ad,_⟩ := a.bounds
  exact ⟨Accepts.face z hg gb ad e,stem_root_without_tree_stock g b W⟩

theorem stock_strict :
    ∃ x : Config, OK x ∧ Calls (code x) (Stages.startTape 2) ∧
      HistoryStock x ∧ ¬TreeStock x := by
  obtain ⟨U,h,b,V,a,W,E,e,_,f,no,path,_⟩ := literal_stem_root_without_tree_stock
  exact ⟨_,f,path,⟨h,U,(terminal_stock ⟨a,e⟩).1⟩,no⟩

/-- Pushing an active frame changes the parameter. Further history at
that parameter attaches to the frame first. -/
theorem Accepts.push (a : Accepts g U h K) (hb : h<b) (ad : K.length+1=b)
    (z : Shape t h b b D) : Accepts g U b (K++D) := by
  refine ⟨a.pos,a.lower,a.cut.trans hb.le,?_⟩
  intro V r
  obtain ⟨i,F,k,e⟩ := History.attach z ad r
  rw [e]
  rw [←ad] at k
  exact a.extend _ (.snoc .nil k)

theorem accepts_step (a : Accepts g U x.h x.U) (f : OK x) (r : Next y x) :
    Accepts g U y.h y.U := by
  cases r with
  | @apply K h b w l m _ =>
    change Fit K h b (w++[l]) at f
    change Accepts g U h K at a
    have z : Shape (Plan.old (Tree.leaf w)) h b b (chunk h b w) := .old (.base f.letters.left)
    cases l with
    | root => exact a
    | ptr p =>
      by_cases e : p=4
      · subst p
        exact a.keep (History.copies z f.pos f.lt f.atU (count m))
      simpa only [Saved.child,if_neg e] using a
    | pair q p =>
      by_cases e : p=4
      · subst p
        exact a.push f.lt f.atU z
      simpa only [Saved.child,if_neg e] using a

theorem accepts_route (a : Accepts g U x.h x.U) (f : OK x) (r : Route y x) :
    Accepts g U y.h y.U := by
  induction r using ReflTransGen.head_induction_on with
  | refl => exact a
  | head d p ih => exact accepts_step ih (along f p).1 d

theorem accepts_finish (a : Accepts g U x.h x.U) (f : OK x) :
    (∃ V, Restored U g (code x) V) ∧
    (Ranked (code x) ↔ ∀ V, Restored U g (code x) V → Ranked (code (treeRoot g V))) := by
  have c : Shape (Plan.old (Tree.leaf x.w)) x.h (x.U.length+1) (x.U.length+1)
      (chunk x.h x.b x.w) := by
    rw [f.atU]
    exact .old (.base f.letters)
  obtain ⟨_,_,z,eq⟩ := a.extend _ (.snoc .nil c)
  change code x=_ at eq
  have v : Valid (code x) := f.v
  have s : Stable (code x) := f.s
  rw [eq] at v s ⊢
  exact z.finish a.pos a.lower rfl v s

theorem forest_history (f : Forest g U V) : History g U V := by
  induction f with
  | nil => exact .nil
  | snoc _ p ih => exact .snoc ih (.old p)

/-- The missing next-cut hypothesis for treeEvaluate can be supplied
at the prefix *before* the current saved interval. -/
theorem tree_next (p : Accepts h K g (x.U.take (x.h-1))) (t : TreeTerminal g x V) :
    Accepts h K (treeRoot g V).h (treeRoot g V).U := p.keep (forest_history t.1)

theorem tree_request_stock (g : ℕ) (D : Config → Prop) (stock : ∀ x, D x → TreeAt g x)
    (parent : ∀ x, D x → Accepts h K g (x.U.take (x.h-1)))
    {j : Job} (r : Request j (treeEvaluate g D stock)) :
    ∃ V, ∃ f : OK (treeRoot g V), h<g ∧ Accepts h K g V ∧
      ∀ P, Produces (openedRoot (treeRoot g V) f rfl) P ↔ Produces j.run P := by
  obtain ⟨x,d,_,V,t,eq⟩ := tree_request g D stock r
  exact ⟨_,t.2.1,(parent x d).lt,tree_next (parent x d) t,eq⟩

/-- A stack has a specified bottom family. Each layer remembers a
smaller parameter and the earlier prefix at which to use it. -/
inductive Layers (bottom : ℕ → Pat → Prop) : ℕ → Pat → Prop
  | base {h : ℕ} {K : Pat} : bottom h K → Layers bottom h K
  | step {g h : ℕ} {U K : Pat} : Accepts g U h K → Layers bottom g U → Layers bottom h K

variable {R : ℕ → Pat → Prop}

theorem Layers.keep (a : Layers R h K) (closed : ∀ g U V, R g U → History g U V → R g V)
    (r : History h K W) : Layers R h W := by
  cases a with
  | base b => exact .base (closed _ _ _ b r)
  | step p q => exact .step (p.keep r) q

/-- No rank of the stored prefix. At the bottom only the bare roots
with history extensions must be discharged. -/
theorem Layers.bare (a : Layers R h K)
    (pay : ∀ g U V, R g U → History g U V → OK (treeRoot g V) → Ranked (code (treeRoot g V)))
    (r : History h K W) (f : OK (treeRoot h W)) : Ranked (code (treeRoot h W)) := by
  induction a generalizing W with
  | base b => exact pay _ _ _ b r f
  | step p _ ih =>
    apply (accepts_finish (p.keep r) f).2.mpr
    intro V z
    exact ih z.1 z.2.1

theorem layers_rank (a : Accepts g U x.h x.U) (p : Layers R g U)
    (pay : ∀ h K V, R h K → History h K V → OK (treeRoot h V) → Ranked (code (treeRoot h V)))
    (f : OK x) : Ranked (code x) :=
  (accepts_finish a f).2.mpr fun _ z=>p.bare pay z.1 z.2.1

theorem layered_evaluator (i : Config) (f : First i) (g : ℕ)
    (stock : ∀ x, ResumeAt i x → TreeAt g x)
    (parent : Layers R g (i.U.take (i.h-1)))
    (pay : ∀ h K V, R h K → History h K V → OK (treeRoot h V) → Ranked (code (treeRoot h V))) :
    Acc Request (treeEvaluate g (ResumeAt i) stock) := by
  apply (tree_evaluator_iff f g stock).mpr
  have a : TreeAt g i := stock (resumed i 0) ⟨0,rfl⟩
  exact layers_rank (tree_accepts f.ok a) parent pay f.ok

#print axioms Accepts.lt
#print axioms Accepts.keep
#print axioms Accepts.full
#print axioms Accepts.face
#print axioms tree_accepts
#print axioms tree_stock_weaker
#print axioms terminal_stock
#print axioms stock_strict
#print axioms Accepts.push
#print axioms accepts_step
#print axioms accepts_route
#print axioms accepts_finish
#print axioms forest_history
#print axioms tree_next
#print axioms tree_request_stock
#print axioms Layers.keep
#print axioms Layers.bare
#print axioms layers_rank
#print axioms layered_evaluator
end LogicUnity.Lanes.AstraA8.Joint.Reentry

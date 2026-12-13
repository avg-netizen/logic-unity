import LogicUnity.Lanes.AstraA8.FrameInsertions
import LogicUnity.Lanes.AstraA7.ParamPairs

/-! Interpret a parametric block with a fixed lower history.
All earlier names in that history remain available. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableFrontier RawCallOrder
open RawMacroLeaves RawTransientClosure RawRelativeClosure RawUnderExact
open LogicUnity.Lanes.AstraA (Named.bo)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation (root_copy)
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame)
variable {h b c d e i j k n m : ℕ} {P U V W D S T E X Z : Pat} {f g : ℕ → ℕ}
open Param (World Persistent Level Block)
open RawAffineTransient
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch)
variable {w : World} {l : Level w} {t : R}

/-- The morphisms fix the entire old history. -/
def archive (P : Pat) : World where
  Ctx := Unit
  top _ := max 3 P.length
  real _ W := P <+: W
  mor _ _ f := ∀ a, a≤max 3 P.length → f a=a
  high _ := le_max_left _ _
  fix := fun e=>e
  comp := fun a b i hi=>by simp [a i hi,b i hi]

theorem archive_per (P : Pat) : Persistent (archive P) := fun _ _ _ a b=>List.IsPrefix.trans a b

/-- Only extensions of P are tested, and only under the floor. -/
def Relative (P : Pat) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ d (W : Pat), P <+: W → W.length+1=i+d → Ranked W →
    Under Floor.F (W++tr (sh i d) T) → Ranked (W++tr (sh i d) T)

theorem Relative.shift (a : Relative P i T) (d) : Relative P (i+d) (tr (sh i d) T) := by
  refine ⟨by simpa using a.1,fun k W p eq r u=>?_⟩
  have e : sh (i+d) k ∘ sh i d=sh i (d+k) := by
    funext x;simp only [Function.comp_apply,sh];split_ifs <;> omega
  rw [tr_comp,e] at u ⊢
  exact a.2 _ _ p (by omega) r u

theorem Relative.apply (a : Relative P i T) (p : P <+: W) (ad : W.length+1=i)
    (r : Ranked W) (u : Under Floor.F (W++T)) : Ranked (W++T) := by
  have t := a.2 0 W p ad r
  rw [show tr (sh i 0) T=T from copies_one i T] at t
  exact t u

theorem Relative.repeat (a : Relative P i T) (p : P <+: W) (ad : W.length+1=i)
    (hi : 3< i) (r : Ranked W) (n) (u : Under Floor.F (W++copies i T n)) :
    Ranked (W++copies i T n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using r
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc] at u ⊢
    exact (a.shift _).apply (p.trans (List.prefix_append ..))
      (by rw [List.length_append,copies_len];omega)
      (ih (floor_pre u (List.prefix_append ..) (by simp;omega))) u

def OnRelative (P : Pat) : Param.Check (archive P) := fun _ i j E=>
  ∀ W T : Pat, max 3 P.length< i → P <+: W → W.length+1=i → i+T.length=j →
    Relative P i T → Ranked W → Under Floor.F (W++T++E) → Ranked (W++T++E)

theorem Relative.extend (a : Relative P i T) (hi : max 3 P.length< i)
    (eq : i+T.length=j) (y : Param.Moves (archive P) (OnRelative P) () i j E) :
    Relative P i (T++E) := by
  have p := a.1
  refine ⟨by rw [List.length_append];omega,fun d W pre ad r u=>?_⟩
  rw [tr_add,←List.append_assoc] at u ⊢
  -- Move the anchor along with the start of E.
  have f : Param.Map (archive P) () () i j (sh i d) :=
    ⟨(Move.shift (by omega) d).after (by omega),fun x h=>if_pos (by omega),
      by change max 3 P.length<_;simp [sh];omega,by simp [sh,show ¬j< i by omega];omega⟩
  have t := (y.2 _ _ f).2
  rw [show sh i d i=i+d from if_neg (by omega),show sh i d j=j+d from if_neg (by omega)] at t
  exact t _ _ (by omega) pre ad (by rw [tr_len];omega) (a.shift d) r u

theorem Relative.many (a : Relative P i T) (hi : max 3 P.length< i)
    (eq : i+T.length=j) (y : Param.Moves (archive P) (OnRelative P) () i j E) (n) :
    Relative P i (T++copies j E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using a
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend hi (by rw [List.length_append,copies_len];omega)
      (y.slide hi (by have := a.1;omega) _)

theorem relative_rules (P : Pat) : Param.Rules (archive P) (OnRelative P) := by
  constructor
  · intro _ i j W T hi p ad _ a r u
    have g := AstraA9.under_floor _ u
    have br := limit_branch fun m=>(node_run (by omega : 3≤ i) g.valid m).2
    apply br.iff_rank.mpr
    intro m
    have path := sub u (under_call (br.call m))
    rw [show i-1=W.length by omega,List.take_left,List.drop_left] at path ⊢
    exact a.repeat p ad (by omega) r _ path
  intro x i j E e W T hi p ad len a r u
  cases x
  have g := AstraA9.under_floor _ u
  obtain ⟨q,br,out⟩ := e (W++T) (p.trans (List.prefix_append ..)) (by simp;omega) g.valid g.stable
  apply br.iff_rank.mpr
  intro m
  have path := sub u (under_call (br.call m))
  obtain ⟨F,n,x,y⟩ := out m
  rw [x,List.append_assoc] at path ⊢
  exact (a.many hi len y (n+1)).apply p ad r path

theorem Relative.block (a : Relative P i T) (hi : max 3 P.length< i)
    (eq : i+T.length=j) (y : Block (archive P) () i j E) :
    Relative P i (T++E) :=
  a.extend hi eq ⟨y.1,fun _ _ f=>⟨(y.2 _ _ f).1,(y.2 _ _ f).2 _ (relative_rules P)⟩⟩

#print axioms archive_per
#print axioms Relative.shift
#print axioms Relative.apply
#print axioms Relative.repeat
#print axioms Relative.extend
#print axioms Relative.many
#print axioms relative_rules
#print axioms Relative.block
end LogicUnity.Lanes.AstraA8.Transform

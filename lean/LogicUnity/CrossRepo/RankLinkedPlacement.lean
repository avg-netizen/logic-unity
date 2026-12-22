import LogicUnity.CrossRepo.RankLinkedTape

/-!
# Simultaneous rank calculations at arbitrary placements

A placement specifies the inserted tape, the new pivot for address
three and a function of the exponent of the source rank. An entire
family may be used in the step at address three.
-/

namespace LogicUnity.CrossRepo.RankLinked
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}


structure Placement where
  pivot : ℕ
  base : Pat
  fn : O → O

def Acts (S : Placement → Prop) (V : Pat) (α : O) :=
  ∀ e, S e → Tape (layer e.pivot e.base V) (e.fn α)

structure Rules (S : Placement → Prop) : Prop where
  start : ∀ e, S e → Tape e.base (e.fn 0)
  continuous : ∀ e, S e → ∀ f : ℕ → O, e.fn (⨆ i,f i) = ⨆ i,e.fn (f i)
  first : ∀ {D α}, Tape D ((ω:O)^α) → Acts S D α →
    Acts S (D++[nodeRow 3 ((stem++D).length+1)]) (α+1)

def Evaluates (S : Placement → Prop) (V : Pat) (b : O) :=
  ∃ α : O, b=(ω:O)^α ∧ Acts S V α

def Prior (S : Placement → Prop) (P : Pat) :=
  ∀ ⦃W : Pat⦄ ⦃a : O⦄, Tape W a →
    ∀ ⦃X⦄, StepR rawStep X P → Reaches X (stem++W) → Evaluates S W a

variable {S : Placement → Prop}

theorem Prior.short (u : Prior S P) (t : Tape W a)
    (e : Reaches P (stem++W)) (k : P ≠ stem++W) : Evaluates S W a := by
  obtain ⟨_,r,j⟩ := OpusRankWidthMove.reach_split e k
  exact u t r j

theorem Prior.step (u : Prior S (stem++V)) (t : Tape V b)
    (r : HasRankRaw Q a) (k : rawStep (stem++V) m=some Q)
    (l : ∃ W, Q = stem++W ∧ Linked W) :
    ∃ W α, Q = stem++W ∧ a=(ω:O)^α ∧ Acts S W α := by
  obtain ⟨W,rfl,e⟩ := l
  obtain ⟨α,j,v⟩ := u (t.child e k r) ⟨_,k⟩ (.refl _)
  exact ⟨W,α,rfl,j,v⟩

theorem move_same (h : Tape U a) (k : Tape (D++[t]) b) (hi : Upper t) :
    Same pivot U (M (stem++(D++[t]))) (M (lay pivot U (D++[t]))) := by
  have v := k.valid
  rw [←List.append_assoc] at v
  obtain ⟨out,l,r,f⟩ := active_moves_at_cut (pivot:=pivot) h.valid h.stable v
    (Linked.cat.mp k.linked).1 hi
  rw [←List.append_assoc]
  exact same_of_map l r f

theorem limit_same (h : Tape U a) (k : Tape D b) (lo : 4 ≤ p)
    (fit : p < (stem++D).length+1) (big : 4 ≤ i) (m : ℕ) :
    Same pivot U (E (stem++(D++[nodeRow p i])) m) (E (lay pivot U (D++[nodeRow p i])) m) := by
  rw [←List.append_assoc,lay_node _ _ (by omega) big,raised _ _ lo,
    expand_node (by omega),expand_node (by omega)]
  obtain ⟨out,l,r,f⟩ := iterate_at_cut (pivot:=pivot) h.valid k.valid k.linked lo fit m
  exact same_of_map l r f

theorem same_result {A B : Option Pat} (s : Same pivot U A B)
    (e : A = some (stem++W)) : B = some (lay pivot U W) := by
  obtain ⟨Z,t,k,_⟩ := s _ e
  obtain rfl := List.append_cancel_left t
  exact k

theorem rank_del (h : Raw.case (stem++(D++[t])) = .del)
    (r : HasRankRaw (stem++(D++[t])) b) : HasRankRaw (stem++D) b := by
  cases r with
  | del _ j => rwa [←List.append_assoc,List.dropLast_concat] at j
  | _ => simp [h] at *

theorem Rules.upper (rules : Rules S) (k : Tape (D++[t]) b) (hi : Upper t)
    (u : Prior S (stem++(D++[t]))) : Evaluates S (D++[t]) b := by
  have v := k.valid
  rw [←List.append_assoc] at v
  have tag := (active_tags (pivot:=0) empty.valid v hi).1
  rw [List.append_assoc] at tag
  by_cases j : (Product.body D t).isNone
  · rw [if_pos j] at tag
    obtain ⟨a,h,y⟩ := k.init
    have eq := hasRankRaw_unique (rank_del tag k.rank) h.rank
    obtain ⟨α,l,w⟩ := u.short h y (by intro eq; have := congrArg List.length eq; simp at this)
    refine ⟨_,eq.trans l,fun e r => ?_⟩
    have g := rules.start e r
    have d := (active_tags (pivot:=e.pivot) g.valid v hi).2
    rw [if_pos j] at d
    apply g.assemble k
    refine .del d ?_
    rw [lay_snoc,List.dropLast_concat,←as_layer]
    exact (w e r).rank
  rw [if_neg j] at tag
  obtain ⟨Q,m,r⟩ := rank_m tag k.rank
  obtain ⟨W,eq,_,p⟩ := move_same (pivot:=0) empty k hi _ m
  obtain ⟨W,α,rfl,t₀,l⟩ := u.step k r (m:=0) (by simpa [rawStep,tag] using m) ⟨W,eq,p⟩
  refine ⟨_,t₀,fun e r => ?_⟩
  have g := rules.start e r
  have d := (active_tags (pivot:=e.pivot) g.valid v hi).2
  rw [if_neg j] at d
  apply g.assemble k
  exact .trans d (same_result (move_same g k hi) m) (by rw [←as_layer]; exact (l e r).rank)

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.Prior.short
#print axioms LogicUnity.CrossRepo.RankLinked.Prior.step
#print axioms LogicUnity.CrossRepo.RankLinked.move_same
#print axioms LogicUnity.CrossRepo.RankLinked.limit_same
#print axioms LogicUnity.CrossRepo.RankLinked.same_result
#print axioms LogicUnity.CrossRepo.RankLinked.rank_del
#print axioms LogicUnity.CrossRepo.RankLinked.Rules.upper

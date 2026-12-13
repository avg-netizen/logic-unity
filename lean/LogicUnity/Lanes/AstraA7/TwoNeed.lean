import LogicUnity.Lanes.AstraA7.TwoRead
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawStablePrefixAccess

def placed (P V : Pat) (h b : ℕ) :=
  image (V++[pt h b]) (rename h b (b+1)) P

/-- Generate the individual pointer requests without taking any limit
children. The receiver changes only at a low read. -/
inductive Need : Pat → Pat → ℕ → ℕ → Pat → ℕ → Prop
  | start {P V : Pat} {h b : ℕ} : Need P V h b V h
  | lead {P V : Pat} {h b : ℕ} : 2≤P.length → Need P V h b (V++[pt h b]) b
  | pop {U V Z : Pat} {t : R} {h b p : ℕ} : Valid U → Need U V h b Z p → Need (U++[t]) V h b Z p
  | call {U V Q Z : Pat} {t : R} {h b p : ℕ} : 2≤cutLo t → Raw.case (U++[t])=.M → M (U++[t])=some Q →
      Need Q V h b Z p → Need (U++[t]) V h b Z p
  | read {U V Z : Pat} {t : R} {h b p x y : ℕ} : Valid U → ReadAt (U.length+1) t x y →
      Need (U.take (x-1)) (placed U V h b) (rename h b (b+1) y) (rename h b (b+1) (U.length+1)) Z p →
      Need (U++[t]) V h b Z p

theorem Route.need (q : Route P Q) (k : Need Q V h b Z p) : Need P V h b Z p := by
  induction q with
  | here => exact k
  | pop _ w ih => exact ih (.pop w k)
  | call _ lo ca ma ih => exact ih (.call lo ca ma k)

theorem Route.descend (q : Route P Q) (v : Valid P) (s : Stable P) (r : Ranked P)
    (d : Relation.TransGen (StepR rawStep) T Q) : Relation.TransGen (StepR rawStep) T P := by
  induction q with
  | here => exact d
  | pop e w ih =>
    obtain ⟨a,b,c⟩ := under_rank v s r e.under
    exact ih (d.trans (strict a b w c))
  | call _ _ ca ma ih => exact ih (.tail d ⟨0,by erw [rawStep,ca];exact ma⟩)

theorem under_call (d : Relation.TransGen (StepR rawStep) Q P) : Under P Q := by
  induction d with
  | single e => exact .step .self e
  | tail _ e ih => exact sub (.step .self e) ih

def Requests (P V : Pat) (h b : ℕ) :=
  ∀ Z p,Need P V h b Z p → Under (placed P V h b) (Z++[pt p (Z.length+1)]) →
    Ranked Z → Ranked (Z++[pt p (Z.length+1)])

theorem read_prefix {x : ℕ} (p j : ℕ) (U Z : Pat) :
    Z++answer U x p j=placed (U.take (x-1)) Z p j := by
  rw [placed,image,answer,List.drop_take,show x-1-1=x-2 by omega,List.append_assoc]

theorem leading_need (v : Valid P) (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (w : Valid (placed P V h b)) (l : Stable (placed P V h b)) (k : Requests P V h b) (rv : Ranked V) :
    Ranked (placed base V h b) := by
  have pre : placed base V h b <+: placed P V h b := by
    obtain ⟨D,e⟩ := v.starts
    rw [placed,placed,←e,image_add (U:=base) (by decide)]
    exact List.prefix_append ..
  rw [placed,image_base] at pre ⊢
  have bs := List.prefix_of_prefix_length_le w.starts pre (by change 2≤_;simp)
  have w' := w.prefix bs pre
  have br := leading_call (c:=b+1) (pointer _ _) hh hb ad rfl w'
    (stable_prefix w l ((List.prefix_append ..).trans pre))
  have u := sub (.pre (.self (P:=placed P V h b)) pre bs) (under_call (br.call 0))
  have eq : tr (action h b (b+1) b) [pt h b]=[pt b (b+1)] := Frames.image hh hb (b+1) b [] 0
  rw [eq] at u
  have z : Under (placed P V h b) (V++[pt h b]) :=
    .pre u (List.prefix_append ..) (List.prefix_of_prefix_length_le bs (List.prefix_append ..)
      (by change 2≤_;simp;omega))
  have a := k _ _ .start (by rw [ad];exact z) rv
  rw [ad] at a
  have e : (V++[pt h b]).length+1=b+1 := by simp;omega
  have g := k _ _ (.lead v.base_len) (by rw [e];exact u) a
  rw [e] at g
  exact br.iff_rank.mpr (fun _=>by rw [eq];exact g)

#print axioms Route.need
#print axioms Route.descend
#print axioms under_call
#print axioms read_prefix
#print axioms leading_need
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

import LogicUnity.Lanes.AstraA7.RepeatRead
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

/-- Both the history and its image must occur, with the original
receiver. The only new old histories used in the proof are limit children. -/
def AtRead (P V : Pat) (h b : ℕ) (U : Pat) (t : R) :=
  Valid U ∧ Under P (U++[t]) ∧ LongTail (U++[t]) ∧
  Under (placed P V h b) (placed (U++[t]) V h b) ∧ Ranked (placed U V h b)

def Roots (P V : Pat) (h b : ℕ) :=
  ∀ U,AtRead P V h b U (rt (U.length+1)) →
    ∀ k,Ranked (V++[pt h b]++copies (b+1) (body h b (b+1) U) k)

def Replays (P V : Pat) (h b : ℕ) :=
  ∀ U t x y,AtRead P V h b U t → ReadAt (U.length+1) t x y → 2<x →
    Ranked (placed (U++[t]) V h b)

theorem placed_pre (v : Valid P) (V h b) : placed base V h b <+: placed P V h b := by
  obtain ⟨D,e⟩ := v.starts
  rw [placed,placed,←e,image_add (U:=base) (by decide)]
  exact List.prefix_append ..

theorem repeat_iff (v : Valid P) (s : Stable P) (r : Ranked P) (l : LongTail P)
    (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (w : Valid (placed P V h b)) (sw : Stable (placed P V h b))
    (start : Ranked (placed base V h b)) :
    Ranked (placed P V h b) ↔ Roots P V h b ∧ Replays P V h b := by
  constructor
  · intro g
    refine ⟨fun U a=>?_,fun _ _ _ _ a _ _=>(under_rank w sw g a.2.2.2.1).2.2⟩
    obtain ⟨wx,sx,rx⟩ := under_rank w sw g a.2.2.2.1
    exact (root_read hh hb ad a.1 wx sx).mp rx
  rintro ⟨roots,replays⟩
  have ac := acc_transGen_iff.mpr ((ranked_iff_acc v).mp r)
  suffices ∀ X,Acc (Relation.TransGen (StepR rawStep)) X →
      Under P X → LongTail X → Under (placed P V h b) (placed X V h b) →
      Ranked (placed X V h b) from this P ac .self l .self
  intro X ax
  induction ax with
  | intro X _ ih =>
    intro u z d
    obtain ⟨vx,sx,rx⟩ := under_rank v s r u
    obtain ⟨wx,lx⟩ := post w sw d
    have a := assignment hb (show b<b+1 by omega)
    refine (a.action (by simp;omega : (V++[pt h b]).length=b+1-2+1)
      (show 0<h by omega) vx sx rx wx lx).mpr ⟨start,?_⟩
    intro U t vu q vt st rt' low under wt lt _ rz
    have step : Under (placed P V h b) (placed (U++[t]) V h b) := sub d
      (by rw [placed,placed,image_snoc vu];exact under)
    have long := route_long z vx sx rx q
    have atRead : AtRead P V h b U t := ⟨vu,sub u q.under,long,step,rz⟩
    obtain ⟨wt',lt'⟩ := post w sw step
    rw [←image_snoc vu]
    rcases low_row long vu vt st low with e|⟨x,y,a2,xy,yi,e⟩
    · subst t
      exact (root_read hh hb ad vu wt' lt').mpr (roots _ atRead)
    rcases a2.eq_or_lt with rfl|a2
    · subst t
      have br := internal_read hh hb ad vu xy (by omega : y≤U.length) wt' lt'
      apply br.iff_rank.mpr
      intro m
      exact ih _ (q.descend vx sx rx (spread_strict xy vt st rt' _))
        (sub (sub u q.under) (spread_under xy vt _))
        ((long.snoc vu).1.spread xy (by omega) _) (sub step (under_call (br.call m)))
    exact replays U t x y atRead (.inr ⟨a2.le,xy,yi,e⟩) a2

#print axioms placed_pre
#print axioms repeat_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

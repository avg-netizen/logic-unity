import LogicUnity.Lanes.AstraA7.ParamFrames
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open AstraA9 (Book Line Key High w4 w5 w6 w7)
variable {H : Pat} {x y z : ℕ}

/-- Either the link at the lower cut, or the level ending at one of
the cuts, was already present in H and survived every later gate. -/
def Older (H B : Pat) (t : R) :=
  (∃ x,AstraA9.Live H (.link x (cutLo t)) ∧ AstraA9.High (cutLo t+1) B) ∨
  ∃ x y z,(z=cutLo t ∨ (y=cutLo t ∧ z=cutHi t)) ∧
    AstraA9.Live H (.level x y z) ∧ AstraA9.High (z+1) B

theorem older_level (p : Book (H++B)) (lo : 2≤H.length)
    (a : AstraA9.Live (H++B) (.level x y z)) (ey : cutLo t=y) (ez : cutHi t=z)
    (cut : cutLo t≤H.length) : Older H B t := by
  by_cases d : z≤H.length
  · exact .inr ⟨x,y,z,.inr ⟨ey.symm,ez.symm⟩,a.split d⟩
  rcases a.levelInfo p with ⟨_,_,e⟩|⟨U,T,eq,_,k,_,m⟩
  · omega
  have yz := (a.ord p).2
  have link : AstraA9.Live (H++B) (.link x y) := by
    rw [eq]
    exact (m.add (r:=w4 x y z) (show y+1≤z from yz)).more (k.mono (by change y+1≤z+1;omega))
  left
  rw [ey]
  exact ⟨x,link.split (by change y≤_;omega)⟩

theorem older_line (p : Book (H++B)) (lo : 2≤H.length)
    (a : Line (H++B) t) (aim : AstraA9.Live (H++B++[t]) (.aim (H.length+1)))
    (cut : cutLo t≤H.length) : Older H B t := by
  cases a with
  | @entry x y k _ u => exact .inl ⟨x,u.split cut⟩
  | root _ u | node _ u _ _ => exact older_level p lo u rfl rfl cut
  | @pair z i d r =>
    change i≤_ at cut
    rcases aim.last with ⟨born,_⟩|⟨u,_⟩
    · cases born with
      | start m => exact (r.noPoints p m).elim
    · have : H.length+1≤(H++B).length := u.le
      omega

/-- Includes caps even if they delete. The result distinguishes
internal lower cuts from reads back across the fixed aim boundary. -/
theorem first_crossing (u : Under Floor.F (H++B++[t])) (lo : 2≤H.length)
    (aim : AstraA9.Live (H++B++[t]) (.aim (H.length+1))) :
    H.length+1≤cutLo t ∨ Older H B t := by
  by_cases d : H.length+1≤cutLo t
  · exact .inl d
  right
  have g := AstraA9.under_floor _ u
  generalize e : H++B++[t]=Q at g
  cases g with
  | plain q =>
    rw [←e] at q
    obtain ⟨p,l⟩ := q.unsnoc (by simp;omega)
    exact older_line p lo l aim (by omega)
  | @cap U x y z i p ad a =>
    obtain ⟨eq,rfl⟩ := List.append_singleton_inj.mp e
    have zi : z< i := by have : z≤U.length := a.le;omega
    have k : AstraA9.Live (H++B) (.level x y z) := by
      rw [eq]
      apply AstraA9.Live.add
      · exact a.add (show z+1≤ i from zi)
      exact zi
    exact .inr ⟨x,y,z,.inl rfl,k.split (by change z≤_;change ¬_≤z at d;omega)⟩

#print axioms older_level
#print axioms older_line
#print axioms first_crossing
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

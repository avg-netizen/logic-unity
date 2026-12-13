import LogicUnity.Lanes.AstraA7.OrbitAxes
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}
variable {L : List ℕ}

variable {q : ℕ} {A : Row}

theorem grow_sound (p : Flight j q) (u : Flight (j+1) q) (ax : Axes l j L A b)
    (y : levels j l L S) (hi : l.c< i) (low : ∀ x∈L,x< i) (e : l.c+S.length=i) :
    Sound l (S++Stages.block A b i j (q+1)) := by
  obtain ⟨len,bd,_,bi⟩ := ax.data y hi low
  obtain ⟨hb,bc,hc⟩ := l.ord
  rw [Stages.splitLast,←List.append_assoc]
  have r := ((p _ _ _ _ _ ax).more e y).rich
  have h := r.get
  refine ⟨h.head.trans (List.prefix_append ..),?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact h.safe x m
    obtain rfl := List.mem_singleton.mp m
    simp [Stages.pair,suitable];omega
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact h.high x m
    obtain rfl := List.mem_singleton.mp m
    simp [Stages.pair,suitable]
  apply ready_internal r (by change 2≤ i;omega)
  intro V sz v s _
  have ad : (V++S).length+1=i := by rw [List.length_append];omega
  have v' : Valid ((V++S)++Stages.block A b i j (q+1)) := by
    rw [Stages.splitLast,←List.append_assoc,List.append_assoc V S];exact v
  have st := stable_prefix v s (List.prefix_append ..)
  rw [←List.append_assoc V S] at st
  have g := (Stages.grow ad len bd bi (by omega) v' st).2
  have w := (u _ _ _ _ (i+(j+1+q)) (.add i ax)).join (p _ _ _ _ i ax)
    (by rw [Stages.size])
  refine ⟨_,?_,(w.more e y).rich⟩
  rw [Stages.splitLast] at g
  simp only [List.append_assoc] at g ⊢;exact g

theorem flight_step (p : Flight j q) (u : Flight (j+1) q) : Flight j (q+1) := by
  intro l L A b i ax
  refine ⟨by rw [Stages.size];omega,fun o f a t h low S e y=>?_⟩
  rw [stage_map A t]
  exact grow_sound p u (ax.map a) y h (by simpa using low) e

theorem flights (need : ∀ j,2≤j → j≤k → Flight j 0) (bound : j+q≤k) :
    Flight j q := by
  induction q generalizing j with
  | zero =>
    match j with
    | 0 => exact flight_zero
    | 1 => exact flight_one
    | j+2 => exact need _ (by omega) bound
  | succ q ih => exact flight_step (ih (by omega)) (ih (by omega))

theorem start_of_flight (h : Flight 0 k) : Ranked (Stages.startTape k) := by
  have y := h .start [] [0,1] 2 3 .nil
  have r := (y.more (S:=[Stages.pair 0 1 2]) rfl ⟨rfl,seed .start⟩).rich
  have s := (Stages.stages k 0 (by omega)).2
  simp only [Stages.stage,Stages.history,Stages.prev,Stages.left,Stages.a,Nat.zero_mul,
    Nat.add_zero,Nat.sub_zero] at s
  exact r.get.ready s.1 s.2

theorem start_ranked (k) (need : ∀ j,2≤j → j≤k → Flight j 0) :
    Ranked (Stages.startTape k) :=
  start_of_flight (flights need (by omega))

#print axioms grow_sound
#print axioms flight_step
#print axioms flights
#print axioms start_of_flight
#print axioms start_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

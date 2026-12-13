import LogicUnity.Lanes.AstraA7.OrbitTwo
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

variable {A : Row}

inductive Axes (l : Site) : ℕ → List ℕ → Row → ℕ → Prop
  | nil : Axes l 0 [] [l.h,l.b] l.c
  | add {j : ℕ} {L : List ℕ} {A : Row} {b : ℕ} (i : ℕ) : Axes l j L A b → Axes l (j+1) (i::L) (A++[b]) i

theorem Axes.map (p : Axes l j L A b) (a : Across l o f) :
    Axes o j (L.map f) (A.map f) (f b) := by
  induction p with
  | nil => simp [a.h,a.b,a.c];exact .nil
  | add i _ ih => rw [List.map_append];exact .add _ ih

theorem Axes.data (p : Axes l j L A b) (y : levels j l L S)
    (h : l.c< i) (low : ∀ u∈L,u< i) :
    A.length=j+2 ∧ (∀ u∈A,u<b) ∧ l.c≤b ∧ b< i := by
  induction p generalizing S i with
  | nil =>
    obtain ⟨a,u,_⟩ := l.ord
    simp;omega
  | @add j L A b d _ ih =>
    obtain ⟨u,v,_,_,_,_,k,_⟩ := y
    obtain ⟨a,w,_,e⟩ := ih k u v
    refine ⟨by simp [a],?_,u.le,low _ (by simp)⟩
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact (w _ m).trans e
    rwa [List.mem_singleton.mp m]

theorem stage_map (A : Row) (a : Tail i f) (j q) :
    tr f (Stages.block A b i j q)=Stages.block (A.map f) (f b) (f i) j q := by
  have seg (c : ℕ) (t : Tail c f) (m : ℕ) :
      (List.range' c m).map f=List.range' (f c) m := by
    rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map]
    exact List.map_congr_left (fun _ _=>t.add _)
  have even : tr f (Stages.evens A b i j)=Stages.evens (A.map f) (f b) (f i) j := by
    unfold tr Stages.evens
    rw [List.map_map]
    apply List.map_congr_left
    intro m _
    simp [Stages.face,mapRow,List.map_take,seg _ a]
  have pairs : tr f (Stages.pairs b i (i+j+1) q)=Stages.pairs (f b) (f i) (f i+j+1) q := by
    unfold tr Stages.pairs
    have t := a.after (show i≤ i+j+1 by omega)
    rw [←a.add j,←(a.after (show i≤ i+j by omega)).add,←seg _ t,List.map_map,List.map_map]
    apply List.map_congr_left
    intro m u
    have r := a.after (show i≤m by obtain ⟨_,_,rfl⟩ := List.mem_range'.mp u;omega)
    simp [Stages.pair,mapRow,r.add]
  rw [Stages.block,Stages.block,tr_add,even]
  exact congrArg (_++·) (congrArg₂ List.cons (by simp [mapRow,Stages.cap,seg _ a]) pairs)

def Flight (j q : ℕ) := ∀ l L A b i,Axes l j L A b →
  Allows (levels j) l L i (Stages.block A b i j q)

theorem flight_zero : Flight 0 0 := by
  intro l L A b i p
  cases p
  exact root l 0 [] i

theorem flight_one : Flight 1 0 := by
  intro l L A b i p
  cases p with
  | add h u => cases u;exact read_cap l 1 _ i []

#print axioms Axes.map
#print axioms Axes.data
#print axioms stage_map
#print axioms flight_zero
#print axioms flight_one
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

import LogicUnity.Lanes.AstraA7.OrbitFlight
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

theorem Allows.follow (p : Allows (levels n) l L i D) (q : Allows (levels n) l L j E)
    (ad : i+D.length=j) : Allows (levels n) l L i (D++E) := by
  refine ⟨by simp;have := p.1;omega,fun o f a t h low S e y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have u : f i+D.length=f j := by rw [←t.add,ad]
  exact q.2 _ _ a (t.after (by omega)) (by omega)
    (by intro x m;have := low _ m;omega) _ (by rw [List.length_append,tr_len];omega)
    ((p.map a t).more e y)

theorem allows_block (n) (m : i∈L) (d : Block arena l i j D) :
    Allows (levels n) l L j D := by
  refine ⟨d.1,fun o f a t _ low S e y=>?_⟩
  have u : f i∈L.map f := List.mem_map_of_mem m
  exact (y.receive u e (d.map ⟨t,a,(y.source u).1,low _ m⟩)).get

inductive Role where
  | book
  | block (i j : ℕ)
  | layer (L : List ℕ) (i : ℕ)

open Role (book block layer)

/-- Three syntactic judgments. A book starts at row two. A block reads
the aim i at address j. A layer has the listed aims available. -/
inductive Script : Role → Pat → Prop
  | seed : Script book [Stages.pair 0 1 2]
  | extend {S T : Pat} : Script book S → Script (.layer [] (2+S.length)) T → Script book (S++T)
  | node {i j : ℕ} : Script (.block i j) [rowNode .start i j]
  | child {i j : ℕ} {D E : Pat} : Script (.block i j) D → Script (.block j (j+D.length)) E → Script (.block i j) (D++E)
  | replay {i j : ℕ} {D S : Pat} : 2< i → i<j → Script (.block i j) D → Script book S →
      Script (.block i j) (D++tr (substAt .start i j (j+D.length)) S)
  | root {i : ℕ} {L : List ℕ} : Script (.layer L i) [rowRoot .start i]
  | pair {i : ℕ} {L : List ℕ} : Script (.layer L i) (duo .start i)
  | read {i j : ℕ} {L : List ℕ} {D : Pat} : i∈L → Script (.block i j) D → Script (.layer L j) D
  | cap {i j : ℕ} {L : List ℕ} {D : Pat} : Script (.block i j) D →
      Script (.layer (i::L) j) (D++[capRow .start i j (j+D.length)])
  | face {i j k : ℕ} {L : List ℕ} {D : Pat} : Script (.block j k) D →
      Script (.layer (j::i::L) k) (D++[faceRow .start i j k (k+D.length)])
  | ribbon {i j k m : ℕ} {T : Pat} : 2< i → Script (.layer [i] j) T → k=j+T.length →
      Script (.layer [i] j) (T++([rowNode .start j k,faceRow .start i j k (k+1)]++
        groupRows j k (k+1) m))
  | seq {i : ℕ} {L : List ℕ} {E T : Pat} : Script (.layer L i) T → Script (.layer L (i+T.length)) E → Script (.layer L i) (T++E)
  | nest {i : ℕ} {L : List ℕ} {E T : Pat} : Script (.layer L i) T → Script (.layer (i::L) (i+T.length)) E →
      Script (.layer L i) (T++E)

def Means : Role → Pat → Prop
  | .book,S => Rich .start S
  | .block i j,D => Block arena Site.start i j D
  | .layer L i,T => Allows (levels L.length) .start L i T

theorem Script.sound {a : Role} (p : Script a S) : Means a S := by
  induction p with
  | seed => exact Orbit.seed .start
  | extend _ _ r t => exact ((show Layer .start _ _ _ from t).more rfl ⟨rfl,r⟩).rich
  | node => exact site_node .start _ _
  | child _ _ d e => exact Orbit.child arena_per d e rfl
  | replay hi ij _ _ d s => exact Rich.replay s hi ij d rfl
  | root => exact Orbit.root .start _ _ _
  | pair => exact Orbit.pair .start _ _ _
  | read u _ d => exact allows_block _ u d
  | cap _ d => exact (Orbit.cap .start _ _ _ _ _).bind d rfl
  | face _ d => exact (face_action .start _ _ _ _ _ _).bind d rfl
  | ribbon hi _ e t =>
    let x : Mark := ⟨.start,_,hi⟩
    exact mark_child (x:=x) t (ribbon_block x _ _ _) e.symm
  | seq _ _ s t => exact Allows.follow s t rfl
  | nest _ _ s t => exact Allows.join t s rfl

theorem script_ranked (p : Script .book S) (v : Valid (firstRow++S))
    (s : Stable (firstRow++S)) : Ranked (firstRow++S) :=
  (Rich.get p.sound).ready v s

#print axioms Allows.follow
#print axioms allows_block
#print axioms Script.sound
#print axioms script_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

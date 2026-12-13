import LogicUnity.Lanes.AstraA7.RepeatMixed
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem rank_stem (hh : 3<h) (ad : P.length+1=h) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D)) (a : Stem h (h+1) c S)
    (v : Valid (host P h++D++S)) (s : Stable (host P h++D++S)) :
    Ranked (host P h++D++S) := by
  have p := List.prefix_append (host P h++D) S
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts p
    (by change 2≤_;simp [host];omega)) p
  have l := stable_prefix v s p
  have y := enclosed_good hh (by omega) (by simp [host];omega) z w l rd
  have pre : P <+: host P h++D := (List.prefix_append ..).trans (List.prefix_append ..)
  have r := (under_rank w l rd (.pre .self pre (List.prefix_of_prefix_length_le w.starts pre
    (by change 2≤_;omega)))).2.2
  simp only [host,List.append_assoc] at v s ⊢
  exact ((strong_root hh).child (a.get y eq) hh rfl).apply ad v s r

def Split (h c j : ℕ) (S : Pat) :=
  ∃ A B,S=A++B ∧ c+A.length=j ∧ Stem h (h+1) c A ∧ Layer h (h+1) c j B

theorem Split.point (a : Split h c j S) :
    Stem h (h+1) c (S++[pointRow h (h+1) c j (c+S.length)]) := by
  obtain ⟨A,B,rfl,e,x,y⟩ := a
  rw [List.append_assoc]
  exact (y.point (by simp;omega)).get x e

theorem group_split (h c k) :
    Split h c (c+1) ([Stages.pair h (h+1) c]++groupRows h (h+1) c k) :=
  ⟨_,_,rfl,rfl,leading _ _ _,group_layer _ _ _ _⟩

theorem mixed_of_split (hh : 3<h) (ad : P.length+1=h) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D)) (a : Split h c j S)
    (u : Under Floor.F (host P h++D++S++[pointRow h (h+1) c j (c+S.length)])) :
    Mixed (host P h++D++S++tr (action h (h+1) (c+S.length) j) D) (host P h++D++S) j := by
  have br := six_branch (S:=S) hh ad eq z rd u
  have g := AstraA9.under_floor _ u
  have v := g.valid
  have s := g.stable
  have r := br.iff_rank.mp (by
    rw [List.append_assoc (host P h++D)] at v s ⊢
    exact rank_stem hh ad eq z rd a.point v s) 0
  have gx := AstraA9.under_floor _ (sub u (under_call (br.call 0)))
  exact fun _ _ _ _ under=>(under_rank gx.valid gx.stable r under).2.2

def Remaining (P : Pat) (h : ℕ) :=
  ∀ U p,ReadyAt P h U p → ∀ (D : Pat) c,
    h+1+D.length=c → 1<D.length → Enclosed h (h+1) D →
    Ranked (host P h++D) →
    let S := body h (h+1) c U
    let i := c+S.length
    let j := c+(p-2)
    let Z := host P h++D++S
    Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c j i]) →
      ¬ Split h c j S → Mixed (Z++tr (action h (h+1) i j) D) Z j

theorem floor_remaining : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Remaining (Floor.bare (n+1)) (5+2*n) := by
  rw [floor_interleaved]
  constructor
  · intro t n r U p a D c eq big z rd S i j Z rz u _
    exact t n r U p a D c eq big z rd rz u
  intro t n r U p a D c eq big z rd S i j Z rz u
  by_cases x : Split (5+2*n) c j S
  · exact mixed_of_split (by omega) (bare_call n).1 eq z rd x u
  exact t n r U p a D c eq big z rd rz u x

#print axioms rank_stem
#print axioms Split.point
#print axioms group_split
#print axioms mixed_of_split
#print axioms floor_remaining
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

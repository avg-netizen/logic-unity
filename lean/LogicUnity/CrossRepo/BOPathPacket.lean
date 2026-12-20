import LogicUnity.CrossRepo.DotConeDescentLeaf
import LogicUnity.CrossRepo.BOErasedGain
import LogicUnity.CrossRepo.BOGainLimit

/-!
# Closure of the compact packets under deletion-free descent

Use the full scoped grammar, including the positions within a
chain of transient calls. The same property holds above any frozen
stable prefix, and passes through the two actual moves opening each
new bare pair.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}

open DotConeForest (Packet)
open RawFrozenSuffixCopy

def NoDel (P : Pat) := ∀ ⦃Q⦄, Reaches P Q → Raw.case Q ≠ .del

theorem NoDel.here (p : NoDel P) : Raw.case P ≠ .del := p (.refl P)
theorem NoDel.reached (p : NoDel P) (e : Reaches P Q) : NoDel Q :=
  fun _ r => p (e.trans r)
theorem NoDel.child (p : NoDel P) (e : rawStep P i = some Q) : NoDel Q :=
  p.reached (.call ⟨i,e⟩)

theorem start (h : Raw.case P ≠ .del)
    (step : ∀ ⦃i Q⦄, rawStep P i = some Q → NoDel Q) : NoDel P := by
  intro Q q
  cases q with
  | refl => exact h
  | tail r e =>
    obtain ⟨i,k⟩ := e
    exact step k r

theorem noDel_move (tag : Raw.case P = .M) (e : M P = some Q) (p : NoDel Q) :
    NoDel P := by
  apply start (by rw [tag];decide)
  intro i R w
  have a : i=0 ∧ Q=R := by simpa [rawStep,tag,e] using w
  exact a.2 ▸ p

open DotConeForest in
theorem packet_here (p : Packet P) : Raw.case P ≠ .del := by
  intro h
  obtain ⟨k,t,ok,w⟩ := p
  cases k with
  | succ k => simp [moves,h] at w
  | zero =>
    have eq : P=t.rows := Option.some.inj w
    subst P
    rcases t.classify (fs:=[]) (own:=none) ok (fun _ r=>r.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,m⟩ | ⟨f,l⟩
    · exact (by decide : Raw.case (Term.nil : Roots).rows ≠ .del) h
    · rw [(root_leaf_case i).1] at h
      contradiction
    · obtain ⟨k,pos,mv⟩ := m.raw Placed.root ok (stable_of_local (by decide) : Stable base)
      rw [←rows_eq,←rows_eq] at mv
      cases k with
      | zero => omega
      | succ k => simp [moves,h] at mv
    · rw [(positive_or_zero_limit l ok).1] at h
      contradiction

theorem noDel_packet (p : Packet P) : NoDel P := fun _ q => packet_here (p.reached q)

theorem noDel_compact (n : ℕ) : NoDel (BOGainLimit.compact n) :=
  noDel_packet (Packet.compact n)

theorem noDel_inflate (u : Valid U) (s : Stable U) (p : NoDel U)
    (v : Valid (base++D)) (iso : Isolated D) (c : NoDel (base++D)) :
    NoDel (inflate U D) := by
  suffices aux : ∀ {Q W}, Reaches W Q → ∀ D, W = inflate U D →
      Valid (base++D) → Isolated D → NoDel (base++D) → Raw.case Q ≠ .del
      from by
        intro Z e
        exact aux e D rfl v iso c
  intro Q W e
  induction e with
  | refl =>
    rintro D rfl w h d
    by_cases z : D=[]
    · subst D
      simpa [inflate,Lift] using p.here
    rw [same_case_above u w h z]
    exact d.here
  | tail r step ih =>
    rintro D rfl w h d
    by_cases z : D=[]
    · subst D
      have t : inflate U [] = U := by simp [inflate,Lift]
      rw [t] at step
      exact p ((Reaches.call step).trans r)
    obtain ⟨i,k⟩ := step
    obtain ⟨out,f,g,b⟩ := raw_step_at_cut u s w h z i
    cases out with
    | none => rw [g] at k; contradiction
    | some A =>
      have q : rawStep (base++D) i = some (base++A) := f
      exact ih A (Option.some.inj (k.symm.trans g)) (raw_call_valid w q) (b _ rfl) (d.child q)


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.noDel_move
#print axioms LogicUnity.CrossRepo.BOPath.packet_here
#print axioms LogicUnity.CrossRepo.BOPath.noDel_packet
#print axioms LogicUnity.CrossRepo.BOPath.noDel_compact
#print axioms LogicUnity.CrossRepo.BOPath.noDel_inflate


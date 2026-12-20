import LogicUnity.CrossRepo.BOPathProjectionBurst
import LogicUnity.CrossRepo.RawCompletionCost

/-!
# Finite shape bounds before M

The number of rows can grow without bound. Each predecessor signature
is still the signature of one of the starting addresses.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open RawAncestrySignatures RawOrderedCopy RawCompletionCost RawStableSweep
open RawCompletionLocality RawPersistentPrefix RawStablePrefixAccess
open RawStableCopy Relation
variable {d h u z p q : ℕ} {r r' : Row × ℕ}

def depth (P : Pat) (p : ℕ) := (signature P p).length

structure Profile (P : Pat) (d n : ℕ) : Prop where
  chain : ∀ p,p≤P.length → depth P p≤d
  width : ∀ r∈P,r.1.length≤n

@[simp] theorem depth_zero (P : Pat) : depth P 0=0 := by simp [depth,signature_zero]

theorem depth_pred (v : Valid P) (a : 0<p) (b : p≤P.length) :
    depth P p=depth P (predecessor P p)+1 := by
  rw [depth,signature_succ P a (predecessor_lt v a b),List.length_cons]
  rfl

theorem depth_le (v : Valid P) (p : ℕ) (t : p≤P.length) : depth P p≤p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases a : p=0
    · simp [a]
    have l := Nat.pos_of_ne_zero a
    have g := predecessor_lt v l t
    rw [depth_pred v l t]
    exact Nat.succ_le_of_lt ((ih _ g (g.le.trans t)).trans_lt g)

theorem basic_profile (v : Valid P) : Profile P P.length (P.length+2) := by
  refine ⟨fun p t=>(depth_le v p t).trans t,?_⟩
  intro r h
  obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp h
  exact (width_bound (v.rows i t)).trans (by omega)

theorem Profile.from (h : Profile P d n) (v : Valid P) (w : Valid Q)
    (m : From Q P) : Profile Q d n := by
  constructor
  · intro p t
    obtain ⟨q,l,e⟩ := m p t
    exact (congrArg List.length e).trans_le (h.chain _ l)
  intro r k
  obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp k
  obtain ⟨q,l,e⟩ := m (i+1) t
  rw [signature_succ Q (Nat.succ_pos i) (predecessor_lt w (Nat.succ_pos _) t)] at e
  have pos : 0<q := Nat.pos_of_ne_zero fun a=>by simp [a,signature_zero] at e
  rw [signature_succ P pos (predecessor_lt v pos l)] at e
  have f := congrArg Prod.fst (List.cons.inj e).1
  have j : q-1<P.length := by omega
  change (Q.getD i ([],0)).1.length=(P.getD (q-1) ([],0)).1.length at f
  rw [List.getD_eq_getElem _ _ t,List.getD_eq_getElem _ _ j] at f
  exact f.trans_le (h.width _ (List.getElem_mem j))

theorem before_from (v : Valid P) (e : ReflTransGen BeforeM Q P) : From Q P := by
  induction e with
  | refl => exact fun p h=>⟨p,h,rfl⟩
  | tail _ a ih =>
    have m := no_M_step_from v a.1 a.2
    obtain ⟨⟨_,u⟩,_⟩ := a
    exact m.trans (ih (raw_call_valid v u))

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.depth_pred
#print axioms LogicUnity.CrossRepo.BOPath.Projection.depth_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.basic_profile
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Profile.from
#print axioms LogicUnity.CrossRepo.BOPath.Projection.before_from

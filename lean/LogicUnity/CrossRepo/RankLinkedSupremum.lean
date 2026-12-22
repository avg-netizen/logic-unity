import LogicUnity.CrossRepo.RankLinkedIndex

/-!
# Fixed points at each width

No rank existence assumption enters the supremum of the actually ranked
linked tapes. The comparison to all stable tapes is isolated at the end.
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

open Order (IsNormal)

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)

def Width (n : ℕ) (W : Pat) := ∀ r ∈ W, r.1.length ≤ n

def ranks (n : ℕ) : Set O := {a | ∃ W, Tape W a ∧ Width n W}

noncomputable def linkedSup (n : ℕ) : O := sSup (ranks n)

theorem upper (n : ℕ) : stableSup ∈ upperBounds (ranks n) :=
  fun _ ⟨_,k,_⟩ => BOPath.Projection.stable_le k.valid k.stable k.rank

theorem le_linkedSup (h : a ∈ ranks n) : a ≤ linkedSup n :=
  le_csSup ⟨_,upper n⟩ h

theorem core_mem (h : 6 ≤ n) : coreBound ∈ ranks n :=
  ⟨_,ofBlock factor_block,fun r m => (RoadRankB.factor_len r m).trans h⟩

theorem next_eps (h : 6 ≤ n) (m : a ∈ ranks n) :
    ∃ e ∈ ranks n, a < e ∧ (ω:O)^e = e := by
  by_cases l : ω ≤ a
  · obtain ⟨W,k,w⟩ := m
    refine ⟨endHeight a,⟨_,k.advance l,?_⟩,over_base (one_lt_omega0.trans_le l),?_⟩
    · intro r m
      simp only [Product.advance, closeAt, List.mem_append, List.mem_singleton] at m
      rcases m with (m | rfl) | rfl
      · exact w r m
      · exact (show (BOGainMultiplication.stub (slot W)).1.length ≤ 6 by
          simp [BOGainMultiplication.stub]).trans h
      · exact (RoadRankB.node_len _ _).trans h
    · rw [end_spec l]
      exact nfp_fp (isNormal_opow one_lt_omega0) _
  · exact ⟨_,core_mem h,(not_le.mp l).trans ((omega0_lt_epsilon 0).trans Series.core_large),
      core_power⟩

theorem below_eps (h : 6 ≤ n) (l : α < linkedSup n) :
    ∃ e ∈ ranks n, α < e ∧ (ω:O)^e = e := by
  obtain ⟨c,m,a⟩ := exists_lt_of_lt_csSup ⟨_,core_mem h⟩ l
  obtain ⟨e,k,b,p⟩ := next_eps h m
  exact ⟨e,k,a.trans b,p⟩

theorem lt_linkedSup (h : 6 ≤ n) (m : a ∈ ranks n) : a < linkedSup n := by
  obtain ⟨e,k,l,_⟩ := next_eps h m
  exact l.trans_le (le_linkedSup k)


theorem linked_eq (h : 6 ≤ n) : ranks n = linkedNarrow n := by
  ext a
  constructor
  · rintro ⟨W,t,w⟩
    refine ⟨W,t.linked,t.valid,t.stable,?_,t.rank⟩
    intro r m
    exact (List.mem_append.mp m).elim (fun p=>(RoadRankB.stem_len r p).trans h) (w r)
  rintro ⟨W,l,v,s,w,r⟩
  exact ⟨W,⟨l,v,s,r⟩,fun t m=>w t (List.mem_append_right _ m)⟩

theorem linked_le (h : 6 ≤ n) : linkedSup n ≤ narrowSup n := by
  unfold linkedSup
  rw [linked_eq h]
  apply csSup_le_csSup' ⟨_,narrow_upper n⟩
  rintro a ⟨W,_,v,s,w,r⟩
  exact ⟨_,v,s,w,r⟩

theorem narrow_eq (h : 6 ≤ n) (r : LinkedRankedAt n) :
    narrowSup n = linkedSup n := by
  rw [narrowSup_eq h r,linkedSup,linked_eq h]

theorem Tape.nonempty_eps (h : Tape U z) (p : (ω:O)^z = z) : 0<U.length := by
  by_contra! k
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero k)
  exact (one_lt_eps p).ne' (hasRankRaw_unique h.rank empty.rank)

theorem Steps.add_mem (s : Steps T F) (wT : Wide n T)
    (r : F a ∈ ranks n) (l : 1 < F a) (k : b ∈ ranks n) : F (a+b) ∈ ranks n := by
  obtain ⟨U,u,w⟩ := r
  obtain ⟨V,v,f⟩ := k
  have p : 0<U.length := by
    by_contra! q
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero q)
    exact l.ne' (hasRankRaw_unique u.rank empty.rank)
  refine ⟨_,s.index v u p,?_⟩
  intro r m
  rcases List.mem_append.mp m with m|m
  · exact w r m
  rcases List.mem_append.mp m with m|m
  · exact wT _ r m
  obtain ⟨t,i,rfl⟩ := List.mem_map.mp m
  simpa only [mapRow,List.length_map] using f t i

theorem Steps.fixed (h : 6 ≤ n) (s : Steps T F) (wT : Wide n T)
    (r : F a ∈ ranks n) (l : 1 < F a) : F (linkedSup n) = linkedSup n := by
  refine le_antisymm ?_ s.normal.strictMono.le_apply
  unfold linkedSup
  rw [s.normal.map_sSup ⟨_,core_mem h⟩ ⟨_,upper n⟩]
  apply csSup_le'
  rintro _ ⟨b,k,rfl⟩
  exact (s.normal.monotone (show b ≤ a+b from le_add_self)).trans (le_linkedSup (s.add_mem wT r l k))

theorem Kernel.fixed (h : 6 ≤ n) (s : Kernel T F) (wT : Wide n T) :
    F (linkedSup n) = linkedSup n := by
  obtain ⟨U,t,w⟩ := core_mem h
  obtain ⟨a,j⟩ := (next_spec s.normal coreBound).1.2
  apply s.steps.fixed (a:=a) h wT _ (one_lt_eps (s.eps a))
  rw [j]
  refine ⟨_,s.step t core_power (t.nonempty_eps core_power),?_⟩
  intro r m
  exact (List.mem_append.mp m).elim (w r) (wT _ r)

theorem epsilon_fixed (h : 6 ≤ n) : ε_ (linkedSup n) = linkedSup n :=
  eps_kernel.fixed h (wide_eps h)

theorem narrow_fixed (h : 6 ≤ n) (r : LinkedRankedAt n) (s : Kernel T F) (wT : Wide n T) :
    F (narrowSup n) = narrowSup n := by
  rw [narrow_eq h r]
  exact s.fixed h wT

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.upper
#print axioms LogicUnity.CrossRepo.RankLinked.le_linkedSup
#print axioms LogicUnity.CrossRepo.RankLinked.core_mem
#print axioms LogicUnity.CrossRepo.RankLinked.next_eps
#print axioms LogicUnity.CrossRepo.RankLinked.below_eps
#print axioms LogicUnity.CrossRepo.RankLinked.lt_linkedSup
#print axioms LogicUnity.CrossRepo.RankLinked.linked_eq
#print axioms LogicUnity.CrossRepo.RankLinked.linked_le
#print axioms LogicUnity.CrossRepo.RankLinked.narrow_eq
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.nonempty_eps
#print axioms LogicUnity.CrossRepo.RankLinked.Steps.add_mem
#print axioms LogicUnity.CrossRepo.RankLinked.Steps.fixed
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.fixed
#print axioms LogicUnity.CrossRepo.RankLinked.epsilon_fixed
#print axioms LogicUnity.CrossRepo.RankLinked.narrow_fixed

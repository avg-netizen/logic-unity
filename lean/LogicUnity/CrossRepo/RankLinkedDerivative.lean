import LogicUnity.CrossRepo.RankLinkedReflection

/-!
# A uniform derivative operator for all linked tapes

Reusing an entire tape as its own increment implements the walk to
the next fixed point. The entry construction handles an arbitrary
epsilon rank outside the original range.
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
open RoadRankA TailOp
open OpusRankWidthMove (itr itr_zero itr_pos itr_large mvRows mvOp mvRows_len mv_lift op_eq mv_node)
variable {Φ : TailOp} {γ : O}

theorem transient (h : Tape U a) (t : Upper r) (v : RowAt (slot U) r)
    (s : Stable (stem++U++[r])) (cp : copied (stem++U++[r])=some P)
    (u : Stable P) (q : HasRankRaw P b) : Tape (U++[r]) b := by
  have g : Raw.case (stem++U++[r])=.M := by
    have z : (stem++U++[r]).length≠2 := by simp;omega
    rw [Raw.case,if_neg z,cp,if_neg (by simp)]
    obtain ⟨xs,m⟩ := r
    rw [kind_concat (by simp;omega)]
    have neg : xs.take 3 ≠ [0,1,2] := by
      intro e
      have a := t.1 0 (List.mem_of_mem_take (show 0∈xs.take 3 by simp [e]))
      omega
    simp [neg]
  have m := M_of_triv cp (fun r j z=>by simpa using u [] r j z)
  have d := HasRankRaw.trans g m q

  refine ⟨Linked.cat.mpr ⟨h.linked,?_⟩,?_,?_,?_⟩
  · intro i k;obtain rfl := List.mem_singleton.mp k; exact .upper t
  · rw [←List.append_assoc]
    exact valid_snoc h.valid v
  · rwa [←List.append_assoc]
  · rwa [←List.append_assoc]

theorem Steps.feed_rank (s : Steps T F) (h : Tape U (F a)) (l : 0<U.length) :
    Tape (U++feed T (slot U)) (F (a+F a)) := by
  have g := slot_gt l
  have n := s.pos g
  have k := s.step h l
  have e : slot U < slot (U++T (slot U)) := by rw [slot_add];omega
  have w := s.index h h l
  rw [place_at] at w
  have cp := copy_back h.valid k.valid l n
  rw [←as_layer] at cp
  rw [Product.feed,←List.append_assoc,←slot_add]
  exact transient k (back_upper g e) (back_at g e)
    (back_stable l k.stable (s.head _ g) _) cp w.stable w.rank

theorem Steps.feeds (s : Steps T F) (h : Tape U (F a)) (l : 0<U.length) (n : ℕ) :
    Tape (sequence U (feed T (slot U)) n) (F (walkIndex F a n)) := by
  induction n with
  | zero => rw [sequence_zero];exact h
  | succ n ih =>
    rw [s.toSegment.feed.repeat_step l,walk_next]
    exact s.feed_rank ih (by simp only [Product.sequence,List.length_append];omega)

theorem Steps.upgrade (s : Steps T F) (e : EpsilonRange F) :
    Steps (Product.upgrade T) (deriv F) := by
  refine ⟨s.toSegment.feed.cap,isNormal_deriv F,?_⟩
  intro U a h l
  have u : Tape U (F (deriv F a)) := by rwa [deriv_fp s.normal]
  have limit : (⨆ m : ℕ, F (walkIndex F (deriv F a) (2^(m+1))))=deriv F (a+1) := by
    rw [dyadic_subseq (f:=fun n=>F (walkIndex F (deriv F a) n))
      (s.normal.monotone.comp (e.strict _).monotone),←s.normal.map_iSup bddAbove_of_small,
      e.fix s.normal,deriv_fp s.normal]
  rw [Product.upgrade,cap_eq,←limit]
  exact Tape.close (s.feed_rank u l) (s.toSegment.feed.pos (slot_gt l))
    (fun m=>s.feeds u l (2^(m+1)))

structure Entry (T : ℕ → Pat) (F : O → O) (z : O) : Prop extends Steps T F where
  below : z < F 0
  enter : ∀ ⦃U⦄, Tape U z → 0<U.length → Tape (U++T (slot U)) (F 0)

theorem Entry.prepend_step (s : Entry T F z) : Steps T (prepend z F) := by
  refine ⟨s.toSegment,prepend_normal s.normal s.below,?_⟩
  intro U a h l
  obtain rfl|⟨i,rfl⟩ := zero_or_tail a
  · rw [prepend_zero] at h
    rw [zero_add,show (1:O)=1+0 by simp,prepend_tail]
    exact s.enter h l
  rw [prepend_tail] at h
  rw [add_assoc,prepend_tail]
  exact s.step h l

theorem Steps.enter_deriv (s : Steps T F) (e : EpsilonRange F)
    (h : Tape U (F 0)) (l : 0<U.length) : Tape (U++Product.upgrade T (slot U)) (deriv F 0) := by
  have limit : (⨆ m : ℕ,F (walkIndex F 0 (2^(m+1))))=deriv F 0 := by
    rw [dyadic_subseq (f:=fun n=>F (walkIndex F 0 n))
      (s.normal.monotone.comp (e.strict _).monotone),←s.normal.map_iSup bddAbove_of_small,
      first_walk s.normal e,deriv_fp s.normal]
  rw [Product.upgrade,cap_eq,←limit]
  exact Tape.close (s.feed_rank h l) (s.toSegment.feed.pos (slot_gt l))
    (fun m=>s.feeds h l (2^(m+1)))

theorem Entry.derivative (s : Entry T F z) (e : EpsilonRange F) (w : (ω:O)^z=z) :
    Entry (upgrade T) (deriv F) z := by
  refine ⟨s.toSteps.upgrade e,s.below.trans_le
    ((s.normal.monotone zero_le).trans_eq (deriv_fp s.normal _)),?_⟩
  intro U h l
  rw [←first_deriv s.normal e s.below w]
  exact s.prepend_step.enter_deriv (e.prepend w) (by rwa [prepend_zero]) l

theorem Kernel.above (s : Kernel T F) (z : O) (r : (ω:O)^z=z) :
    ∃ G, Entry T G z ∧ EpsilonRange G ∧ Tail F G z := by
  have p := next_spec s.normal z
  obtain ⟨a,w⟩ := p.1.2
  let G (x : O) := F (a+x)
  have g : G 0=nextOf F z := by simpa [G] using w
  have u : IsNormal G := s.normal.comp (isNormal_add_right a)
  have q := s.steps
  refine ⟨G,⟨⟨s.toSegment,u,?_⟩,p.1.1.trans_eq g.symm,?_⟩,fun _=>s.eps _,?_⟩
  · intro U b h l
    unfold G at *
    rw [←add_assoc]
    exact q.step h l
  · intro U h l
    rw [g]
    exact s.step h r l
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(p.1.1.trans_eq g.symm).trans_le (u.monotone zero_le),_,rfl⟩
  rintro ⟨l,x,rfl⟩
  have d := s.normal.strictMono.le_iff_le.mp (w.trans_le (p.2 ⟨l,_,rfl⟩))
  exact ⟨x-a,by unfold G;rw [Ordinal.add_sub_cancel_of_le d]⟩

theorem Kernel.derivative (s : Kernel T F) : Kernel (upgrade T) (deriv F) := by
  refine ⟨s.toSegment.feed.cap,isNormal_deriv _,s.eps.derive s.normal,?_⟩
  intro U z h e l
  obtain ⟨G,v,q,t⟩ := s.above z e
  have r : Tail (deriv F) (deriv G) z := by
    intro x
    rw [mem_range_deriv v.normal,mem_range_deriv s.normal]
    exact t.fixed s.normal v.normal s.eps
  rw [next_tail (isNormal_deriv _) (isNormal_deriv _) r]
  exact (v.derivative q e).enter h l

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.transient
#print axioms LogicUnity.CrossRepo.RankLinked.Steps.feed_rank
#print axioms LogicUnity.CrossRepo.RankLinked.Steps.feeds
#print axioms LogicUnity.CrossRepo.RankLinked.Steps.upgrade
#print axioms LogicUnity.CrossRepo.RankLinked.Entry.prepend_step
#print axioms LogicUnity.CrossRepo.RankLinked.Steps.enter_deriv
#print axioms LogicUnity.CrossRepo.RankLinked.Entry.derivative
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.above
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.derivative

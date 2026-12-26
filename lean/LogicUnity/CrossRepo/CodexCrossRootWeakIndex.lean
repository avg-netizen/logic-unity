import LogicUnity.CrossRepo.CodexCrossRootInsertion

/-!
# CROSS-ROOT. Index substitutions on linked words with idle rows

A valid, stable, ranked linked word may reach a deletion. We transfer
index substitution through this case as well. The argument adapts the
layer induction of RoadCrossRootStandIns and the uniform induction over
host blocks in BOPathIndexAction.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

theorem weak_omega (h : Weak U x) (l : 0 < U.length) : ω ≤ x := by
  obtain _|⟨t,U⟩ := U
  · simp at l
  obtain rfl := Entry.first_row h.linked h.valid
  have r := RawStablePrefixAccess.complete_prefix_reached h.valid h.stable ⟨_,h.rank⟩
    (show 2 ≤ (stem++[nodeRow 3 4]).length by decide) (by simp; omega)
  change Reaches _ ((stem++([nodeRow 3 4]++U)).take (stem++[nodeRow 3 4]).length) at r
  rw [← List.append_assoc,List.take_left] at r
  obtain ⟨y,k,t⟩ := reach_rank r h.rank
  exact (hasRankRaw_unique OutsideFour.one_block.rank t).trans_le k

theorem weak_jump (h : Weak U x) (l : 0 < U.length) :
    Weak (Product.advance U) (endHeight x) := by
  have o := weak_omega h l
  rw [← OutsideFour.lim_self o]
  exact step_stub.close h (one_lt_omega0.trans_le o) l

def WeakActs (T : ℕ → Pat) (F : O → O) (b : O) :=
  ∀ ⦃U : Pat⦄ ⦃a : O⦄, Weak U (F a) → 0 < U.length → Weak (U++T (slot U)) (F (a+b))

structure WeakAdvances (T : ℕ → Pat) (F : O → O) : Prop extends Segment T where
  normal : Order.IsNormal F
  step : WeakActs T F 1

theorem weak_close (s : Segment T) (r : WeakActs T F b) (v : Order.IsNormal F)
    (h : Weak U (F a)) (l : 0 < U.length) :
    Weak (closeAt U (T (slot U))) (F (a+b*ω)) := by
  have rep (n : ℕ) : Weak (Product.sequence U (T (slot U)) n) (F (a+b*(n : O))) := by
    induction n with
    | zero => simpa [sequence_zero] using h
    | succ n ih =>
      rw [s.repeat_step l,Nat.cast_succ,mul_add_one,←add_assoc]
      exact r ih (by simp only [Product.sequence,List.length_append]; omega)
  have d : (⨆ m : ℕ, F (a+b*((2^(m+1) : ℕ) : O))) = F (a+b*ω) := by
    rw [dyadic_subseq (f:=fun n : ℕ => F (a+b*(n : O))) (by
      intro i j e
      exact v.monotone ((isNormal_add_right _).monotone
        (mul_le_mul_right (by exact_mod_cast e) _)))]
    rw [←v.map_iSup bddAbove_of_small,←Ordinal.add_iSup,←Ordinal.mul_iSup,iSup_natCast]
  rw [←d]
  exact Weak.close (r h l) (s.pos (slot_gt l)) (fun m => rep (2^(m+1)))

theorem WeakAdvances.index (s : WeakAdvances T F) (k : Weak V b) :
    WeakActs (Product.placed T V) F b := by
  suffices H : ∀ P, Acc (Relation.TransGen (StepR rawStep)) P → ∀ V b, P = stem++V →
      Weak V b → WeakActs (Product.placed T V) F b from
    H _ ((raw_calls_accessible k.rank).transGen) V b rfl k
  intro P acc
  induction acc with
  | intro P _ ih =>
  rintro V b rfl k U a u l
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · rw [hasRankRaw_unique k.rank StandIns.stem_rank]
    simpa [Product.placed,relabel] using s.step u l
  have h := s.step u l
  let q := slot U - 3
  have src : ∀ W b, Relation.TransGen (StepR rawStep) (stem++W) (stem++(D++[t])) →
      Weak W b → HasRankRaw (lay q (U++T (slot U)) W) (F (a+b)) := by
    intro W b e w
    rw [←as_layer,show q = slot U-3 from rfl,←place_at]
    exact (ih _ e W b rfl w u l).rank
  have v := k.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with hi|⟨r0,lo,fit,rfl⟩
  · rw [place_at]
    apply h.layer k
    obtain ⟨tag,g⟩ := active_tags (pivot:=q) h.valid v hi
    rw [List.append_assoc] at tag
    by_cases n : (body D t).isNone = true
    · rw [if_pos n] at tag g
      have kr := k.rank
      have r : HasRankRaw (stem++D) b := by
        cases kr with
        | del _ r => rwa [← List.append_assoc,List.dropLast_concat] at r
        | _ => simp [tag] at *
      obtain ⟨c,j,e⟩ := k.prefix
      have := hasRankRaw_unique j.rank r
      subst this
      refine .del g ?_
      rw [lay_snoc,List.dropLast_concat]
      exact src _ _ e j
    rw [if_neg n] at tag g
    obtain ⟨out,l',r,f⟩ := active_moves_at_cut (pivot:=q) h.valid h.stable v (Linked.cat.mp k.linked).1 hi
    obtain ⟨Q,j,q'⟩ := rank_m tag k.rank
    rw [← List.append_assoc,l'] at j
    obtain ⟨W,o,rfl⟩ := Option.map_eq_some_iff.mp j
    have step : rawStep (stem++(D++[t])) 0 = some (stem++W) := by
      simp only [rawStep,tag,if_true]; rw [← List.append_assoc,l',o]; rfl
    exact .trans g (by rw [r,o]; rfl) (src W b (.single ⟨_,step⟩) (k.child (f W o) step q'))
  have big : 4 ≤ (stem++D).length+1 := by simp
  rcases lo.eq_or_lt with e|lt
  · subst e
    obtain ⟨c,j,e⟩ := k.prefix
    rw [← StandIns.slot_eq' D] at k ⊢
    rw [hasRankRaw_unique k.rank j.first.rank,place_first s.toSegment l]
    exact weak_close (s.toSegment.placed D) (ih _ e D _ rfl j) s.normal u l
  obtain ⟨_,j,_⟩ := k.prefix
  obtain ⟨z,g⟩ := node_tags (pivot:=q) (U:=U++T (slot U)) (D:=D) lo big
  obtain ⟨f,qq,rfl,e,r⟩ := rank_lim z k.rank
  rw [place_at]
  apply h.layer k
  have H : ∀ m, ∃ R, E (lay q (U++T (slot U)) (D++[nodeRow r0 ((stem++D).length+1)])) (m+1)
      = some R ∧ HasRankRaw R (F (a+f m)) := by
    intro m
    obtain ⟨W,w,o,l'⟩ := @StandIns.later _ D _ q r0 h j.valid j.linked lt fit _ big (m+1) _ (e m)
    have step : rawStep (stem++(D++[nodeRow r0 ((stem++D).length+1)])) m = some (stem++W) := by
      simp only [rawStep,z]; rw [← w]; exact e m
    exact ⟨_,o,src W _ (.single ⟨_,step⟩) (k.child l' step (w ▸ r m))⟩
  choose w step ranked using H
  rw [Ordinal.add_iSup,s.normal.map_iSup bddAbove_of_small]
  exact .lim _ w g step ranked


theorem weak_fromAny (x : O) : WeakAdvances epsStep (fromAny x) := by
  refine ⟨base_step.toSegment,(fromAny_adv x).normal,?_⟩
  intro U a b h
  have u := weak_jump b h
  rw [advance_step] at u
  unfold fromAny at b u ⊢
  rcases eq_or_ne a 0 with rfl|ne
  · rw [pre_zero] at b u
    rw [end_ix (weak_omega b h)] at u
    rw [zero_add,show (1:O) = 1+0 from (add_zero _).symm,pre_add,add_zero]
    exact u
  obtain ⟨t,rfl⟩ := one_add_form ne
  rw [pre_add,end_epsilon] at u
  rw [add_assoc,pre_add,← add_assoc]
  exact u

theorem weak_substitute (u : Weak U x) (n : U ≠ []) (v : Weak V y) :
    Weak (substitute U V) (ε_ (ix x + if V = [] then 0 else y)) := by
  have a := (weak_fromAny x).index v (U:=U) (a:=0)
    (by rwa [fromAny,pre_zero]) (List.length_pos_iff.mpr n)
  rw [fromAny,zero_add] at a
  by_cases h : V = []
  · subst V
    rw [hasRankRaw_unique v.rank StandIns.stem_rank,
      show (1:O) = 1+0 from (add_zero _).symm,pre_add] at a
    rw [if_pos rfl]
    exact a
  · rw [if_neg h]
    have d := pre_add x (fun t => ε_ (ix x+t)) y
    rw [one_add_of_omega0_le (weak_omega v (List.length_pos_iff.mpr h))] at d
    rw [d] at a
    exact a

theorem weak_transient {r : Row × ℕ} (h : Weak U a) (t : Upper r) (v : RowAt (slot U) r)
    (s : Stable (stem++U++[r])) (cp : copied (stem++U++[r]) = some P)
    (u : Stable P) (q : HasRankRaw P b) : Weak (U++[r]) b := by
  have g : Raw.case (stem++U++[r]) = .M := by
    have z : (stem++U++[r]).length ≠ 2 := by simp; omega
    rw [Raw.case,if_neg z,cp,if_neg (by simp)]
    obtain ⟨xs,m⟩ := r
    rw [kind_concat (by simp;omega)]
    have neg : xs.take 3 ≠ [0,1,2] := by
      intro e
      have a := t.1 0 (List.mem_of_mem_take (show 0∈xs.take 3 by simp [e]))
      omega
    simp [neg]
  have m := M_of_triv cp (fun r j z => by simpa using u [] r j z)
  refine ⟨Linked.cat.mpr ⟨h.linked,?_⟩,?_,?_,?_⟩
  · intro i k; obtain rfl := List.mem_singleton.mp k; exact .upper t
  · rw [←List.append_assoc]; exact valid_snoc h.valid v
  · rwa [←List.append_assoc]
  · rw [←List.append_assoc]; exact .trans g m q

theorem WeakAdvances.feed_rank (s : WeakAdvances T F) (h : Weak U (F a)) (l : 0 < U.length) :
    Weak (U++feed T (slot U)) (F (a+F a)) := by
  have g := slot_gt l
  have n := s.pos g
  have k := s.step h l
  have e : slot U < slot (U++T (slot U)) := by rw [slot_add]; omega
  have w := s.index h h l
  rw [place_at] at w
  have cp := copy_back h.valid k.valid l n
  rw [←as_layer] at cp
  rw [feed,←List.append_assoc,←slot_add]
  exact weak_transient k (back_upper g e) (back_at g e)
    (back_stable l k.stable (s.head _ g) _) cp w.stable w.rank

theorem WeakAdvances.feeds (s : WeakAdvances T F) (h : Weak U (F a)) (l : 0 < U.length) (n : ℕ) :
    Weak (Product.sequence U (feed T (slot U)) n) (F (walkIndex F a n)) := by
  induction n with
  | zero => rw [sequence_zero]; exact h
  | succ n ih =>
    rw [s.toSegment.feed.repeat_step l,walk_next]
    exact s.feed_rank ih (by simp only [Product.sequence,List.length_append]; omega)

open RoadCrossRoot.Calc.Gen (zet)
theorem weak_raise (b : Weak U x) (l : 0 < U.length) :
    Weak (raise U) (nextOf zet x) := by
  have a := weak_fromAny x
  have h : Weak U (fromAny x 0) := by rwa [fromAny_zero]
  rw [raise,Product.upgrade,cap_eq,← fromAny_sup (weak_omega b l)]
  exact Weak.close (a.feed_rank h l) (a.toSegment.feed.pos (slot_gt l))
    (fun n => a.feeds h l (2^(n+1)))

end LogicUnity.CrossRepo.CodexCrossRoot


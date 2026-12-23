import LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat
import LogicUnity.CrossRepo.DotCrossRootJunkClearCheck
import LogicUnity.CrossRepo.RoadCrossRootGenJoint
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawPersistentPrefix
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaGain DotCrossRootUnstableOmegaRepeat
open DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem prefixNonM_of_prefix {P Q : Pat} (p : P<+:Q) (h : PrefixNonM Q) : PrefixNonM P := by
  intro n lo hi
  have e : P.take n=Q.take n := prefix_take p hi
  rw [e]
  exact h n lo (hi.trans p.length_le)

theorem prefixNonM_append_last {P Q : Pat} (pr : P.dropLast<+:Q) (h : PrefixNonM Q)
    (cl : Raw.case P≠.M) : PrefixNonM P := by
  intro n lo hi
  by_cases eq : n=P.length
  · rw [eq,List.take_length];exact cl
  · have hl : n≤P.dropLast.length := by simp;omega
    have e := prefix_take (List.dropLast_prefix P) hl
    rw [←e]
    exact (prefixNonM_of_prefix pr h) n lo hl

/-! Before a successful M, none of the original rows may disappear
without being visited as the terminal row. At a limit, the old
dropLast is a literal prefix of every child. Hence if a no-M return
is possible at all, every original prefix is non-M. -/
theorem Gain.raw_present_clear {D : Pat} {a b : Option O} (h : Gain D a b)
    (v : Valid (base++D)) (p : a.isSome=true) : Clear (base++D) := by
  apply (clear_iff_prefixNonM v).mpr
  induction h with
  | cut =>
    intro n lo hi
    simp [base] at hi
    omega
  | @del D E a b ne k mv i h ih =>
    have vx := raw_call_valid v mv
    have q : (base++D).dropLast=base++E := by simpa only [rawStep,k,if_true,Option.some.injEq] using mv
    apply prefixNonM_append_last (Q:=base++E) (by rw [q]) (ih vx p)
    rw [k];decide
  | @succ D E a b ne k mv i h ih =>
    have vx := raw_call_valid v mv
    have q : (base++D).dropLast=base++E := by simpa only [rawStep,k,if_true,Option.some.injEq] using mv
    apply prefixNonM_append_last (Q:=base++E) (by rw [q]) (ih vx (by simpa [up] using p))
    rw [k];decide
  | reset => contradiction
  | @lim D W f g ne k mv i h ih =>
    obtain ⟨n,z⟩ := (join_some _).mp p
    have st : rawStep (base++D) n=some (base++W n) := by simp [rawStep,k,mv n]
    exact prefixNonM_append_last (expansion_preserves (mv n))
      (ih n (raw_call_valid v st) z) (by rw [k];decide)

theorem clear_descends {P Q : Pat} (h : Clear P) (mv : StepR rawStep Q P) : Clear Q :=
  fun W r=>h W (r.tail mv)

theorem Gain.clear_no_reset {D : Pat} {a b : Option O} (h : Gain D a b)
    (cl : Clear (base++D)) : b=none := by
  induction h with
  | cut => rfl
  | @del D E a b ne k mv i h ih => exact ih (clear_descends cl ⟨0,mv⟩)
  | @succ D E a b ne k mv i h ih => rw [ih (clear_descends cl ⟨0,mv⟩),up];rfl
  | @reset D E b ne k mv i h => exact (cl _ (.refl _) k).elim
  | @lim D W f g ne k mv i h ih =>
    have n : ∀ n,g n=none := fun n=>ih n
      (clear_descends cl ⟨n,by simp [rawStep,k,mv n]⟩)
    unfold join
    split
    next z =>
      obtain ⟨m,p⟩ := z
      rw [n m] at p
      contradiction
    next _ => rfl

/-- In this raw calculus the two channels are mutually exclusive.
There is no case with both present: a single original successful M
row is unavoidable before the old prefix can be reached. -/
theorem Gain.exclusive {D : Pat} {a b : Option O} (h : Gain D a b)
    (v : Valid (base++D)) :
    (a.isSome=true ∧ b=none ∧ Clear (base++D)) ∨
      (a=none ∧ b.isSome=true ∧ ¬Clear (base++D)) := by
  cases ah : a with
  | none =>
    have p : b.isSome=true := h.present.resolve_left (by simp [ah])
    exact .inr ⟨rfl,p,fun cl=>by rw [Gain.clear_no_reset h cl] at p;contradiction⟩
  | some x =>
    have p : a.isSome=true := by rw [ah];rfl
    have cl := Gain.raw_present_clear h v p
    exact .inl ⟨rfl,Gain.clear_no_reset h cl,cl⟩

theorem omega_clear_rank {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length)
    (cl : Clear (base++D)) {r : O} (hr : HasRankRaw (base++D) r) :
    HasRankRaw (omegaPointer D) (r*ω) := by
  obtain ⟨a,b,h⟩ := gain_exists hr rfl v iso
  obtain rfl := Gain.clear_no_reset h cl
  cases a with
  | none => have p := h.present; simp at p
  | some x =>
    have e : r=x := by simpa [eval,amount] using hasRankRaw_unique hr (h.raw_rank v iso)
    rw [e]
    exact omega_raw_only v iso pos h

theorem omega_not_clear_rank {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length)
    (cl : ¬Clear (base++D)) {r c : O} (hr : HasRankRaw (base++D) r)
    (hc : HasRankRaw (canonical (base++D)) c) :
    HasRankRaw (omegaPointer D) (max (c*ω) r) := by
  obtain ⟨a,b,h⟩ := gain_exists hr rfl v iso
  obtain ⟨ea,eb,_⟩ := (Gain.exclusive h v).resolve_left (fun p=>cl p.2.2)
  subst a
  cases b with
  | none => contradiction
  | some x =>
    have e : r=x := by simpa [eval,amount] using hasRankRaw_unique hr (h.raw_rank v iso)
    rw [e]
    exact omega_complete_only v iso pos h hc

/-- The exact condition and rank can now be expressed solely in terms
of the ordinary raw body and its canonical completion. No hidden
two-channel oracle is required by the compiler. -/
theorem omega_not_clear_parts {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length)
    (cl : ¬Clear (base++D)) {x : O} (h : HasRankRaw (omegaPointer D) x) :
    ∃ r c,HasRankRaw (base++D) r ∧ HasRankRaw (canonical (base++D)) c ∧ x=max (c*ω) r := by
  obtain ⟨a,b,g,k⟩ := (omega_ranked_iff v iso pos).mp ⟨x,h⟩
  obtain ⟨ea,eb,_⟩ := (Gain.exclusive g v).resolve_left (fun p=>cl p.2.2)
  obtain ⟨c,hc⟩ := k eb
  have hr := g.raw_rank v iso
  exact ⟨_,c,hr,hc,hasRankRaw_unique h (omega_not_clear_rank v iso pos cl hr hc)⟩

#print axioms Gain.raw_present_clear
#print axioms Gain.exclusive
#print axioms omega_clear_rank
#print axioms omega_not_clear_rank
#print axioms omega_not_clear_parts
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple


namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawIsolatedProduct
open RawNormalizationReduction RawCompletionConfluence RawMacroLeaves
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaGain DotCrossRootUnstableOmegaRepeat
open DotCrossRootJunkWord
open scoped Ordinal

theorem omega_simple_ranked_iff {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length) :
    Ranked (omegaPointer D) ↔ Ranked (base++D) ∧ (¬Clear (base++D)→Ranked (canonical (base++D))) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨erase_ranked_any v v iso (two_ranked v pos ⟨x,h⟩),?_⟩
    intro cl
    obtain ⟨r,c,hr,hc,_⟩ := omega_not_clear_parts v iso pos cl h
    exact ⟨c,hc⟩
  · rintro ⟨⟨r,hr⟩,h⟩
    by_cases cl : Clear (base++D)
    · exact ⟨_,omega_clear_rank v iso pos cl hr⟩
    · obtain ⟨c,hc⟩ := h cl
      exact ⟨_,omega_not_clear_rank v iso pos cl hr hc⟩

/-- A rank distortion alone is not a refutation of the old product
law. A nonzero body is a counterexample exactly if the two leading
omega multiples differ. -/
theorem product_formula_iff {r c : O} (p : 0<r) :
    max (c*ω) r=r*ω ↔ c*ω=r*ω := by
  have l : r<r*ω := by
    simpa only [mul_one] using (mul_lt_mul_of_pos_left (show (1:O)<ω from one_lt_omega0) p)
  constructor
  · intro e
    rcases le_total (c*ω) r with h|h
    · rw [max_eq_right h] at e
      exact (l.ne e).elim
    · rwa [max_eq_left h] at e
  · intro e
    rw [e,max_eq_left l.le]

#print axioms omega_simple_ranked_iff
#print axioms product_formula_iff
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple

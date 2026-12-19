import LogicUnity.CrossRepo.RealizeBranchSwap
import LogicUnity.CrossRepo.RawNodeProjection

/-!
# Commuting every positive E branch with completion at a retained row

The two calls use the same lining and last word. Above the completed
row the original and shifted cut have the same distance from the end.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {P Q : Pat} {T : Deck}
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy
open RawTransientClosure (limit_node)
open RawCompletionPrefix (fullcomp_append)
open RawExpansionCompletion (complete_before_cut node_earlier_shift)

variable {a i n : ℕ} {A : Row}

theorem expand_swap (v : Valid P) (u : Valid Q) (len : T.2.length = P.length)
    (c : i+1 < a) (b : a ≤ P.length) (size : Q.length = P.length + A.length)
    (d : A ≠ []) (lo : ∀ k ∈ A, k ≤ P.length+1) (J : Code) (r k : ℕ) :
    expand (a+A.length) J r k Q (fill T (i+1) A) =
      fill (expand a J r k P T) (i+1) A := by
  induction r generalizing k P Q T with
  | zero => rfl
  | succ r ih =>
    obtain ⟨X,f,w,l⟩ := estep_total v (by omega : 0 < a) b
    obtain ⟨Y,g,z,m⟩ := estep_total u (by omega : 0 < a + A.length) (by omega)
    rw [RealizeQiTrace.expand.eq_2,g,RealizeQiTrace.expand.eq_2 a J,f]
    dsimp only
    rw [round_swap len c b size d lo]
    exact ih w z ((round_length len (by omega) b _).trans l.symm)
      (by omega) (by omega) (fun y hy => (lo y hy).trans (by omega)) _

def snocWord (T : Deck) (J : Code) : Deck := (T.1,T.2 ++ [J])

theorem fill_snoc (b : i < T.2.length) (d : A ≠ []) (J : Code) :
    fill (snocWord T J) (i+1) A = snocWord (fill T (i+1) A) J := by
  have e : i < (snocWord T J).2.length := by simp [snocWord];omega
  rw [fill_eq_raw e d,fill_eq_raw b d]
  dsimp only [snocWord]
  rw [List.getElem_append_left b,splice_append _ _ _ _ b]

def attach (P : Pat) (a : ℕ) := P ++ [nodeRow a (P.length+1)]

theorem attach_valid (v : Valid P) (p : 3 ≤ a) (b : a ≤ P.length) :
    Valid (attach P a) ∧ Raw.case (attach P a) = .limit := by
  refine ⟨valid_snoc v (RawNodeProjection.node_row (by omega) (.inr ⟨p,by omega⟩)),?_⟩
  obtain ⟨T,e⟩ := v.starts
  rw [attach,←e,case_node,if_neg (by omega)]

theorem attach_prefix (v : Valid P) (p : 3 ≤ a) (b : a ≤ P.length) (n : ℕ) :
    P <+: child (attach P a) n := by
  obtain ⟨u,l⟩ := attach_valid v p b
  have h := run u l 0
  have t : Estep a P = some (child (attach P a) 0) := by
    have rhs : Raw.E (attach P a) 1 = Eiter a 1 P := by
      simp only [Raw.E,attach,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (by omega : a ≠ 0)]
      rfl
    rw [rhs] at h
    exact (eiter_next (n:=0) (P:=P) (a:=a) (Q:=P) rfl).symm.trans h
  exact (prefix_step t).trans (pattern_prefix u l (Nat.zero_le n))

theorem branch_snoc (p : 0 < a) (T : Deck) (J : Code) (n : ℕ) :
    branch (attach P a) (snocWord T J) n = expand a J (n+1) 0 P T := by
  simp only [branch,attach,snocWord,List.getLast?_concat,List.dropLast_concat,nodeRow,
    if_neg (by omega : a ≠ 0),RealizeQiTrace.truncate]
  rfl

structure Lower (P : Pat) (a i : ℕ) : Prop where
  valid : Valid P
  before : i+1 < a
  fit : a ≤ P.length
  suit : suitable (P.getD i ([],0)).1 = true
  nonempty : requests P i ≠ []

namespace Lower
variable (h : Lower P a i)
include h

theorem idx : i < P.length := by have := h.before;have := h.fit;omega

theorem suitable_at : suitable (P[i]'(h.idx)).1 = true := by
  have s := h.suit
  rwa [List.getD_eq_getElem _ _ h.idx] at s

theorem two : 2 ≤ i := suitable_after_base h.valid h.idx h.suitable_at

theorem three : 3 ≤ a := by have := h.two;have := h.before;omega

theorem original : Valid (attach P a) ∧ Raw.case (attach P a) = .limit :=
  attach_valid h.valid h.three h.fit

theorem retained (n : ℕ) : P <+: child (attach P a) n :=
  attach_prefix h.valid h.three h.fit n

theorem live : Live (attach P a) i := by
  have e := request_prefix h.valid (h.retained i) h.idx h.suitable_at
  refine ⟨?_,fun z => h.nonempty (e.trans z)⟩
  rw [row,←prefix_get (h.retained i) h.idx]
  exact h.suit

theorem unchanged : requests (attach P a) i = requests P i :=
  (request_prefix h.valid (List.prefix_append ..) h.idx h.suitable_at).symm

theorem same_cost : cost (attach P a) i = (requests P i).length :=
  congrArg List.length (request_prefix h.valid (h.retained i) h.idx h.suitable_at).symm

theorem short (k : ℕ) (e : k ∈ requests P i) : k ≤ P.length+1 := by
  have b := (gap_bounds (h.valid.rows _ h.idx) h.suitable_at).2.1
  have f := h.idx
  rw [requests,List.getD_eq_getElem _ _ h.idx] at e
  have m := (inserted_desc h.valid (lo:=gapLo P[i]) (show gapHi P[i] ≤ P.length by omega)).2 k e
  omega

theorem same_tag :
    fullcomp (attach P a) (i+1) = attach (fullcomp P (i+1)) (a+(requests P i).length) := by
  have e := fullcomp_append (D:=[nodeRow a (P.length+1)]) h.valid h.idx h.suitable_at
  have b := final_length h.valid h.idx h.suitable_at
  have f := h.fit
  simp only [attach,b,requests,List.getD_eq_getElem _ _ h.idx]
  rw [e,List.map_singleton,node_earlier_shift h.two h.before (by omega)]
  congr 3
  omega

theorem valid_after :
    Valid (fullcomp (attach P a) (i+1)) ∧ Raw.case (fullcomp (attach P a) (i+1)) = .limit := by
  rw [h.same_tag]
  exact attach_valid (fullcomp_post h.valid h.idx h.suitable_at).1
    (h.three.trans (Nat.le_add_right ..))
    (by rw [final_length h.valid h.idx h.suitable_at];exact Nat.add_le_add_right h.fit _)

theorem branch_swap (len : T.2.length = (attach P a).length) (n : ℕ) :
    branch (fullcomp (attach P a) (i+1)) (RealizeQiTrace.complete (attach P a) T i) n =
      updated (attach P a) T i n := by
  have pos : 0 < a := (by have := h.three;omega)
  have e := (request_prefix h.valid (h.retained n) h.idx h.suitable_at).symm
  obtain ⟨V,J,rfl⟩ : ∃ V J, T = snocWord V J := by
    have p : T.2 ≠ [] := by
      intro z
      simp [z,attach] at len
    obtain ⟨J,j⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast p)
    exact ⟨(T.1,J),_,by rw [snocWord];exact Prod.ext rfl j⟩
  simp only [snocWord,attach,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at len
  rw [updated,RealizeQiTrace.complete,RealizeQiTrace.complete,e,h.unchanged,h.same_tag,
    fill_snoc (by rw [len];exact h.idx) h.nonempty,branch_snoc (by omega),branch_snoc pos]
  exact expand_swap h.valid (fullcomp_post h.valid h.idx h.suitable_at).1 len h.before h.fit
    (final_length h.valid h.idx h.suitable_at) h.nonempty h.short J (n+1) 0

end Lower

end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.expand_swap
#print axioms LogicUnity.CrossRepo.RealizeBranches.fill_snoc
#print axioms LogicUnity.CrossRepo.RealizeBranches.attach_valid
#print axioms LogicUnity.CrossRepo.RealizeBranches.attach_prefix
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.live
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.same_tag
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.valid_after
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.branch_swap

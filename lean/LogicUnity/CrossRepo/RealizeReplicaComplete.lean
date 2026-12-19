import LogicUnity.CrossRepo.RealizeReplicaLink

/-!
# Every actual completion lifts across a literal limit

The action of one completion is the periodic extension of the raw bump.
Its new period is read directly from the cut and the number of insertions.
This includes requests inside the replicated band.
-/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}

theorem owner_at {x y : ℕ} (p : 1 ≤ x)
    (l : bump (i+1) d x ≤ y) (r : y < bump (i+1) d (x+1)) :
    owner i d (y-1) = x-1 := by
  unfold bump at *
  unfold owner
  split_ifs at * <;> omega

theorem filled_move (T : Deck) (fit : i < T.2.length) (A : Row) :
    Carries T.2.length (T.2.length+A.length) (bump (i+1) A.length) T (fill T (i+1) A) := by
  by_cases d : A = []
  · subst A
    have e : bump (i+1) 0 = id := by funext z;simp [bump]
    rw [List.length_nil,e]
    exact Carries.refl rfl
  rw [fill_eq_raw fit d]
  refine ⟨bump_increasing _ _,if_neg (by omega),?_,rfl,splice_len _ _ _ fit,?_,?_⟩
  · rw [bump,if_pos (by omega)];omega
  · intro x _
    dsimp only [compPts,bump]
    split
    · rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
    rw [if_pos (by omega)]
  intro x p b y l r
  have z : y-1 < T.2.length+A.length := by unfold bump at r;split at r <;> omega
  exact (splice_source _ _ fit _ z).trans (congrArg (fun k => T.2.getD k Code.gen) (owner_at p l r))

theorem fill_append (fit : i < T.2.length) (A : Row) (J : Code) :
    fill (snocWord T J) (i+1) A = snocWord (fill T (i+1) A) J := by
  by_cases d : A = []
  · subst A;rfl
  exact fill_snoc fit d J

def stretchAt (m a i d : ℕ) := periodic m (m+d) a (bump (i+1) d)

def cutAt (P : Pat) : ℕ := fromEnd (P.getLastD ([],0)).1 3

def stepMap (P : Pat) (i : ℕ) := stretchAt P.dropLast.length (cutAt P) i (requests P i).length

theorem tag_eq (v : Valid P) (p : 3 ≤ a) (b : a ≤ P.length)
    (e : i < P.length) (suit : suitable P[i].1 = true) :
    fullcomp (attach P a) (i+1) =
      attach (fullcomp P (i+1)) (bump (i+1) (requests P i).length a) := by
  have z := RawCompletionPrefix.fullcomp_append (D:=[nodeRow a (P.length+1)]) v e suit
  have l := final_length v e suit
  have t := suitable_after_base v e suit
  have w (d : ℕ) : laterRow (i+1) d (nodeRow a (P.length+1)) =
      nodeRow (bump (i+1) d a) (P.length+d+1) := by
    rw [show P.length+d+1=P.length+1+d by omega,bump]
    split
    · exact RawExpansionCompletion.node_earlier_shift t (by omega) (by omega)
    exact RawCompleteReduction.node_inside_shift t (by omega) (by omega) p
  simp only [attach,l,requests,List.getD_eq_getElem _ _ e]
  rw [z,List.map_singleton,w]

theorem stepMap_attach (v : Valid P) (p : 3 ≤ a)
    (e : i < P.length) (suit : suitable P[i].1 = true) :
    stepMap (attach P a) i = stretchAt P.length a i (requests P i).length := by
  have eq : requests (attach P a) i = requests P i :=
    (request_prefix v (List.prefix_append ..) e suit).symm
  have cut : cutAt (attach P a) = a := by
    simp only [cutAt,attach,List.getLastD_concat,nodeRow,if_neg (show a ≠ 0 by omega)]
    rfl
  rw [stepMap,cut,eq,attach,List.dropLast_concat]

theorem attach_link (v : Valid P) (p : 3 ≤ a) (b : a ≤ P.length)
    (e : i < P.length) (suit : suitable P[i].1 = true)
    (len : T.2.length = P.length) (J : Code) :
    Link (attach P a) (fullcomp (attach P a) (i+1)) (stepMap (attach P a) i)
      (snocWord T J) (RealizeQiTrace.complete (attach P a) (snocWord T J) i) := by
  have eq : requests (attach P a) i = requests P i :=
    (request_prefix v (List.prefix_append ..) e suit).symm
  have z := filled_move T (show i < T.2.length by omega) (requests P i)
  rw [len,←final_length v e suit] at z
  rw [RealizeQiTrace.complete,eq,fill_append (by omega),tag_eq v p b e suit,
    stepMap_attach v p e suit,stretchAt,←final_length v e suit]
  exact z.link v (fullcomp_post v e suit).1 p b J

theorem step_link (v : Valid P) (lim : Raw.case P = .limit) (len : T.2.length = P.length)
    (e : i < P.length) (suit : suitable P[i].1 = true) :
    Link P (fullcomp P (i+1)) (stepMap P i) T (RealizeQiTrace.complete P T i) := by
  obtain ⟨X,a,rfl,p,b⟩ := RawTransientClosure.limit_node v lim
  have t : 2 < (X ++ [nodeRow a (X.length+1)]).length := by simp;omega
  have u := v.dropLast t
  rw [List.dropLast_concat] at u
  have idx : i < X.length := by
    by_contra! high
    simp only [List.length_append,List.length_singleton] at e
    simp only [List.getElem_append_right high,show i-X.length=0 by omega,List.getElem_cons_zero] at suit
    simp [suitable,nodeRow,show a ≠ 0 by omega] at suit
  rw [List.getElem_append_left idx] at suit
  obtain ⟨V,J,rfl⟩ : ∃ V J, T = snocWord V J := by
    have nz : T.2 ≠ [] := by intro z;rw [z] at len;simp at len
    obtain ⟨W,l⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast nz)
    exact ⟨(T.1,W),_,by rw [snocWord];exact Prod.ext rfl l⟩
  simp only [snocWord,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at len
  exact attach_link u p b idx suit len J


end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.owner_at
#print axioms LogicUnity.CrossRepo.RealizeReplica.filled_move
#print axioms LogicUnity.CrossRepo.RealizeReplica.tag_eq
#print axioms LogicUnity.CrossRepo.RealizeReplica.stepMap_attach
#print axioms LogicUnity.CrossRepo.RealizeReplica.attach_link
#print axioms LogicUnity.CrossRepo.RealizeReplica.step_link

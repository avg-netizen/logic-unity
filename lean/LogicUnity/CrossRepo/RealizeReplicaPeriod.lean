import LogicUnity.CrossRepo.RealizeReplicaRange

/-!
# Finite calculation for the entire normalization chain

The period of the full composite is the length of the normalized band.
Only the parent's ordinary finite comparison is needed on that band.
-/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}
open RawNormalizationReduction (CompleteStep Normalizes)
open RawCompletionConfluence (canonical canonical_path canonical_limit)
open RealizeChartSteps (relay)
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {ks : List ℕ}

def period (P : Pat) := P.length - cutAt P

theorem attach_cut (p : 3 ≤ a) (P : Pat) : cutAt (attach P a) = a := by
  simp only [cutAt,attach,List.getLastD_concat,nodeRow,if_neg (show a ≠ 0 by omega)]
  rfl

theorem cut_info (v : Valid P) (l : Raw.case P = .limit) :
    3 ≤ cutAt P ∧ cutAt P < P.length := by
  obtain ⟨X,a,rfl,p,b⟩ := RawTransientClosure.limit_node v l
  rw [show X ++ [nodeRow a (X.length+1)] = attach X a from rfl,attach_cut p]
  exact ⟨p,by simp [attach];omega⟩

structure Extension (P Q : Pat) (f g : ℕ → ℕ) : Prop where
  cut : cutAt P < P.length
  mono : StrictMono f
  root : f (cutAt P) = cutAt Q
  top : f P.length = Q.length
  bands : Band (cutAt P) (period P) (period Q) g
  same : ∀ x ≤ P.length, g x = f x

theorem extend_step (v : Valid P) (lim : Raw.case P = .limit) (e : i < P.length)
    (suit : suitable P[i].1 = true) :
    Extension P (fullcomp P (i+1)) (bump (i+1) (requests P i).length) (stepMap P i) := by
  obtain ⟨X,a,rfl,p,b⟩ := RawTransientClosure.limit_node v lim
  have u := v.dropLast (by simp;omega)
  rw [List.dropLast_concat] at u
  have idx : i < X.length := by
    by_contra! high
    simp only [List.length_append,List.length_singleton] at e
    simp only [List.getElem_append_right high,show i-X.length=0 by omega,List.getElem_cons_zero] at suit
    simp [suitable,nodeRow,show a ≠ 0 by omega] at suit
  rw [List.getElem_append_left idx] at suit
  have eq : requests (attach X a) i = requests X i :=
    (request_prefix u (List.prefix_append ..) idx suit).symm
  rw [show X ++ [nodeRow a (X.length+1)] = attach X a from rfl,eq,stepMap_attach u p idx suit,
    tag_eq u p b idx suit]
  have q : 3 ≤ bump (i+1) (requests X i).length a := p.trans (bump_increasing _ _).le_apply
  have len (R : Pat) (y : ℕ) : (attach R y).length = R.length+1 := by simp [attach]
  obtain ⟨z,w⟩ := stretch_band b idx (requests X i).length
  refine ⟨by rw [attach_cut p,len];omega,bump_increasing _ _,?_,?_,?_,?_⟩
  · rw [attach_cut p,attach_cut q]
  · rw [len,len,final_length u idx suit,bump,if_pos (by omega)];omega
  · rw [period,period,len,len,attach_cut p,attach_cut q,final_length u idx suit]
    exact z
  rw [len]
  exact w

namespace Extension

theorem identity (v : Valid P) (l : Raw.case P = .limit) : Extension P P id id :=
  ⟨(cut_info v l).2,strictMono_id,rfl,rfl,Band.id _ _ (Nat.sub_pos_of_lt (cut_info v l).2),
    fun _ _ => rfl⟩

theorem trans (h : Extension P Q f g) {j k : ℕ → ℕ} (w : Extension Q R j k) :
    Extension P R (j ∘ f) (k ∘ g) := by
  refine ⟨h.cut,w.mono.comp h.mono,by simp [h.root,w.root],by simp [h.top,w.top],?_,?_⟩
  · apply h.bands.comp
    rw [h.same _ h.cut.le,h.root]
    exact w.bands
  intro x l
  simp only [Function.comp_apply,h.same x l,w.same _ ((h.mono.monotone l).trans_eq h.top)]

variable (h : Extension P Q f g)
include h

theorem formula : g = periodic P.dropLast.length Q.dropLast.length (cutAt P) f := by
  have u := h.cut
  have w := h.mono u
  rw [h.top,h.root] at w
  rw [periodic,List.length_dropLast,List.length_dropLast,Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega),h.root]
  exact h.bands.unique f (fun x l => h.same x (by unfold period at l;omega))

theorem range (y : ℕ) : y ∈ Set.range g ↔ reduce (cutAt Q) (period Q) y ∈ Set.range f := by
  have l := h.cut
  have b := h.bands.compare_range h.mono (fun x e => h.same x (by unfold period at e;omega)) y
  rwa [h.same _ l.le,h.root] at b

end Extension

theorem Allowed.extension (h : Allowed P ks) (v : Valid P) (l : Raw.case P = .limit) :
    Extension P (result P ks) (relay ks P) (streamMap ks P) := by
  induction h with
  | nil => exact Extension.identity v l
  | cons e suit _ ih =>
    have a := extend_step v l e suit
    have q := RawCompleteReduction.complete_limit_one v (.atRow _ e suit) l (run v l 0)
    exact a.trans (ih (fullcomp_post v e suit).1 q.choose_spec.1)

def accepts (P : Pat) (ks : List ℕ) (y : ℕ) :=
  (List.range P.length).any (fun x => relay ks P x ==
    reduce (cutAt (result P ks)) (period (result P ks)) y)

theorem Allowed.accepts_iff (h : Allowed P ks) (v : Valid P) (l : Raw.case P = .limit) (y : ℕ) :
    accepts P ks y = true ↔ y ∈ Set.range (streamMap ks P) := by
  have a := h.extension v l
  rw [a.range y,accepts,List.any_eq_true]
  simp only [List.mem_range,beq_iff_eq]
  refine ⟨by rintro ⟨x,_,e⟩;exact ⟨x,e⟩,?_⟩
  rintro ⟨x,e⟩
  have q := reduce_lt a.bands.end_pos (cutAt (result P ks)) y
  refine ⟨x,a.mono.lt_iff_lt.mp ?_,e⟩
  rw [e,a.top]
  have z := a.bands.end_pos
  unfold period at q z ⊢
  omega


end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.extend_step
#print axioms LogicUnity.CrossRepo.RealizeReplica.Extension.trans
#print axioms LogicUnity.CrossRepo.RealizeReplica.Extension.formula
#print axioms LogicUnity.CrossRepo.RealizeReplica.Extension.range
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.extension
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.accepts_iff

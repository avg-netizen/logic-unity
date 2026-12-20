import LogicUnity.CrossRepo.ImageCoreCofinalLiftWeakThreshold

/-!
# Strictly earlier bounds on every destination below a distant roof

An alignment ending with two consecutive labels could require the
last parameter bound itself. For a row reaching a roof at least
a full successor string past its pivot, every destination lies
strictly below the last limit or initial point of its finite band.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


variable (reg : Reg Ω)

theorem base_after (q : Ω) :
    ∃ a, a ≤ q ∧ q < crest reg a ∧ ∀ t, ¬ t ⋖ a := by
  induction q using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h q ih =>
    by_cases k : ∃ p, p ⋖ q
    · obtain ⟨p,l⟩ := k
      obtain ⟨a,u,v,w⟩ := ih p l.1
      exact ⟨a,u.trans l.1.le,lt_of_not_ge (fun j => j.lt_or_eq.elim
        (fun t => l.2 v t) (fun e => crest_limit reg a p (e.symm ▸ l))),w⟩
    exact ⟨q,le_rfl,lt_crest reg _,fun _ j => k ⟨_,j⟩⟩

include reg in
theorem targets_before_step (v : Fact (xs ++ [z]) l)
    (long : l < xs.length) (qz : crest reg q ≤ z) (lim : ∀ y ∈ xs, y ≤ q)
    (e : p ⋖ q) : Targets p xs l := by
  obtain ⟨r,rp,j,m⟩ := base_after reg p
  have qr : q < crest reg r := lt_of_not_ge (fun h => h.lt_or_eq.elim
    (fun t => e.2 j t) (fun eq => crest_limit reg r p (eq.symm ▸ e)))
  have n : l+2 ≤ (xs ++ [z]).length := by simp;omega
  have t := pivot_triple v n (c:=z) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left long] at t
  have iq : xs[l] ≤ q := lim _ (List.getElem_mem _)
  have u : xs[0]'(by omega) < r := lt_of_not_ge fun h =>
    qr.not_ge (((crest_mono reg h).trans
      (Wide.some reg t ((crest_mono reg iq).trans qz)).le).trans iq)
  refine ⟨⟨_,List.getElem_mem _,u.le.trans rp⟩,?_⟩
  intro i a b ha hb
  have hd : (xs ++ [z]).head? = some (xs[0]'(by omega)) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp),
      List.getElem_append_left (by omega)]
  apply lt_of_lt_of_le _ rp
  exact target_bound v hd u m (fun _ i => (lim _ (by simpa using i)).trans_lt qr)
    (m:=i) (z:=b) (by simpa using ha) (by simpa using hb)

omit [WellFoundedLT Ω] in
theorem targets_before_limit (pw : xs.Pairwise (· < ·)) (long : l < xs.length)
    (pos : 0 < l) (qv : ∀ y, ¬y ⋖ q) (lim : ∀ y ∈ xs, y ≤ q) :
    ∃ p < q, Targets p xs l := by
  let F := xs.toFinset.filter (· < q)
  have lt : xs[0]'(by omega) < q :=
    (List.pairwise_iff_getElem.mp pw _ _ _ long pos).trans_le (lim _ (List.getElem_mem _))
  have ne : F.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),lt⟩⟩
  have j := (Finset.mem_filter.mp (F.max'_mem ne)).2
  have gap : ∃ t, F.max' ne < t ∧ t < q := by
    by_contra! h
    exact qv _ ⟨j,fun _ i k => k.not_ge (h _ i)⟩
  obtain ⟨p,a,b⟩ := gap
  have before (x) (i : x ∈ xs) (t : x < q) :=
    (F.le_max' _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr i,t⟩)).trans_lt a
  have k := targets_weak pw (by intro h;simp [h] at long) pos lim
  exact ⟨_,b,⟨_,List.getElem_mem _,(before _ (List.getElem_mem _) lt).le⟩,
    fun _ _ _ m n => before _ (List.mem_of_getElem? m) (k.2 _ _ _ m n)⟩

theorem targets_earlier (v : Fact (xs ++ [z]) l)
    (long : l < xs.length) (qz : crest reg q ≤ z) (lim : ∀ y ∈ xs, y ≤ q) :
    ∃ p < q, Targets p xs l := by
  by_cases e : ∃ p, p ⋖ q
  · obtain ⟨p,u⟩ := e
    exact ⟨_,u.1,targets_before_step reg v long qz lim u⟩
  exact targets_before_limit (List.pairwise_append.mp (fact_shape v).1).1 long
    (fact_shape v).2.1 (fun _ h => e ⟨_,h⟩) lim

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.base_after
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.targets_before_step
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.targets_earlier

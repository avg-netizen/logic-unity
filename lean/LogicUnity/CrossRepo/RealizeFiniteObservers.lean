import LogicUnity.CrossRepo.RealizeAbstractRecovery
import LogicUnity.CrossRepo.AppFiniteSourceSupply
import LogicUnity.CrossRepo.RealizeLaverEnvelope
import LogicUnity.CrossRepo.RealizeQiSource

/-!
# A finite observation theorem without the F-total assumption

At every fixed dyadic threshold, each generated composite acts exactly
like a pure word if both the output and critical point are clipped at the
threshold. This statement includes arbitrary well-ordered models.
-/

namespace LogicUnity.CrossRepo.RealizeFiniteObservers

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open AppFiniteSourceSupply RealizeAbstractTables AppRibbonCopy RealizeLaverLists RealizeQiSource

theorem ge {N i : ℕ} (a : LTerm) (h : i ≤ N) : i ≤ actN N a i := by
  rcases h.lt_or_eq with l|rfl
  · rcases lt_or_ge i (sigN N a) with u|u
    · exact (actN_fix u).ge
    exact (moves_active u l).le
  exact (actN_cap _ _).ge

theorem sig_comp {N : ℕ} {a b w : LTerm}
    (e : ∀ i ≤ N, actN N w i = actN N a (actN N b i)) :
    sigN N w = min (sigN N a) (sigN N b) := by
  apply le_antisymm
  · apply le_min
    · by_contra! l
      have k := l.trans_le (sigN_le N w)
      have d := (actN_moves k).trans_le (actN_mono N a (ge b k.le))
      rw [← e _ k.le,actN_fix l] at d
      exact d.false
    · by_contra! l
      have k := l.trans_le (sigN_le N w)
      have d := (actN_moves k).trans_le (ge a (sigN_le _ _))
      rw [← e _ k.le,actN_fix l] at d
      exact d.false
  · by_contra! l
    obtain ⟨s,t⟩ := lt_min_iff.mp l
    have k := s.trans_le (sigN_le N a)
    have d := actN_moves k
    rw [e _ k.le,actN_fix t,actN_fix s] at d
    exact d.false

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

theorem clip (N : ℕ) (w : LTerm) :
    min (E.crit (term E j w)) (gamma E j N) = gamma E j (sigN N w) := by
  rcases (sigN_le N w).lt_or_eq with l|e
  · have z := (sigN_zero w (sigN_le N w)).mpr le_rfl
    have nz : evalL (sigN N w + 1) w ≠ 2^(sigN N w+1) :=
      fun t => (Nat.not_succ_le_self _) ((sigN_zero w l).mp t)
    rw [exact_at E j _ _ z nz,min_eq_left ((strict E j l).le)]
  · have z := (sigN_zero (N:=N) w (le_refl N)).mpr e.ge
    rw [min_eq_right ((at_top E j _ _).mp z),e]

structure Matches (N : ℕ) (x : E.A) (w : LTerm) : Prop where
  critical : min (E.crit x) (gamma E j N) = gamma E j (sigN N w)
  image : ∀ i ≤ N, min (E.act x (gamma E j i)) (gamma E j N) = gamma E j (actN N w i)

theorem atom (N : ℕ) (w : LTerm) : Matches E j N (term E j w) w where
  critical := clip E j N w
  image := by
    intro i _
    have c := clip E j N (.dot w (dyadic i))
    rw [term,E.crit_app] at c
    exact c

theorem min_run (x : E.A) (δ μ : α) :
    min (E.act x δ) μ = min (E.act x (min δ μ)) μ := by
  rw [(E.act_strictMono _).monotone.map_min,min_assoc,
    min_eq_right (show μ ≤ E.act x μ from (E.act_strictMono _).le_apply)]

variable {E j} {C : ComposeLaws E} {N : ℕ} {x y : E.A} {a b : LTerm}

theorem Matches.comp (C : ComposeLaws E) (u : Matches E j N x a) (v : Matches E j N y b) :
    ∃ w, Matches E j N (C.comp x y) w := by
  obtain ⟨w,e⟩ := exact_composite N a b
  refine ⟨w,?_,?_⟩
  · rw [C.crit_comp,sig_comp e,(strict E j).monotone.map_min,← u.critical,← v.critical]
    simp only [min_assoc,min_left_comm,min_comm]
    rw [← min_assoc (gamma E j N) (gamma E j N),min_self]
  · intro i h
    rw [C.act_comp,min_run,v.image i h,u.image (actN N b i) (sigN_le N _),e i h]

inductive Generated (C : ComposeLaws E) (j : E.A) : E.A → Prop where
  | word (t : LTerm) : Generated C j (term E j t)
  | pair {u v : E.A} : Generated C j u → Generated C j v → Generated C j (C.comp u v)

theorem Generated.apply (L : Laver E C) (h : Generated C j x) (k : Generated C j y) :
    Generated C j (E.app x y) := by
  induction h generalizing y with
  | word t =>
    induction k with
    | word r => exact .word (.dot t r)
    | pair _ _ ih kh => rw [L.right]; exact .pair ih kh
  | pair _ _ ih kh => rw [L.left]; exact ih (kh k)

theorem Generated.matched (h : Generated C j x) (n : ℕ) : ∃ w, Matches E j n x w := by
  induction h with
  | word t => exact ⟨_,atom E j n t⟩
  | pair _ _ ha hb =>
    obtain ⟨a,u⟩ := ha
    obtain ⟨b,v⟩ := hb
    exact u.comp C v

theorem generated (C : ComposeLaws E) (j : E.A) (L : Laver E C) (w : Code) :
    Generated C j (eval C j w) := by
  induction w with
  | gen => exact .word .gen
  | app a b ha hb => exact ha.apply L hb
  | comp a b ha hb => exact .pair ha hb

theorem finite (C : ComposeLaws E) (j : E.A) (L : Laver E C) (w : Code) (n : ℕ) :
    ∃ t, Matches E j n (eval C j w) t := (generated C j L w).matched n

theorem below {δ : α} {p i : ℕ} (e : min δ (gamma E j N) = gamma E j p) (l : i < N) :
    δ = gamma E j i ↔ p = i := by
  have lo := strict E j l
  rw [← (strict E j).injective.eq_iff,← e]
  exact ⟨fun d => by rw [d,min_eq_left lo.le],fun d => by
    rcases le_total δ (gamma E j N) with k|k
    · rwa [min_eq_left k] at d
    rw [min_eq_right k] at d
    exact (lo.ne d.symm).elim⟩

theorem Matches.row (u : Matches E j N x a) {xs : List ℕ} (h : ∀ i ∈ xs, i < N) (k : ℕ) :
    RowActs E x (xs.map (gamma E j)) k ↔ AppFiniteSourceSupply.Row N a xs k := by
  simp only [RowActs,List.length_map,List.getElem_map,AppFiniteSourceSupply.Row]
  have p (i : ℕ) (hi : i < xs.length) : xs[i] < N := h _ (List.getElem_mem hi)
  exact and_congr (exists_congr fun t => below u.critical (p 0 t))
    (forall_congr' fun i => forall_congr' fun t =>
      below (u.image _ (p i (by omega)).le) (p _ t))

end LogicUnity.CrossRepo.RealizeFiniteObservers

#print axioms LogicUnity.CrossRepo.RealizeFiniteObservers.clip
#print axioms LogicUnity.CrossRepo.RealizeFiniteObservers.Matches.comp
#print axioms LogicUnity.CrossRepo.RealizeFiniteObservers.finite
#print axioms LogicUnity.CrossRepo.RealizeFiniteObservers.Matches.row

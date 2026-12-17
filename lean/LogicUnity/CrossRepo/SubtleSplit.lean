import LogicUnity.CrossRepo.SubtleErdos

/-! Normal filters that decide the derived sets of one assignment.

`SubtleOmegaMeasurable` gets a chart from a normal *ultrafilter*.  The ultrafilter is used only
to decide, for the one assignment `assign` of A-R1329, sets of the form
`{x | iter F f k (s ++ [x])}`: here `f` is membership of a fixed pair in `assign`, `s` is a list
of parameters, and `iter` applies the quantifier "for `F`-almost all next points" `k` times.

* `NormalFilter Ω`: a proper filter with the tails, closed under countable and diagonal
  intersections.
* `Decides F f`: every derived set of `f` or its complement is in `F`.
* `homogeneous`: then the value of `f` on increasing lists of length `n` from some set in `F`
  is constant.
* `chart_of_decides`, `ranked_of_decides`: if `F` decides the derived sets of `assign`, every
  valid pattern has a rank.
* `ranked_or_split`: for **every** normal filter, either every valid pattern has a rank, or some
  derived set is split (neither it nor its complement is in the filter).

The club filter is a normal filter in ZFC; see `SubtleSplitClub`. -/

namespace LogicUnity.CrossRepo.SubtleOmega

universe u

variable {Ω : Type u} [LinearOrder Ω]

structure NormalFilter (Ω : Type u) [LinearOrder Ω] where
  F : Filter Ω
  proper : F.NeBot
  tail : ∀ a : Ω, Set.Ioi a ∈ F
  countable : ∀ H : ℕ → Set Ω, (∀ n, H n ∈ F) → (⋂ n, H n) ∈ F
  diag : ∀ H : Ω → Set Ω, (∀ a, H a ∈ F) → {x | ∀ a < x, x ∈ H a} ∈ F

/-- `k` quantifiers "for almost all next points" in front of `f`. -/
def iter (F : Filter Ω) (f : List Ω → Prop) : ℕ → List Ω → Prop
  | 0, s => f s
  | k + 1, s => {x | iter F f k (s ++ [x])} ∈ F

/-- The set derived from `f` with parameters `s` and `k` quantifiers. -/
def derived (F : Filter Ω) (f : List Ω → Prop) (k : ℕ) (s : List Ω) : Set Ω :=
  {x | iter F f k (s ++ [x])}

def Decides (F : Filter Ω) (f : List Ω → Prop) : Prop :=
  ∀ k s, derived F f k s ∈ F ∨ (derived F f k s)ᶜ ∈ F

namespace NormalFilter

variable (M : NormalFilter Ω)

theorem above {S : Set Ω} (h : S ∈ M.F) (a : Ω) : ∃ x ∈ S, a < x := by
  haveI := M.proper
  obtain ⟨x, hx⟩ := M.F.nonempty_of_mem (M.F.inter_mem h (M.tail a))
  exact ⟨x, hx.1, hx.2⟩

/-- The value of `f` on increasing lists of length `n` from a set in the filter is the value of
the iterated quantifier. -/
theorem homogeneous {f : List Ω → Prop} (D : Decides M.F f) : ∀ (n : ℕ) (s : List Ω),
    ∃ H ∈ M.F, ∀ t : List Ω, t.length = n → t.Pairwise (· < ·) → (∀ x ∈ t, x ∈ H) →
      (f (s ++ t) ↔ iter M.F f n s) := by
  intro n
  induction n with
  | zero =>
    intro s
    refine ⟨Set.univ, Filter.univ_mem, fun t ht _ _ => ?_⟩
    rw [List.length_eq_zero_iff.mp ht, List.append_nil]; rfl
  | succ n ih =>
    intro s
    choose H HU hom using fun a : Ω => ih (s ++ [a])
    have dg := M.diag H HU
    have step : ∀ a t, (a :: t).length = n + 1 → (a :: t).Pairwise (· < ·) →
        (∀ x ∈ a :: t, ∀ b < x, x ∈ H b) → (f (s ++ a :: t) ↔ iter M.F f n (s ++ [a])) := by
      intro a t ht pt st
      obtain ⟨at', pt'⟩ := List.pairwise_cons.mp pt
      have := hom a t (by simpa using ht) pt' fun x hx => st x (List.mem_cons_of_mem _ hx) a (at' x hx)
      simpa using this
    haveI := M.proper
    rcases D n s with K | K
    · refine ⟨_, M.F.inter_mem K dg, fun t ht pt st => ?_⟩
      obtain ⟨a, t', rfl⟩ : ∃ a t', t = a :: t' := by
        cases t with | nil => simp at ht | cons a t' => exact ⟨a, t', rfl⟩
      rw [step a t' ht pt fun x hx => (st x hx).2]
      exact ⟨fun _ => K, fun _ => (st a (by simp)).1⟩
    · refine ⟨_, M.F.inter_mem K dg, fun t ht pt st => ?_⟩
      obtain ⟨a, t', rfl⟩ : ∃ a t', t = a :: t' := by
        cases t with | nil => simp at ht | cons a t' => exact ⟨a, t', rfl⟩
      rw [step a t' ht pt fun x hx => (st x hx).2]
      refine ⟨fun h => absurd h (st a (by simp)).1, fun h => ?_⟩
      exact absurd (M.F.inter_mem h K) (by rw [derived, Set.inter_compl_self]; exact M.F.empty_notMem)

theorem diag_len : ∀ (k : ℕ) (H : List Ω → Set Ω), (∀ p, H p ∈ M.F) →
    {x | ∀ p : List Ω, p.length = k → (∀ y ∈ p, y < x) → x ∈ H p} ∈ M.F := by
  intro k
  induction k with
  | zero =>
    intro H hH
    apply Filter.mem_of_superset (hH [])
    intro x hx p hp _
    rw [List.length_eq_zero_iff.mp hp]; exact hx
  | succ k ih =>
    intro H hH
    apply Filter.mem_of_superset (M.diag _ fun a => ih (fun p => H (a :: p)) fun p => hH _)
    intro x hx p hp lo
    obtain ⟨a, p', rfl⟩ : ∃ a p', p = a :: p' := by
      cases p with | nil => simp at hp | cons a p' => exact ⟨a, p', rfl⟩
    exact hx a (lo a (by simp)) p' (by simpa using hp) (fun y hy => lo y (by simp [hy]))

theorem diag_list (H : List Ω → Set Ω) (hH : ∀ p, H p ∈ M.F) :
    {x | ∀ p : List Ω, (∀ y ∈ p, y < x) → x ∈ H p} ∈ M.F := by
  apply Filter.mem_of_superset (M.countable _ fun k => M.diag_len k H hH)
  intro x hx p lo
  exact (Set.mem_iInter.mp hx p.length) p rfl lo

/-- **A normal filter that decides the derived sets of `A` has a chart for `A`.** -/
theorem chart_of_decides {A : List Ω → Set (List Ω × ℕ)}
    (D : ∀ q : List Ω × ℕ, Decides M.F fun s => q ∈ A s) : ∃ X : ℕ → Ω, ChartFor A X := by
  classical
  haveI := M.proper
  choose R RU hom using fun q : ℕ × ℕ × List Ω => M.homogeneous (D (q.2.2, q.2.1)) q.1 []
  let L : ℕ × ℕ → Set Ω := fun nm =>
    {x | ∀ p : List Ω, (∀ y ∈ p, y < x) → x ∈ R (nm.1, nm.2, p)}
  have LU : ∀ nm, L nm ∈ M.F := fun nm => M.diag_list _ fun p => RU _
  let G : Set Ω := ⋂ k, L (Nat.unpair k)
  have GU : G ∈ M.F := M.countable _ fun k => LU _
  have nx : ∀ a, ∃ x ∈ G, a < x := M.above GU
  obtain ⟨x0, hx0⟩ := M.F.nonempty_of_mem GU
  let X : ℕ → Ω := fun k => Nat.rec x0 (fun _ a => Classical.choose (nx a)) k
  have XG : ∀ k, X k ∈ G := by
    intro k; cases k with
    | zero => exact hx0
    | succ k => exact (Classical.choose_spec (nx (X k))).1
  have Xs : StrictMono X := strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (nx (X k))).2
  have XL : ∀ k n m, X k ∈ L (n, m) := by
    intro k n m
    have := Set.mem_iInter.mp (XG k) (Nat.pair n m)
    rwa [Nat.unpair_pair] at this
  refine ⟨X, Xs, fun I J pI pJ IJ i₀ hd p m lo mem => ?_⟩
  have len := IJ.length_eq
  have i0le : ∀ i ∈ I, i₀ ≤ i := by
    intro i hi
    cases I with
    | nil => simp at hi
    | cons a I' =>
      simp at hd; subst hd
      rcases List.mem_cons.mp hi with rfl | hi
      · exact le_rfl
      · exact (List.rel_of_pairwise_cons pI hi).le
  have j0le : ∀ j ∈ J, i₀ ≤ j := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    have h1 := List.forall₂_iff_get.mp IJ
    have := h1.2 k (by omega) hk
    simp only [List.get_eq_getElem] at this
    exact (i0le _ (List.getElem_mem _)).trans this
  have inR : ∀ (K : List ℕ), (∀ i ∈ K, i₀ ≤ i) → ∀ x ∈ K.map X, x ∈ R (I.length, m, p) := by
    intro K hK x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact XL i _ _ p fun y hy => lt_of_lt_of_le (lo y hy) (Xs.monotone (hK i hi))
  have hI := hom (I.length, m, p) (I.map X) (by simp)
    (by rw [List.pairwise_map]; exact pI.imp fun h => Xs h) (inR I i0le)
  have hJ := hom (I.length, m, p) (J.map X) (by simp [len])
    (by rw [List.pairwise_map]; exact pJ.imp fun h => Xs h) (inR J j0le)
  exact hI.mpr (hJ.mp mem)

end NormalFilter

section Ranks

variable [WellFoundedLT Ω]

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawMacroLeaves

/-- One chart for the assignment `assign` ranks every valid pattern. -/
theorem ranked_of_chart {X : ℕ → Ω} (H : ChartFor assign X) : ∀ P : Pat, Valid P → Ranked P := by
  intro P v
  refine ReflectionCompletion.ranked_of_imageCert (imageSystem Ω) v ⟨fun i j ij _ => H.1 ij, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  exact chart_fact H row.increasing row.step_pos (by have := row.step_fits; omega)

/-- The set derived from membership of `(p, m)` in `assign`, with parameters `s` and `k`
quantifiers of the filter. -/
def rankSet (F : Filter Ω) (p : List Ω) (m k : ℕ) (s : List Ω) : Set Ω :=
  derived F (fun t => (p, m) ∈ assign t) k s

theorem ranked_of_decides (M : NormalFilter Ω)
    (D : ∀ p m k s, rankSet M.F p m k s ∈ M.F ∨ (rankSet M.F p m k s)ᶜ ∈ M.F) :
    ∀ P : Pat, Valid P → Ranked P := by
  obtain ⟨X, H⟩ := M.chart_of_decides (A := assign) fun q k s => D q.1 q.2 k s
  exact ranked_of_chart H

/-- **Ranks, or a split set.** -/
theorem ranked_or_split (M : NormalFilter Ω) : (∀ P : Pat, Valid P → Ranked P) ∨
    ∃ p m k s, rankSet M.F p m k s ∉ M.F ∧ (rankSet M.F p m k s)ᶜ ∉ M.F := by
  by_cases D : ∀ p m k s, rankSet M.F p m k s ∈ M.F ∨ (rankSet M.F p m k s)ᶜ ∈ M.F
  · exact Or.inl (ranked_of_decides M D)
  · push Not at D
    exact Or.inr D

end Ranks

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.NormalFilter.homogeneous
#print axioms LogicUnity.CrossRepo.SubtleOmega.ranked_or_split

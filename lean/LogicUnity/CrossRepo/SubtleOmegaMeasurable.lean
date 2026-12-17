import LogicUnity.CrossRepo.SubtleOmegaQi

/-! A normal measure gives one chart homogeneous at every arity.

`NormalMeasure Ω`: an ultrafilter on the well-order `Ω` that contains every tail, is closed
under countable intersections and under diagonal intersections indexed by `Ω`.  A normal
measure on a measurable cardinal κ (Ω = the ordinals below κ) is one [standard; the existence
of a normal measure on a measurable cardinal is not formalized here].

* `rowbottom`: every 2-colouring of the increasing lists of length `n` is constant on the
  increasing lists of some measure-one set (induction on `n`, diagonal intersection).
* `diag_list`: diagonal intersections indexed by finite lists of points.
* `homogOmega_of_normal`: `HomogOmega Ω`.  With A-R1329: `ranked_of_normalMeasure`, every valid
  pattern has a rank. -/

namespace LogicUnity.CrossRepo.SubtleOmega

universe u

variable {Ω : Type u} [LinearOrder Ω]

structure NormalMeasure (Ω : Type u) [LinearOrder Ω] where
  U : Ultrafilter Ω
  tail : ∀ a : Ω, Set.Ioi a ∈ U
  countable : ∀ H : ℕ → Set Ω, (∀ n, H n ∈ U) → (⋂ n, H n) ∈ U
  diag : ∀ H : Ω → Set Ω, (∀ a, H a ∈ U) → {x | ∀ a < x, x ∈ H a} ∈ U

namespace NormalMeasure

variable (M : NormalMeasure Ω)

theorem above {S : Set Ω} (h : S ∈ M.U) (a : Ω) : ∃ x ∈ S, a < x := by
  obtain ⟨x, hx⟩ := M.U.nonempty_of_mem (M.U.inter_mem h (M.tail a))
  exact ⟨x, hx.1, hx.2⟩

/-- Increasing lists of any length inside a measure-one set, above any point. -/
theorem exists_list {S : Set Ω} (h : S ∈ M.U) : ∀ (n : ℕ) (a : Ω), ∃ t : List Ω,
    t.length = n ∧ t.Pairwise (· < ·) ∧ (∀ x ∈ t, x ∈ S) ∧ ∀ x ∈ t, a < x := by
  intro n
  induction n with
  | zero => intro a; exact ⟨[], rfl, List.Pairwise.nil, by simp, by simp⟩
  | succ n ih =>
    intro a
    obtain ⟨x, hx, ax⟩ := M.above h a
    obtain ⟨t, lt, pt, st, at'⟩ := ih x
    refine ⟨x :: t, by simp [lt], List.pairwise_cons.mpr ⟨at', pt⟩, ?_, ?_⟩
    · intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exacts [hx, st y hy]
    · intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exacts [ax, ax.trans (at' y hy)]

/-- **Rowbottom.** -/
theorem rowbottom : ∀ (n : ℕ) (f : List Ω → Prop), ∃ H ∈ M.U, ∀ s t : List Ω,
    s.length = n → t.length = n → s.Pairwise (· < ·) → t.Pairwise (· < ·) →
      (∀ x ∈ s, x ∈ H) → (∀ x ∈ t, x ∈ H) → (f s ↔ f t) := by
  intro n
  induction n with
  | zero =>
    intro f
    refine ⟨Set.univ, Filter.univ_mem, fun s t hs ht _ _ _ _ => ?_⟩
    rw [List.length_eq_zero_iff.mp hs, List.length_eq_zero_iff.mp ht]
  | succ n ih =>
    intro f
    choose H HU hom using fun a : Ω => ih (fun t => f (a :: t))
    let c : Ω → Prop := fun a => ∃ t : List Ω, t.length = n ∧ t.Pairwise (· < ·) ∧
      (∀ x ∈ t, x ∈ H a) ∧ (∀ x ∈ t, a < x) ∧ f (a :: t)
    have key : ∀ a (t : List Ω), t.length = n → t.Pairwise (· < ·) → (∀ x ∈ t, x ∈ H a) →
        (∀ x ∈ t, a < x) → (f (a :: t) ↔ c a) := by
      intro a t lt pt st at'
      constructor
      · intro ft; exact ⟨t, lt, pt, st, at', ft⟩
      · rintro ⟨t0, l0, p0, s0, a0, f0⟩
        exact (hom a t0 t l0 lt p0 pt s0 st).mp f0
    have D := M.diag H HU
    rcases M.U.mem_or_compl_mem {a | c a} with K | K
    · refine ⟨_, M.U.inter_mem K D, ?_⟩
      intro s t hs ht ps pt ss st
      obtain ⟨a, s', rfl⟩ : ∃ a s', s = a :: s' := by
        cases s with | nil => simp at hs | cons a s' => exact ⟨a, s', rfl⟩
      obtain ⟨b, t', rfl⟩ : ∃ b t', t = b :: t' := by
        cases t with | nil => simp at ht | cons b t' => exact ⟨b, t', rfl⟩
      obtain ⟨as', ps'⟩ := List.pairwise_cons.mp ps
      obtain ⟨bt', pt'⟩ := List.pairwise_cons.mp pt
      have ka := (ss a (by simp)).1
      have kb := (st b (by simp)).1
      rw [key a s' (by simpa using hs) ps' (fun x hx => (ss x (by simp [hx])).2 a (as' x hx)) as',
        key b t' (by simpa using ht) pt' (fun x hx => (st x (by simp [hx])).2 b (bt' x hx)) bt']
      exact ⟨fun _ => kb, fun _ => ka⟩
    · refine ⟨_, M.U.inter_mem K D, ?_⟩
      intro s t hs ht ps pt ss st
      obtain ⟨a, s', rfl⟩ : ∃ a s', s = a :: s' := by
        cases s with | nil => simp at hs | cons a s' => exact ⟨a, s', rfl⟩
      obtain ⟨b, t', rfl⟩ : ∃ b t', t = b :: t' := by
        cases t with | nil => simp at ht | cons b t' => exact ⟨b, t', rfl⟩
      obtain ⟨as', ps'⟩ := List.pairwise_cons.mp ps
      obtain ⟨bt', pt'⟩ := List.pairwise_cons.mp pt
      have ka : ¬ c a := (ss a (by simp)).1
      have kb : ¬ c b := (st b (by simp)).1
      rw [key a s' (by simpa using hs) ps' (fun x hx => (ss x (by simp [hx])).2 a (as' x hx)) as',
        key b t' (by simpa using ht) pt' (fun x hx => (st x (by simp [hx])).2 b (bt' x hx)) bt']
      exact ⟨fun h => absurd h ka, fun h => absurd h kb⟩

/-- Diagonal intersection over the lists of a fixed length. -/
theorem diag_len : ∀ (k : ℕ) (H : List Ω → Set Ω), (∀ p, H p ∈ M.U) →
    {x | ∀ p : List Ω, p.length = k → (∀ y ∈ p, y < x) → x ∈ H p} ∈ M.U := by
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

/-- **Diagonal intersection over finite lists.** -/
theorem diag_list (H : List Ω → Set Ω) (hH : ∀ p, H p ∈ M.U) :
    {x | ∀ p : List Ω, (∀ y ∈ p, y < x) → x ∈ H p} ∈ M.U := by
  apply Filter.mem_of_superset (M.countable _ fun k => M.diag_len k H hH)
  intro x hx p lo
  exact (Set.mem_iInter.mp hx p.length) p rfl lo

end NormalMeasure

/-- **A normal measure gives one chart homogeneous at every arity.** -/
theorem homogOmega_of_normal (M : NormalMeasure Ω) : HomogOmega Ω := by
  classical
  intro A
  choose R RU hom using fun (q : ℕ × ℕ × List Ω) => M.rowbottom q.1 (fun s => (q.2.2, q.2.1) ∈ A s)
  let L : ℕ × ℕ → Set Ω := fun nm =>
    {x | ∀ p : List Ω, (∀ y ∈ p, y < x) → x ∈ R (nm.1, nm.2, p)}
  have LU : ∀ nm, L nm ∈ M.U := fun nm => M.diag_list _ fun p => RU _
  let G : Set Ω := ⋂ k, L (Nat.unpair k)
  have GU : G ∈ M.U := M.countable _ fun k => LU _
  have nx : ∀ a, ∃ x ∈ G, a < x := M.above GU
  obtain ⟨x0, hx0⟩ := M.U.nonempty_of_mem GU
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
  have := hom (I.length, m, p) (I.map X) (J.map X) (by simp) (by simp [len])
    (by rw [List.pairwise_map]; exact pI.imp fun h => Xs h)
    (by rw [List.pairwise_map]; exact pJ.imp fun h => Xs h)
    (inR I i0le) (inR J j0le)
  exact this.mpr mem

open LogicUnity.TrackA LogicUnity.TrackA.Raw in
open RawBLPWellFormed RawMacroLeaves in
/-- **Rank existence from a normal measure.** -/
theorem ranked_of_normalMeasure [WellFoundedLT Ω] (M : NormalMeasure Ω) :
    ∀ P : Pat, Valid P → Ranked P :=
  ranked_of_homogOmega (homogOmega_of_normal M)

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.NormalMeasure.rowbottom
#print axioms LogicUnity.CrossRepo.SubtleOmega.homogOmega_of_normal
#print axioms LogicUnity.CrossRepo.SubtleOmega.ranked_of_normalMeasure

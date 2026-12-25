import LogicUnity.CrossRepo.RoadWallsAddUniqueCore
import LogicUnity.CrossRepo.RoadPatMatAddChain

/-!
# Chains cover every pattern with addition

`Chain R n L g`: points `g 0 < … < g L` with `g i ≤ₖ g j` for all `i < j`, `1 ≤ k ≤ n`.

* `chain_cov`: a finite set, closed under summands, with fewer than `L` points has a covering below `g (L-1)`.
* `core_lt_chain`: for orders 2 and 3 each point of the core lies below the last but one point of every long chain.
* `core_two_lt_iff`: for order 2 the core lies below `Λ` if and only if there are chains of each finite length below `Λ`.
-/

namespace LogicUnity.CrossRepo.RoadChainsTwo
open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore
open PatMat.Add (Chain principal_of_row target_principal)

private abbrev O := Ordinal.{0}
variable {R : Rows} {n L : ℕ} {V : Finset O} {g : ℕ → O}

/-- **A chain covers every pattern.** -/
theorem chain_cov (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (hV : AddClosed (V : Set O)) (hg : Chain R n L g)
    (hc : V.card < L) : ∃ f, ACov R n V f ∧ ∀ x ∈ V, f x < g (L - 1) := by
  obtain ⟨η, tm, F⟩ := exists_fin_frame hV
  have pr : ∀ i < L, Ind (g i) := fun i hi =>
    let h := hg i L hi le_rfl
    principal_of_row hR h1 (h.2 1 le_rfl h1) h.1
  let G : Fin V.card → O := fun i => g i
  have lt' : ∀ i : Fin V.card, (i : ℕ) < L - 1 := fun i => by have := i.2; omega
  have lt : ∀ i : Fin V.card, (i : ℕ) < L := fun i => i.2.trans hc
  have hG : Ab (fun i => Ind (η i)) G := fun i _ => ⟨pos_iff_ne_zero.2 (pr _ (lt i)).1, fun j _ ij =>
    (pr _ (lt j)).absorb (hg i j ij (lt j).le).1⟩
  have hl : ∀ i x, i < x → hat tm G i < hat tm G x := fun i x ix => F.hat_lt (fun _ h => h) hG (F.ind i) (F.ind x) ix
  let f : O → O := fun x => if h : ∃ i, η i = x then hat tm G h.choose else x
  have ef : ∀ i, f (η i) = hat tm G i := fun i => by
    have h : ∃ j, η j = η i := ⟨i, rfl⟩
    simp only [f, h, dif_pos]
    exact congrArg (hat tm G) (F.inc.injective h.choose_spec)
  have top : ∀ i, hat tm G i < g (L - 1) := fun i => by
    have hL : L - 1 < L := by omega
    have : ∀ l : List (Fin V.card), (l.map G).sum < g (L - 1) := fun l => by
      induction l with
      | nil => simpa using pos_iff_ne_zero.2 (pr _ hL).1
      | cons s l ih =>
        rw [List.map_cons, List.sum_cons]
        exact (pr _ hL).2 (hg s (L - 1) (lt' s) (by omega)).1 ih
    exact this _
  refine ⟨f, ⟨?_, fun h0 => ?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  · intro x hx y hy xy
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    rw [ef, ef]; exact hl i j (F.inc.lt_iff_lt.1 xy)
  · obtain ⟨i, hi⟩ := (F.rng 0).1 h0
    have : tm i = [] := by
      by_contra ne
      have := F.ab.pos (F.ind i) ne
      rw [F.sum, hi] at this; exact this.false
    rw [← hi, ef, hat, this]; simp [hi]
  · intro x hx y hy z hz e
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    obtain ⟨l, rfl⟩ := (F.rng z).1 hz
    rw [ef, ef, ef]; exact F.hat_add hG e
  · intro x hx hi
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    rw [ef, F.hat_ind hi]; exact pr _ (lt i)
  · intro x hx y hy k k1 kn r
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    rw [ef, ef]
    rcases (F.inc.le_iff_le.1 (presented_row_le hR kn r)).eq_or_lt with rfl | ij
    · exact RnHardWall.rows_refl_of_allowed hR k1 kn _
    have hi : Ind (η i) := principal_of_row hR h1 (presented_row_down hR h1 kn k1 r) (F.inc ij)
    have l := hl i j ij
    rw [F.hat_ind hi] at l ⊢
    rcases k1.lt_or_eq with k2 | rfl
    · have hj : Ind (η j) := ⟨(zero_le.trans_lt (F.inc ij)).ne', target_principal hR h1 k2 kn r (F.inc ij)⟩
      rw [F.hat_ind hj]
      exact (hg i j ij (lt j).le).2 k k1 kn
    · exact rowOne_between hR h1 l.le (top j).le ((hg i (L - 1) (lt' i) (by omega)).2 1 le_rfl h1)
  · obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    rw [ef]; exact top i

/-- For orders 2 and 3 a least set lies pointwise below all its coverings (from `least_add`). -/
theorem le_cov (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) (hV : MinSet R n V) {f : O → O} (c : ACov R n V f) :
    ∀ x ∈ V, x ≤ f x := by
  obtain ⟨e, ce, le⟩ := RoadWallsAddUnique.least_add hR n2 n3 hV.1
  intro x hx
  have := hV.fix ce (fun y hy => le id (cov_id V) y hy) x hx
  exact this.symm.le.trans (le f c x hx)

/-- **Every point of the core lies below the last but one point of each long chain.** -/
theorem core_lt_chain (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) {x : O} (hx : Core R n x) :
    ∃ L, ∀ g : ℕ → O, Chain R n L g → x < g (L - 1) := by
  obtain ⟨V, hV, xV⟩ := hx
  refine ⟨V.card + 1, fun g hg => ?_⟩
  obtain ⟨f, cf, lf⟩ := chain_cov hR (by omega) hV.1 hg (Nat.lt_succ_self _)
  exact (le_cov hR n2 n3 hV cf x xV).trans_lt (lf x xV)

/-- **Order 2: the core lies below `Λ` as soon as there are chains of each finite length below `Λ`.** -/
theorem core_two_lt (hR : presents (· ≤ 2) true R) {Λ : O} (h : ∀ L, ∃ g, Chain R 2 L g ∧ ∀ i ≤ L, g i < Λ) :
    ∀ x ∈ sourceCore 2 true R, x < Λ := by
  intro x hx
  obtain ⟨L, hL⟩ := core_lt_chain hR le_rfl (by omega) ((core_eq_two hR x).2 hx)
  obtain ⟨g, hg, hl⟩ := h L
  exact (hL g hg).trans (hl _ (Nat.sub_le _ _))

/-- **The supremum of the core of order 2 is the supremum of the least chains**: `Λ` bounds the core strictly if and only
if there are chains of each finite length below `Λ`. -/
theorem core_two_lt_iff (hR : presents (· ≤ 2) true R) {Λ : O} :
    (∀ x ∈ sourceCore 2 true R, x < Λ) ↔ ∀ L, ∃ g, Chain R 2 L g ∧ ∀ i ≤ L, g i < Λ :=
  ⟨fun h L => let ⟨g, hg, hm⟩ := PatMat.Add.sourceCore_chains hR L; ⟨g, hg, fun i hi => h _ (hm i hi)⟩, core_two_lt hR⟩

end LogicUnity.CrossRepo.RoadChainsTwo

#print axioms LogicUnity.CrossRepo.RoadChainsTwo.core_two_lt_iff
#print axioms LogicUnity.CrossRepo.RoadChainsTwo.chain_cov
#print axioms LogicUnity.CrossRepo.RoadChainsTwo.core_lt_chain

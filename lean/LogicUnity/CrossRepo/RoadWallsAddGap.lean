import LogicUnity.CrossRepo.RoadWallsAddCore
import LogicUnity.CrossRepo.RoadWalls3CoreGap
import LogicUnity.CrossRepo.RoadPatOrdTrans
import LogicUnity.CrossRepo.LevelCore

/-!
# With addition, too, the core has a gap for orders n ≥ 3; so there are hard walls below it that are no values

`limit_not_core`: a limit `a` of points `x ≤ₖ a` (`k ≥ 2`), without a relation of a row above `k` upwards and without one of a row above `k + 1`
downwards, lies in no least set: one of these `x` can take the place of `a`, also in the sums. (As `RoadWalls3CoreGap.limit_not_core`.)
`core_not_initial`: so there is a gap for every order `n ≥ 3`. `wall_not_value`: hence a hard wall below a point of the core that is no value.
In pure R₃ the hard walls below the core bound are the values (`RoadWalls3Values`); with addition this is false.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddGap

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open PatMat.Add (principal_of_row target_principal)

private abbrev O := Ordinal.{0}

variable {R : Rows} {n : ℕ}

theorem limit_not_core (hR : presents (· ≤ n) true R) {k : ℕ} (k2 : 2 ≤ k) (kn : k ≤ n) {a : O} (h0 : 0 < a)
    (lim : ∀ q < a, ∃ x, q < x ∧ x < a ∧ R k x a) (up : ∀ s, a < s → ∀ l, k < l → l ≤ n → ¬ R l a s)
    (dn : ∀ x < a, ∀ l, k + 2 ≤ l → l ≤ n → ¬ R l x a) : ¬ Core R n a := by
  rintro ⟨V, hV, aV⟩
  have h1 : 1 ≤ n := by omega
  have down : ∀ {l m : ℕ} {x y : O}, 1 ≤ l → l ≤ m → m ≤ n → R m x y → R l x y := fun l1 lm mn r => presented_row_down hR (by omega) mn (by omega) r
  obtain ⟨q, qa, hq⟩ : ∃ q < a, ∀ x ∈ V, x < a → x ≤ q := by
    by_cases ne : (V.filter (· < a)).Nonempty
    · obtain ⟨q, hq, m⟩ := Finset.exists_max_image _ (fun x : O => x) ne
      exact ⟨q, (Finset.mem_filter.1 hq).2, fun x hx xa => m x (Finset.mem_filter.2 ⟨hx, xa⟩)⟩
    · exact ⟨0, h0, fun x hx xa => (ne ⟨x, Finset.mem_filter.2 ⟨hx, xa⟩⟩).elim⟩
  obtain ⟨z, qz, za, zr⟩ := lim q qa
  have ia : Ind a := ⟨h0.ne', target_principal hR h1 k2 kn zr za⟩
  have iz : Ind z := principal_of_row hR h1 (down le_rfl (by omega) kn zr) za
  obtain ⟨η, tm, F⟩ := exists_fin_frame hV.1
  obtain ⟨c, rfl⟩ := (F.rng a).1 aV
  have low : ∀ i, i < c → η i < z := fun i h => (hq _ (F.mem i) (F.inc h)).trans_lt qz
  let G : Fin V.card → O := fun i => if i = c then z else η i
  have Gc : G c = z := if_pos rfl
  have Gn : ∀ {i}, i ≠ c → G i = η i := fun h => if_neg h
  have Gle : ∀ i, G i ≤ η i := fun i => by
    by_cases h : i = c
    · rw [h, Gc]; exact za.le
    · exact (Gn h).le
  have hG : Ab (fun i => Ind (η i)) G := by
    intro i hi
    refine ⟨?_, fun j hj ij => ?_⟩
    · by_cases h : i = c
      · rw [h, Gc]; exact pos_iff_ne_zero.2 iz.1
      · rw [Gn h]; exact pos_iff_ne_zero.2 hi.1
    · by_cases h : j = c
      · rw [h, Gc, Gn (h ▸ ij.ne)]; exact iz.absorb (low i (h ▸ ij))
      · rw [Gn h]; exact hj.absorb ((Gle i).trans_lt (F.inc ij))
  have moved : ∀ i, G i < η i → i = c := fun i l => by
    by_contra h; rw [Gn h] at l; exact l.false
  refine F.glue hR h1 hV.2 G hG (fun i _ => Gle i) c ia (by rw [Gc]; exact za) ?_ ?_
  · intro i x hi ix l l0 l1 ln r
    obtain rfl := moved i l
    have lk : l0 ≤ k := le_of_not_gt fun h => up _ (F.inc ix) l0 h ln r
    have rz : R l0 z (η x) := LogicUnity.CrossRepo.PatMat.row_trans' hR l1 ln (down l1 lk kn zr) r
    rw [Gc]
    rcases l1.lt_or_eq with l2 | rfl
    · have hx : Ind (η x) := ⟨(zero_le.trans_lt (F.inc ix)).ne', target_principal hR h1 l2 ln r (F.inc ix)⟩
      rw [F.hat_ind hx, Gn ix.ne']; exact rz
    · have lt := F.hat_lt (fun _ h => h) hG (F.ind i) (F.ind x) ix
      rw [F.hat_ind hi, Gc] at lt
      have le : hat tm G x ≤ η x := (hat_le_hat fun s _ => Gle s).trans_eq (F.sum x)
      exact rowOne_between hR h1 lt.le le rz
  · intro i x hi hx ix _ l l0 l2 ln r
    obtain rfl := moved x l
    rw [Gc, Gn ix.ne]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans l2)
    have mk : m ≤ k := by
      by_contra h
      exact dn _ (F.inc ix) (m + 1) (by omega) ln r
    exact R3FirstLaws.row_succ_respects hR (show 0 < m by omega) (show m ≤ n by omega) ln (low i ix).le r (down (by omega) mk kn zr)

/-- **With addition the core is not an initial segment of the ordinals, for every order `n ≥ 3`.** -/
theorem core_not_initial (hR : presents (· ≤ n) true R) (n3 : 3 ≤ n) : ∃ a b, a < b ∧ ¬ Core R n a ∧ Core R n b ∧
    ∀ q < a, ∃ x, q < x ∧ x < a ∧ R 2 x a := by
  have h1 : 1 ≤ n := by omega
  have down : ∀ {l : ℕ} {x y : O}, 3 ≤ l → l ≤ n → R l x y → R 3 x y := fun l3 ln r => presented_row_down hR n3 ln l3 r
  obtain ⟨b', -, c', -, -, h2, h3⟩ := signed_core_strict_above hR (show 0 < 3 by decide) n3
    (anchor_mem_signed_core (anchor_zero _ _))
  obtain ⟨b, ⟨c, bc, r⟩, bmin⟩ := (wellFounded_lt (α := O)).has_min {b | ∃ c, b < c ∧ R 3 b c} ⟨b', c', h2, h3⟩
  have src : ∀ x < b, ∀ c, x < c → ¬ R 3 x c := fun x xb c xc h => bmin x ⟨c, xc, h⟩ xb
  have ib : Ind b := principal_of_row hR h1 (presented_row_down hR h1 n3 (by decide) r) bc
  have ic : Ind c := ⟨(zero_le.trans_lt bc).ne', target_principal hR h1 (by decide) n3 r bc⟩
  obtain ⟨a, a0, ab, lim⟩ := R3FirstLaws.third_source_limit_of_rowTwo_limits hR h1 (show 2 ≤ n by omega) n3 bc r 0 (pos_iff_ne_zero.2 ib.1)
  have cl : AddClosed ((({b, c} : Finset O)) : Set O) := fun x hx d => by
    obtain ⟨u, v, l1, l2, e⟩ := d
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact absurd e (Ind.not_split ib l1 l2)
    · rw [Finset.mem_singleton.1 hx] at l1 l2 e; exact absurd e (Ind.not_split ic l1 l2)
  obtain ⟨u, m, -⟩ := exists_min_below (cov_id (R := R) (n := n) ({b, c} : Finset O))
  have ub : b ≤ u b := le_of_not_gt fun h => src _ h _ (m.1.mono b (by simp) c (by simp) bc) (m.1.row b (by simp) c (by simp) 3 (by decide) n3 r)
  refine ⟨a, u b, ab.trans_le ub, ?_, ⟨_, image_minSet cl m, Finset.mem_image_of_mem u (by simp)⟩, lim⟩
  exact limit_not_core hR (k := 2) le_rfl (by omega) a0 lim (fun s as l l3 ln h => src a ab s as (down l3 ln h))
    fun x xa l l4 ln h => src x (xa.trans ab) a xa (down (by omega) ln h)

/-- **With addition, for every order `n ≥ 3`, there is a hard wall below a point of the core that is no value.** -/
theorem wall_not_value (hR : presents (· ≤ n) true R) (n3 : 3 ≤ n) : ∃ H, HardWall R H ∧ (∃ c, Core R n c ∧ H < c) ∧ ¬ Value R n H := by
  obtain ⟨a, b, ab, ha, hb, -⟩ := core_not_initial hR n3
  obtain ⟨κ, -, -, -, h1, h2, h3⟩ := gap_wall hR (by omega) hb ab ha
  exact ⟨κ + a, h1, h3, h2⟩

/-- The same for order 3 with the core by isomorphic copies. -/
theorem sourceCore_not_initial (hR : presents (· ≤ 3) true R) : ∃ a b, a < b ∧ a ∉ sourceCore 3 true R ∧ b ∈ sourceCore 3 true R := by
  obtain ⟨a, b, ab, ha, hb, -⟩ := core_not_initial hR le_rfl
  exact ⟨a, b, ab, fun h => ha ((core_eq hR a).2 h), (core_eq hR b).1 hb⟩

#print axioms core_not_initial
#print axioms wall_not_value
#print axioms sourceCore_not_initial

end LogicUnity.CrossRepo.RoadWallsAddGap

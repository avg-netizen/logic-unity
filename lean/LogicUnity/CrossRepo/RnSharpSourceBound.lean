import LogicUnity.CrossRepo.RnEpsilonLowerBound
import LogicUnity.CrossRepo.RnFirstPairMinima
import Proofs.N61.PureTailLocality

/-!
# A semantic epsilon-block bound for proper pure-R₂ sources

The finite-signature reached-tail argument is adapted from upstream
PureTailLocality, whose original statement fixes three admitted rows.
All admitted rows above row one must be diagonal on the stated tail.
The agreement includes its right endpoint and excludes the root offset zero.
-/

namespace LogicUnity.CrossRepo.RnSharpSourceBound

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnEpsilonLowerBound
open LogicUnity.CrossRepo.RnFirstPairMinima
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap
open scoped Ordinal

theorem local_first_from_actual_finite {n : ℕ} {R S : Rows} (hR : presents (· ≤ n) false R) (hN : 1 ≤ n)
    (hS : presents (· ≤ 1) false S) {L a c : Ord} (ha : 0<a) (hac : a≤c)
    (hOld : LocalFirstAgreement R S L c)
    (hRel : R 1 (L+a) (L+c)) : S 1 a c := by
  refine (rowOne_iff_finiteCopy hS le_rfl _ _).mpr ⟨hac,?_⟩
  intro F hF
  let H := insert L (F.image (L+·))
  have hH (x : Ord) (hx : x∈H) : x<L+c := by
    rcases Finset.mem_insert.mp hx with rfl|hh
    · exact lt_add_of_pos_right _ (ha.trans_le hac)
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
      exact (isNormal_add_right L).strictMono (hF y hy)
  obtain ⟨f,hf,hFix,hOrd,hRows,_⟩ := (rowOne_iff_finiteCopy hR hN _ _).mp hRel |>.2 H hH
  have hL : L∈H := Finset.mem_insert_self _ _
  have hFixL : f L=L := hFix _ hL (lt_add_of_pos_right _ ha)
  have mem (x : Ord) (hx : x∈F) : L+x∈H := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  let g (x : Ord) := f (L+x)-L
  have hFL (x : Ord) (hx : x∈F) : L≤f (L+x) := by
    have hT := (hOrd _ hL _ (mem x hx)).1 le_self_add
    rwa [hFixL] at hT
  have shift (x : Ord) (hx : x∈F) : L+g x=f (L+x) := Ordinal.add_sub_cancel_of_le (hFL x hx)
  have hG (x : Ord) (hx : x∈F) : g x<a := by
    apply (add_lt_add_iff_left L).1
    rw [shift _ hx]
    exact hf _ (mem _ hx)
  have hZero (x : Ord) (hx : x∈F) : g x=0 ↔ x=0 := by
    have hEq : f (L+x)=f L ↔ L+x=L := by
      rw [le_antisymm_iff,le_antisymm_iff,← hOrd _ (mem x hx) _ hL,← hOrd _ hL _ (mem x hx)]
    rw [hFixL,← shift _ hx] at hEq
    have hZ (u : Ord) : L+u=L ↔ u=0 := by
      refine ⟨fun e => (isNormal_add_right L).strictMono.injective (e.trans (add_zero L).symm),?_⟩
      rintro rfl
      exact add_zero _
    exact (hZ (g x)).symm.trans (hEq.trans (hZ x))
  have hOrd' (x : Ord) (hx : x∈F) (y : Ord) (hy : y∈F) : x≤y ↔ g x≤g y := by
    have H0 := hOrd _ (mem x hx) _ (mem y hy)
    rwa [← shift _ hx,← shift _ hy,add_le_add_iff_left,add_le_add_iff_left] at H0
  refine ⟨g,hG,?_,hOrd',?_,by simp⟩
  · intro x hx hX
    change f (L+x)-L=x
    rw [hFix _ (mem x hx) ((isNormal_add_right L).strictMono hX),Ordinal.add_sub_cancel]
  · intro k hk x hx y hy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · exact (hS.1 _ _).trans ((hOrd' _ hx _ hy).trans (hS.1 _ _).symm)
    · by_cases hX : x=0
      · have hg : g x=0 := (hZero x hx).2 hX
        subst x
        rw [hg,pure_row_one_zero_diag hS le_rfl,pure_row_one_zero_diag hS le_rfl]
        exact (hZero y hy).symm
      · have hx0 := pos_of_ne_zero hX
        have hg0 := pos_of_ne_zero (fun he => hX ((hZero x hx).1 he))
        rw [← hOld _ (hF _ hy) _ hx0,← hOld _ ((hG _ hy).trans_le hac) _ hg0,
          shift _ hx,shift _ hy]
        exact hRows 1 hN _ (mem x hx) _ (mem y hy)


theorem local_first_to_actual_finite {n : ℕ} {R S : Rows} (hR : presents (· ≤ n) false R) (hN : 1 ≤ n)
    (hS : presents (· ≤ 1) false S) {L a c : Ord} (ha : 0<a) (hac : a≤c)
    (hRoot : R 1 L (L+c)) (hBefore : LocalFirstAgreement R S L c)
    (hNo : ∀ x y, L<y → y≤L+c → ∀ k, 2≤k → k≤n → (R k x y ↔ x=y))
    (hRel : S 1 a c) : R 1 (L+a) (L+c) := by
  refine (rowOne_iff_finiteCopy hR hN _ _).mpr
    ⟨(isNormal_add_right L).monotone hac,?_⟩
  intro F hF
  let H := insert 0 ((F.filter (L≤·)).image (·-L))
  have hH : ∀ x∈H, x<c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ha.trans_le hac
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have hF' := Finset.mem_filter.mp hy
      exact (add_lt_add_iff_left L).1 ((Ordinal.add_sub_cancel_of_le hF'.2).symm ▸ hF y hF'.1)
  obtain ⟨g,hg,hFix,hOrd,hRel',_⟩ := (rowOne_iff_finiteCopy hS le_rfl _ _).mp hRel |>.2 H hH
  have h0 : (0 : Ord)∈H := Finset.mem_insert_self _ _
  have hG0 := hFix 0 h0 ha
  have member (x : Ord) (hx : x∈F) (hX : L≤x) : x-L∈H :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hX⟩))
  let f (x : Ord) := if x<L then x else L+g (x-L)
  have fo (x : Ord) (hx : x<L) : f x=x := if_pos hx
  have fn (x : Ord) (hx : L≤x) : f x=L+g (x-L) := if_neg hx.not_gt
  have sx (x : Ord) (hx : L≤x) : L+(x-L)=x := Ordinal.add_sub_cancel_of_le hx
  have hZero (x : Ord) (hx : x∈H) : g x=0 ↔ x=0 := by
    have ht : x≤0 ↔ g x≤0 := by simpa only [hG0] using hOrd x hx 0 h0
    exact ⟨fun hz => le_antisymm (ht.mpr hz.le) zero_le,
      fun hx => le_antisymm (ht.mp hx.le) zero_le⟩
  have hAbove (x : Ord) (hx : x∈F) (hX : L<x) : L<f x := by
    rw [fn _ hX.le]
    exact lt_add_of_pos_right _ (pos_of_ne_zero (fun e =>
      (Ordinal.sub_ne_zero_iff_lt.mpr hX) ((hZero _ (member x hx hX.le)).1 e)))
  have hBelow (x : Ord) (hx : x∈F) : f x<L+a := by
    by_cases hX : x<L
    · rw [fo _ hX]
      exact hX.trans_le le_self_add
    · rw [fn _ (le_of_not_gt hX)]
      exact (isNormal_add_right L).strictMono (hg _ (member x hx (le_of_not_gt hX)))
  have sameCut (x : Ord) (hx : x≤L) : f x=x := by
    rcases hx.lt_or_eq with h|rfl
    · exact fo x h
    · rw [fn _ le_rfl,Ordinal.sub_self,hG0,add_zero]
  have ord (x : Ord) (hx : x∈F) (y : Ord) (hy : y∈F) : x≤y ↔ f x≤f y := by
    by_cases hX : x<L <;> by_cases hY : y<L
    · rw [fo _ hX,fo _ hY]
    · rw [fo _ hX,fn _ (le_of_not_gt hY)]
      exact iff_of_true (hX.le.trans (le_of_not_gt hY)) (hX.le.trans le_self_add)
    · rw [fn _ (le_of_not_gt hX),fo _ hY]
      exact iff_of_false (hY.trans_le (le_of_not_gt hX)).not_ge (hY.trans_le le_self_add).not_ge
    · rw [fn _ (le_of_not_gt hX),fn _ (le_of_not_gt hY),add_le_add_iff_left]
      have e := hOrd _ (member x hx (le_of_not_gt hX)) _ (member y hy (le_of_not_gt hY))
      exact (show x≤y ↔ L+(x-L)≤L+(y-L) from by
        rw [sx _ (le_of_not_gt hX),sx _ (le_of_not_gt hY)]).trans ((add_le_add_iff_left L).trans e)
  have eq (x : Ord) (hx : x∈F) (y : Ord) (hy : y∈F) : x=y ↔ f x=f y := by
    rw [le_antisymm_iff,le_antisymm_iff,ord _ hx _ hy,ord _ hy _ hx]
  refine ⟨f,hBelow,?_,ord,?_,by simp⟩
  · intro x hx hxA
    by_cases hX : x<L
    · exact fo _ hX
    · have H' := le_of_not_gt hX
      rw [fn _ H',hFix _ (member x hx H') ((add_lt_add_iff_left L).1 ((sx _ H').symm ▸ hxA)),sx _ H']
  · intro k hk x hx y hy
    rcases Nat.eq_zero_or_pos k with rfl|hK
    · exact (hR.1 _ _).trans ((ord _ hx _ hy).trans (hR.1 _ _).symm)
    by_cases hY : y≤L
    · by_cases hX : x≤L
      · rw [sameCut _ hX,sameCut _ hY]
      · have hx' := lt_of_not_ge hX
        have hLt := (hY.trans_lt hx').not_ge
        exact iff_of_false (fun he => hLt (presented_row_le hR hk he))
          (fun he => hLt ((ord _ hx _ hy).mpr (presented_row_le hR hk he)))
    · have hy' := lt_of_not_ge hY
      have hB : f y≤L+c := (hBelow _ hy).le.trans ((isNormal_add_right L).monotone hac)
      by_cases he : k=1
      · subst k
        by_cases hX : x<L
        · rw [fo _ hX]
          exact (rowOne_after_reached_root hR hN hX.le hy'.le (hF _ hy).le hRoot).trans
            (rowOne_after_reached_root hR hN hX.le (hAbove _ hy hy').le hB hRoot).symm
        · have hx' := le_of_not_gt hX
          by_cases hE : x=L
          · subst x
            rw [sameCut _ le_rfl]
            exact iff_of_true (rowOne_between hR hN hy'.le (hF _ hy).le hRoot)
              (rowOne_between hR hN (hAbove _ hy hy').le hB hRoot)
          · have xoff := member x hx hx'
            have yoff := member y hy hy'.le
            have hP : 0<x-L := pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr (lt_of_le_of_ne hx' (Ne.symm hE)))
            have hP' : 0<g (x-L) := pos_of_ne_zero (fun h => hP.ne' ((hZero _ xoff).mp h))
            rw [fn _ hx',fn _ hy'.le,hBefore _ ((hg _ yoff).trans_le hac) _ hP']
            have H' := hBefore (y-L) (hH _ yoff) (x-L) hP
            rw [sx _ hx',sx _ hy'.le] at H'
            exact H'.trans (hRel' 1 le_rfl _ xoff _ yoff)
      · have hK2 : 2≤k := by omega
        exact (hNo _ _ hy' (hF _ hy).le _ hK2 hk).trans
          ((eq _ hx _ hy).trans (hNo _ _ (hAbove _ hy hy') hB _ hK2 hk).symm)

theorem interior_first_row_agreement_finite {n : ℕ} {R S : Rows} (hR : presents (· ≤ n) false R) (hN : 1 ≤ n)
    (hS : presents (· ≤ 1) false S) {L τ : Ord}
    (hRoot : R 1 L (L+τ))
    (hNo : ∀ x y, L<y → y≤L+τ → ∀ k, 2≤k → k≤n → (R k x y ↔ x=y)) :
    ∀ c≤τ, ∀ a, 0<a → (R 1 (L+a) (L+c) ↔ S 1 a c) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c IH =>
    intro hc a ha
    have hOld : LocalFirstAgreement R S L c := fun y hy x hx => IH y hy (hy.le.trans hc) x hx
    by_cases hac : a≤c
    · exact ⟨local_first_from_actual_finite hR hN hS ha hac hOld,
        local_first_to_actual_finite hR hN hS ha hac
          (rowOne_between hR hN le_self_add ((isNormal_add_right L).monotone hc) hRoot) hOld
          (fun x y hy hy' k hk hK => hNo x y hy (hy'.trans ((isNormal_add_right L).monotone hc)) k hk hK)⟩
    · exact iff_of_false (fun he => hac ((add_le_add_iff_left L).1 (presented_row_le hR hN he)))
        (fun he => hac (presented_row_le hS le_rfl he))

/-- Cofinal incoming first-row predecessors translate to the positive offsets
of a reached tail. The right endpoint is retained. -/
theorem cofinal_predecessors_shift
    {n : ℕ} {R S : Rows} (hR : presents (· ≤ n) false R) (hN : 1 ≤ n)
    (hS : presents (· ≤ 1) false S) {L c : Ord}
    (hLc : L < c) (hRoot : R 1 L c)
    (hNo : ∀ x y, L < y → y ≤ c → ∀ k, 2 ≤ k → k ≤ n → (R k x y ↔ x = y))
    (hC : ∀ p < c, ∃ x < c, p < x ∧ R 1 x c) :
    ∀ p < c - L, ∃ x < c - L, p < x ∧ S 1 x (c - L) := by
  have hshift : L + (c - L) = c := Ordinal.add_sub_cancel_of_le hLc.le
  have hRoot' : R 1 L (L + (c - L)) := by simpa only [hshift] using hRoot
  have hNo' : ∀ x y, L < y → y ≤ L + (c - L) →
      ∀ k, 2 ≤ k → k ≤ n → (R k x y ↔ x = y) := by
    simpa only [hshift] using hNo
  have hA := interior_first_row_agreement_finite hR hN hS hRoot' hNo'
  intro p hp
  have hp' : L + p < c := by
    rw [← hshift]
    exact (add_lt_add_iff_left L).2 hp
  obtain ⟨x, hx, hpx, hxc⟩ := hC (L + p) hp'
  have hLx : L < x := le_self_add.trans_lt hpx
  have hxshift : L + (x - L) = x := Ordinal.add_sub_cancel_of_le hLx.le
  have hx0 : 0 < x - L := pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr hLx)
  refine ⟨x - L, ?_, ?_, ?_⟩
  · apply (add_lt_add_iff_left L).1
    simpa only [hxshift, hshift] using hx
  · apply (add_lt_add_iff_left L).1
    simpa only [hxshift] using hpx
  · have he := hA (c - L) le_rfl (x - L) hx0
    rw [hxshift, hshift] at he
    exact he.1 hxc

/-- Every positive point below an omega stack is in a block whose left
endpoint is strictly earlier, including points at block boundaries. -/
theorem exists_preceding_block {δ c : Ord} (h0 : 0 < c) (hc : c < δ * ω) :
    ∃ p < c, c ≤ p + δ := by
  obtain ⟨q, hq, hcq⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hc
  obtain ⟨n, rfl⟩ := lt_omega0.1 hq
  have hfinite : ∀ m : ℕ, c ≤ δ * (m : Ord) → ∃ p < c, c ≤ p + δ := by
    intro m
    induction m with
    | zero =>
      intro hle
      exact False.elim (h0.not_ge (by simpa using hle))
    | succ m ih =>
      intro hle
      by_cases hprev : c ≤ δ * (m : Ord)
      · exact ih hprev
      · refine ⟨δ * (m : Ord), lt_of_not_ge hprev, ?_⟩
        simpa only [Nat.cast_succ, mul_add_one] using hle
  exact hfinite n hcq.le

/-- The semantic pure-R₁ incoming-predecessor obstruction extends through
every positive ordinal below ε₀·ω, without an arithmetic periodicity supplier. -/
theorem no_cofinal_pureR1_predecessors_of_lt_epsilon_mul_omega {c : Ord}
    (h0 : 0 < c) (hc : c < ε₀ * ω) :
    ¬ ∀ p < c, ∃ x < c, p < x ∧ R1Calculator.PureR1.R1 x c := by
  intro hC
  obtain ⟨p, hp, hce⟩ := exists_preceding_block h0 hc
  obtain ⟨L, hLc, hpL, hRoot⟩ := hC p hp
  have hRoot' : canon (· ≤ 1) false 1 L c :=
    (RnSemanticPresentation.canonical_first_iff L c).2 hRoot
  have hC' : ∀ p < c, ∃ x < c, p < x ∧ canon (· ≤ 1) false 1 x c := by
    intro p hp
    obtain ⟨x, hx, hpx, hrel⟩ := hC p hp
    exact ⟨x, hx, hpx, (RnSemanticPresentation.canonical_first_iff x c).2 hrel⟩
  have hshift := cofinal_predecessors_shift (presents_canon (· ≤ 1) false) le_rfl
    (presents_canon (· ≤ 1) false) hLc hRoot'
    (fun _ _ _ _ k hk hk' => False.elim (by omega)) hC'
  have hq0 : 0 < c - L := pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr hLc)
  have hqe : c - L ≤ ε₀ := by
    apply (add_le_add_iff_left L).1
    rw [Ordinal.add_sub_cancel_of_le hLc.le]
    exact hce.trans (add_le_add_left hpL.le ε₀)
  apply no_cofinal_pureR1_predecessors_of_le_epsilon hq0 hqe
  intro q hq
  obtain ⟨x, hx, hqx, hrel⟩ := hshift q hq
  exact ⟨x, hx, hqx, (RnSemanticPresentation.canonical_first_iff x (c - L)).1 hrel⟩

/-- Every proper pure-R₂ source satisfies the candidate sharp lower bound.
The source induction eliminates smaller proper pairs before applying the
closed initial reduct. Actual pair existence at the bound is not asserted. -/
theorem second_source_ge_epsilon_mul_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (h : rows 2 a b) : ε₀ * ω ≤ a := by
  have hnone : ∀ a : Ord, a < ε₀ * ω → ∀ b, a < b → rows 2 a b → False := by
    intro a
    refine WellFoundedLT.induction
      (motive := fun a => a < ε₀ * ω → ∀ b, a < b → rows 2 a b → False) a ?_
    intro a ih ha b hab h
    have hT : PairTargetsAbove rows a := by
      intro x y hxy hrel
      by_contra hn
      have hya : y < a := lt_of_not_ge hn
      exact ih x (hxy.trans hya) ((hxy.trans hya).trans ha) y hxy hrel
    have h0 := (strict_row_source_isLimit hR
      (by decide : 0 < 2) (by decide) hab h).bot_lt
    have hC := strict_higher_incoming_rowOne hR
      (by decide) (by decide : 2 ≤ 2) (by decide) hab h
    apply no_cofinal_pureR1_predecessors_of_lt_epsilon_mul_omega h0 ha
    intro p hp
    obtain ⟨x, hx, hpx, hxa⟩ := hC p hp
    exact ⟨x, hx, hpx,
      (RnGapReduction.first_iff_pureR1_upto hR hT a le_rfl x).1 hxa⟩
  by_contra hn
  exact hnone a (lt_of_not_ge hn) b hab h

/-- Target limitness strengthens the successor bound to ε₀·ω+ω.
The exact first target ε₀·(ω+1) remains a separate obligation. -/
theorem second_target_ge_epsilon_mul_omega_add_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (hab : a < b) (h : rows 2 a b) : ε₀ * ω + ω ≤ b := by
  have hlim := strict_higher_row_target_isLimit hR
    (by decide : 2 ≤ 2) (by decide) hab h
  have hdvd : (ω : Ord) ∣ b :=
    isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
  simpa only [opow_one] using R1Calculator.add_principal_le_of_dvd
    (d := (1 : Ord)) ((second_source_ge_epsilon_mul_omega hR hab h).trans_lt hab)
    (by simpa only [opow_one] using hdvd)

/-- Every proper pure-R₂ target lies above the strengthened threshold. -/
theorem pairTargets_epsilon_mul_omega_add_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    PairTargetsAbove rows (ε₀ * ω + ω) :=
  fun _ _ hab h => second_target_ge_epsilon_mul_omega_add_omega hR hab h

theorem epsilon_le_epsilon_mul_omega : (ε₀ : Ord) ≤ ε₀ * ω := by
  simpa only [mul_one] using mul_le_mul_right
    (show (1 : Ord) ≤ ω from one_lt_omega0.le) (ε₀ : Ord)

theorem epsilon_le_gap_threshold : (ε₀ : Ord) ≤ ε₀ * ω + ω :=
  epsilon_le_epsilon_mul_omega.trans le_self_add

/-- The unconditional least-maximum gap now extends through all finite
successors of ε₀·ω. Coverability and a greatest designated point remain. -/
theorem epsilon_mul_omega_gap {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ * ω + ω ≤ leastVal rows P d :=
  RnGapReduction.leastExtent_gap_of_pairTargets hR
    (pairTargets_epsilon_mul_omega_add_omega hR) epsilon_le_gap_threshold hP d hd

/-- The high side of the strengthened gap is exactly a proper positive
second-row constraint. This concerns the least maximum, not internal points. -/
theorem high_extent_iff_strictSecond_at_epsilon_mul_omega {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    ε₀ * ω + ω ≤ leastVal rows P d ↔ ∃ i j, i < j ∧ P.rel 2 i j :=
  RnGapReduction.high_extent_iff_strictSecond hR
    (pairTargets_epsilon_mul_omega_add_omega hR) epsilon_le_gap_threshold hP d hd

/-- Neither ε₀·ω nor any of its finite successors is the least maximum of
a coverable finite positive pure-R₂ diagram. -/
theorem epsilon_mul_omega_finite_extents_excluded {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) (m : ℕ) :
    leastVal rows P d ≠ ε₀ * ω + (m : Ord) := by
  rcases epsilon_mul_omega_gap hR hP d hd with hsmall | hbig
  · exact ne_of_lt (hsmall.trans_le (epsilon_le_epsilon_mul_omega.trans le_self_add))
  · exact ne_of_gt (((add_lt_add_iff_left (ε₀ * ω)).2 (natCast_lt_omega0 m)).trans_le hbig)

/-- In particular the former ε₀·ω extent probe is now excluded without
the exact numerical first-target theorem. -/
theorem epsilon_mul_omega_extent_excluded {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠ ε₀ * ω := by
  simpa only [Nat.cast_zero, add_zero] using
    epsilon_mul_omega_finite_extents_excluded hR hP d hd 0

/-- The canonical first source obeys the same bound if proper pairs exist. -/
theorem firstSource_ge_epsilon_mul_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (hne : HasStrictSecond rows) :
    ε₀ * ω ≤ firstSource rows := by
  have h := firstPair_minima hR (by decide) (by decide) hne
  exact second_source_ge_epsilon_mul_omega hR h.lt h.rel

/-- The canonical first target obeys the strengthened limit bound. -/
theorem firstTarget_ge_epsilon_mul_omega_add_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (hne : HasStrictSecond rows) :
    ε₀ * ω + ω ≤ firstTarget rows := by
  have h := firstPair_minima hR (by decide) (by decide) hne
  exact second_target_ge_epsilon_mul_omega_add_omega hR h.lt h.rel

end LogicUnity.CrossRepo.RnSharpSourceBound

#print axioms LogicUnity.CrossRepo.RnSharpSourceBound.interior_first_row_agreement_finite

#print axioms LogicUnity.CrossRepo.RnSharpSourceBound.no_cofinal_pureR1_predecessors_of_lt_epsilon_mul_omega
#print axioms LogicUnity.CrossRepo.RnSharpSourceBound.second_source_ge_epsilon_mul_omega
#print axioms LogicUnity.CrossRepo.RnSharpSourceBound.second_target_ge_epsilon_mul_omega_add_omega
#print axioms LogicUnity.CrossRepo.RnSharpSourceBound.epsilon_mul_omega_gap
#print axioms LogicUnity.CrossRepo.RnSharpSourceBound.epsilon_mul_omega_finite_extents_excluded

import LogicUnity.CrossRepo.ImageCoreStages
import R1Calculator.Correctness

/-! # `ImageCore` (`I`-Side) Stage-1 `Covers` Through `ω³ + 7`, Full `< ω³` `SubtleOmega.Fact` Classification, and 3-Level 2-Spaced Parity Law at `ω³`

Addresses `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side)
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses):

1. **General `NoCrossing` + crossing-pin kill law (`not_fact_of_noCrossing_pin`)**:
   If `NoCrossing a`, `Fact zs l` is nontrivial with `zs[0] = a`, and `Fact ts m` is nontrivial
   with `ts[0] = a` and `ts.getLast < zs.getLast`, then `ts.getLast < zs[l]`.

2. **Uniform `ω`-step and `ω²`-step classification blocks**:
   - `BoundedBelow (p + ω)` propagates across every `ω`-step `p + ω * (j + 1)`, forcing every
     nontrivial `Fact` starting at `p + ω * (j + 1)` to be `[λ, λ + 1, λ + 2]` (`l = 1`).
   - `BoundedBelow (base + ω)` propagates across `base + ω²`: at `a = base + ω²`,
     `Fact [a, a + 1, a + 2] 1` holds, every strictly increasing `ys` with `ys[0] = a`,
     `ys[m] = a + 3`, `ys.getLast = a + 4`, `ys.length = m + 2`, `0 < m` is a `Fact`
     (in particular `[a, a + 3, a + 4]` at `l = 1` and `[a, a + 1, a + 3, a + 4]` at `l = 2`),
     and every nontrivial `Fact` starting at `a` has `zs.getLast ≤ a + 4`.
   - Inducting over `k : ℕ` yields the complete classification below `ω³`:
     `NoCrossing (ω ^ 3)` and `zs.getLast ≤ zs[0] + 4` for every nontrivial `Fact` starting `< ω³`.

3. **Exact `ω³`-boundary 3-level 2-spaced parity law**:
   - `Fact [ω³, ω³ + 1, ω³ + 2] 1`, `Fact [ω³, ω³ + 3, ω³ + 4] 1`, `Fact [ω³, ω³ + 5, ω³ + 6] 1`
     all hold;
   - `¬ Fact [ω³, ω³ + 2, ω³ + 3] 1`, `¬ Fact [ω³, ω³ + 4, ω³ + 5] 1`;
   - Every nontrivial `Fact zs l` with `zs[0] = ω³` satisfies `zs.getLast ≤ ω³ + 6`
     (hence `¬ Fact [ω³, b, c] 1` for all `b ≥ ω³ + 6`, and `NoCrossing (ω³ + 7)`).

4. **General Finite-Block Pinning Gluing Theorem & Unconditional ZFC `Covers (ω³ + 7) S_I`**:
   - `covers_stageOneI_of_noCrossing_pinnedBlock`: if `α ≤ S_I`, `NoCrossing α`, and a finite
     set `P ⊆ Set.Iio α` pins `[α, ∞)` upward under every `Copy 0`, then `Covers α S_I`.
   - `omega_cube_add_six_lt_stageOneI`: `ω³ + 6 < S_I`.
   - `covers_omega_cube_add_seven_stageOneI`: `Covers (ω³ + 7) S_I` (hence `Covers (ω² + 1) S_I`,
     `Covers (ω² + 5) S_I`, `Covers (ω³) S_I`, and `∀ p ≤ ω³ + 7, ImageCore.next p = S_I`).
   - `exists_omega_cube_add_seven_le_failing_threshold`: if `S_I < C_I`, the least failing
     successor-threshold `q` satisfies `ω³ + 7 ≤ q < S_I`.

5. **`R1Calculator` kernel checks (`by decide`)** at `ω²` and `ω³`, exhibiting the 3-level
   2-spaced parity divergence between `SubtleOmega.Fact` (odd offsets `1, 3, 5`, max top `ω³ + 6`)
   and Carlson's `PureR1.R1` (consecutive offsets `1, 2, 3`, `endpoint (ω³) = ω³ + 3`).
-/

namespace LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers

open Ordinal Order
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

/-! ### 1. Basic `SubtleOmega.Fact` helpers, `NoCrossing`, and the crossing-pin kill law -/

section BasicFact

/-- Every strictly increasing list of length `l + 1` (`0 < l`) is vacuously a `SubtleOmega.Fact`. -/
theorem fact_of_len_eq_succ {zs : List O} {l : ℕ}
    (hinc : zs.Pairwise (· < ·)) (hl : 0 < l) (hlen : zs.length = l + 1) :
    SubtleOmega.Fact zs l := by
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let c := zs.getLast hne
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  refine fact_of_basic hc ⟨⟨hinc, hl, by omega⟩, ?_, ?_⟩ ?_
  · intro F _
    refine ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, ?_, fun ys m h _ => by simpa using h⟩
    intro i a b _ hb _
    have hbi := (List.getElem?_eq_some_iff.mp hb).1
    simp [hlen] at hbi
  · intro _ _
    omega
  · rintro ⟨_, _⟩
    omega

/-- In any nontrivial `Fact zs l` (`l + 2 ≤ zs.length`), `zs[0]` is a limit ordinal
(`Order.IsSuccLimit zs[0]`), hence `ω ≤ zs[0]`. -/
theorem fact_head_isSuccLimit_of_nontrivial {zs : List O} {l : ℕ}
    (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length) :
    Order.IsSuccLimit (zs[0]'(by omega)) := by
  classical
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let c := zs.getLast hne
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold hc hf).1.2.1
  have h0_lt : 0 < zs.length := by omega
  have hl_lt : l < zs.length := by omega
  have hlast_idx : zs.length - 1 < zs.length := by omega
  have hc_eq : zs[zs.length - 1]'hlast_idx = c := (List.getLast_eq_getElem hne).symm
  have hz0_lt_zl : zs[0]'h0_lt < zs[l]'hl_lt :=
    List.pairwise_iff_getElem.mp hsh.1 0 l h0_lt hl_lt hsh.2.1
  have hzl_lt_c : zs[l]'hl_lt < c := by
    rw [← hc_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) hl_lt hlast_idx (by omega)
  have hz0_lt_c : zs[0]'h0_lt < c := hz0_lt_zl.trans hzl_lt_c
  have hdrop0 : zs.dropLast[0]? = some (zs[0]'h0_lt) := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem h0_lt]
  have hdropl : zs.dropLast[0 + l]? = some (zs[l]'hl_lt) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem hl_lt]
  have hpos : 0 < zs[0]'h0_lt := by
    let F : Finset O := {zs[0]'h0_lt, zs[l]'hl_lt}
    have hlow : ∀ y ∈ F, y < c := by
      intro y hy
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hz0_lt_c
      · exact hzl_lt_c
    obtain ⟨h, hmono, _, hpin, _⟩ := hrefl F hlow
    have h1 : h (zs[l]'hl_lt) = zs[0]'h0_lt :=
      hpin 0 (zs[0]'h0_lt) (zs[l]'hl_lt) hdrop0 hdropl (by simp [F])
    have h2 : h (zs[0]'h0_lt) < zs[0]'h0_lt :=
      calc h (zs[0]'h0_lt) < h (zs[l]'hl_lt) :=
            hmono _ (by simp [F]) _ (by simp [F]) hz0_lt_zl
        _ = zs[0]'h0_lt := h1
    exact lt_of_le_of_lt zero_le h2
  have hnotmin : ¬ IsMin (zs[0]'h0_lt) := by
    intro hmin
    exact (not_lt_of_ge (hmin zero_le)) hpos
  refine ⟨hnotmin, ?_⟩
  intro p hp
  have hp_lt_c : p < c := hp.lt.trans hz0_lt_c
  let F : Finset O := {p, zs[0]'h0_lt, zs[l]'hl_lt}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hp_lt_c
    · exact hz0_lt_c
    · exact hzl_lt_c
  obtain ⟨h, hmono, hfix, hpin, _⟩ := hrefl F hlow
  have hp_lt_all : ∀ z ∈ zs.dropLast, p < z := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hp.lt
    · exact hp.lt.trans
        (List.pairwise_iff_getElem.mp hsh.1 0 j h0_lt (by simp at hj; omega) hjpos)
  have hfp : h p = p := hfix p (by simp [F]) hp_lt_all
  have hfl : h (zs[l]'hl_lt) = zs[0]'h0_lt :=
    hpin 0 (zs[0]'h0_lt) (zs[l]'hl_lt) hdrop0 hdropl (by simp [F])
  have hlt1 : p < h (zs[0]'h0_lt) :=
    calc p = h p := hfp.symm
      _ < h (zs[0]'h0_lt) := hmono p (by simp [F]) (zs[0]'h0_lt) (by simp [F]) hp.lt
  have hlt2 : h (zs[0]'h0_lt) < zs[0]'h0_lt :=
    calc h (zs[0]'h0_lt) < h (zs[l]'hl_lt) :=
          hmono (zs[0]'h0_lt) (by simp [F]) (zs[l]'hl_lt) (by simp [F]) hz0_lt_zl
      _ = zs[0]'h0_lt := hfl
  exact hp.2 hlt1 hlt2

private theorem omega0_le_of_isSuccLimit {x : O} (hlim : Order.IsSuccLimit x) : (ω : O) ≤ x := by
  have hnat : ∀ n : ℕ, (n : O) < x := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero]
      by_contra h
      have hx0 : x = 0 := le_antisymm (not_lt.mp h) zero_le
      exact hlim.1 (fun y _ => hx0 ▸ zero_le)
    | succ n ih =>
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact hlim.succ_lt ih
  rw [Ordinal.omega0_le]
  exact fun n => (hnat n).le

/-- No nontrivial `SubtleOmega.Fact` crosses `α`: every nontrivial `Fact` starting `< α`
has all elements `< α`. -/
def NoCrossing (α : O) : Prop :=
  ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
    zs[0]'(by omega) < α → ∀ z ∈ zs, z < α

theorem noCrossing_getLast {α : O} (hnc : NoCrossing α) {zs : List O} {l : ℕ}
    (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) < α) :
    zs.getLast (by intro h; simp [h] at hlen) < α :=
  hnc zs l hf hlen h0 _ (List.getLast_mem _)

/-- **Crossing-pin kill law**: if `NoCrossing a`, `Fact zs l` is nontrivial with `zs[0] = a`,
and `Fact ts m` is nontrivial with `ts[0] = a` and `ts.getLast < zs.getLast`, then
`ts.getLast < zs[l]`. -/
theorem lt_pin_of_noCrossing_fact {a : O} (hnc : NoCrossing a)
    {zs : List O} {l : ℕ} (hzf : SubtleOmega.Fact zs l) (hzlen : l + 2 ≤ zs.length)
    (hz0 : zs[0]'(by omega) = a)
    {ts : List O} {m : ℕ} (htf : SubtleOmega.Fact ts m) (htlen : m + 2 ≤ ts.length)
    (ht0 : ts[0]'(by omega) = a)
    (htlast_lt : ts.getLast (by intro h; simp [h] at htlen) <
      zs.getLast (by intro h; simp [h] at hzlen)) :
    ts.getLast (by intro h; simp [h] at htlen) < zs[l]'(by omega) := by
  classical
  by_contra hle
  have hpin_le : zs[l]'(by omega) ≤ ts.getLast (by intro h; simp [h] at htlen) := not_lt.mp hle
  have hshz := fact_shape hzf
  have hsht := fact_shape htf
  have hzne : zs ≠ [] := by intro h; simp [h] at hzlen
  have htne : ts ≠ [] := by intro h; simp [h] at htlen
  let c := zs.getLast hzne
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hzne
  have hrefl := (fact_unfold hc hzf).1.2.1
  let F : Finset O := ts.toFinset ∪ {zs[l]'(by omega)}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton] at hy
    rcases hy with hyt | rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyt
      have hle_last : ts[j] ≤ ts.getLast htne := by
        rw [List.getLast_eq_getElem htne]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with heq | hlt
        · simp [heq]
        · exact (List.pairwise_iff_getElem.mp hsht.1 j (ts.length - 1) hj (by omega) hlt).le
      exact hle_last.trans_lt htlast_lt
    · rw [show c = zs[zs.length - 1]'(by omega) from (List.getLast_eq_getElem hzne)]
      exact List.pairwise_iff_getElem.mp hshz.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  obtain ⟨h, hmono, _, hpin, hpres⟩ := hrefl F hlow
  have hdrop0 : zs.dropLast[0]? = some a := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hz0]
  have hdropl : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
  have hfl : h (zs[l]'(by omega)) = a :=
    hpin 0 a (zs[l]'(by omega)) hdrop0 hdropl (by simp [F])
  have ha_mem_F : a ∈ F := by
    simp only [F, Finset.mem_union, List.mem_toFinset]
    exact Or.inl (ht0 ▸ List.getElem_mem (by omega))
  have htlast_mem_F : ts.getLast htne ∈ F := by
    simp only [F, Finset.mem_union, List.mem_toFinset]
    exact Or.inl (List.getLast_mem htne)
  have hzl_mem_F : zs[l]'(by omega) ∈ F := by simp [F]
  have ha_lt_zl : a < zs[l]'(by omega) := by
    rw [← hz0]
    exact List.pairwise_iff_getElem.mp hshz.1 0 l (by omega) (by omega) hshz.2.1
  have hha_lt : h a < a :=
    (hmono a ha_mem_F (zs[l]'(by omega)) hzl_mem_F ha_lt_zl).trans_eq hfl
  have ha_le_htlast : a ≤ h (ts.getLast htne) := by
    rcases hpin_le.eq_or_lt with heq | hlt
    · rw [← hfl, heq]
    · rw [← hfl]
      exact (hmono (zs[l]'(by omega)) hzl_mem_F (ts.getLast htne) htlast_mem_F hlt).le
  have hts_below : BelowR SubtleOmega.Fact c ts m :=
    ⟨htf, fun d hd => by
      rw [List.getLast?_eq_some_getLast htne] at hd
      cases hd
      exact htlast_lt⟩
  have hts_img : SubtleOmega.Fact (ts.map h) m :=
    (hpres ts m hts_below (fun y hy => by simp [F, hy])).1
  have hhead_img : (ts.map h)[0]'(by simp; omega) < a := by
    rw [List.getElem_map, ht0]
    exact hha_lt
  have hlast_img_mem : h (ts.getLast htne) ∈ ts.map h :=
    List.mem_map_of_mem (List.getLast_mem htne)
  have hlt := hnc (ts.map h) m hts_img (by simp; omega) hhead_img _ hlast_img_mem
  exact not_lt_of_ge ha_le_htlast hlt

/-- If `f` is strictly increasing on `{a + j | j ≤ n}`, then `f a + n ≤ f (a + n)`. -/
theorem add_nat_le_of_strictMono_chain {f : O → O} {a : O} :
    ∀ n : ℕ, (∀ i j : ℕ, i < j → j ≤ n → f (a + (i : O)) < f (a + (j : O))) →
      f a + (n : O) ≤ f (a + (n : O))
  | 0, _ => by simp
  | n + 1, hmono => by
    have ih := add_nat_le_of_strictMono_chain n (fun i j hij hj => hmono i j hij (by omega))
    have hlt : f (a + (n : O)) < f (a + ((n + 1 : ℕ) : O)) :=
      hmono n (n + 1) (Nat.lt_succ_self n) le_rfl
    have h1 : f a + ((n + 1 : ℕ) : O) = Order.succ (f a + (n : O)) := by
      rw [Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
    rw [h1]
    exact Order.succ_le_of_lt (ih.trans_lt hlt)

/-- If a strictly increasing list `zs` starts at `a` and has `zs.getLast ≤ a + n`,
then `zs.length ≤ n + 1`. -/
theorem length_le_of_pairwise_head_last {zs : List O} {a : O} {n : ℕ}
    (hpw : zs.Pairwise (· < ·)) (hne : zs ≠ [])
    (h0 : a ≤ zs[0]'(List.length_pos_of_ne_nil hne))
    (hlast : zs.getLast hne ≤ a + (n : O)) :
    zs.length ≤ n + 1 := by
  have hstep : ∀ k : ℕ, (hk : k < zs.length) → a + (k : O) ≤ zs[k]'hk := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have hk' : k < zs.length := by omega
      have hlt : zs[k]'hk' < zs[k + 1]'hk :=
        List.pairwise_iff_getElem.mp hpw k (k + 1) hk' hk (Nat.lt_succ_self k)
      have h1 : a + ((k + 1 : ℕ) : O) = Order.succ (a + (k : O)) := by
        rw [Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
      rw [h1]
      exact Order.succ_le_of_lt ((ih hk').trans_lt hlt)
  have hlen_pos : 0 < zs.length := List.length_pos_of_ne_nil hne
  have hlast_ge : a + ((zs.length - 1 : ℕ) : O) ≤ a + (n : O) := by
    calc a + ((zs.length - 1 : ℕ) : O)
        ≤ zs[zs.length - 1]'(by omega) := hstep (zs.length - 1) (by omega)
      _ = zs.getLast hne := (List.getLast_eq_getElem hne).symm
      _ ≤ a + (n : O) := hlast
  have hnat : ((zs.length - 1 : ℕ) : O) ≤ (n : O) := (add_le_add_iff_left a).mp hlast_ge
  have hnat' : zs.length - 1 ≤ n := Nat.cast_le.mp hnat
  omega

/-- Every strictly increasing list of length `3` starting at `a` with last element `≤ a + 2`
is `[a, a + 1, a + 2]`. -/
theorem eq_triple_of_head_last_le_two {zs : List O} {a : O}
    (hpw : zs.Pairwise (· < ·)) (hlen : 3 ≤ zs.length)
    (h0 : zs[0]'(by omega) = a)
    (hlast : zs.getLast (by intro h; simp [h] at hlen) ≤ a + 2) :
    zs = [a, a + 1, a + 2] := by
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hlen_le : zs.length ≤ 3 :=
    length_le_of_pairwise_head_last hpw hne h0.ge (by simpa using hlast)
  have hlen3 : zs.length = 3 := le_antisymm hlen_le hlen
  match zs, hlen3 with
  | [x, y, z], _ =>
    simp only [List.getElem_cons_zero] at h0
    subst h0
    simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast
    have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (by simp)
    have hyz : y < z := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 z (by simp)
    have hy1 : x + 1 ≤ y := Order.succ_le_of_lt hxy
    have hz2 : x + 2 ≤ z := by
      have h1 : y + 1 ≤ z := Order.succ_le_of_lt hyz
      calc x + 2 = (x + 1) + 1 := by rw [add_assoc]; norm_num
        _ ≤ y + 1 := add_le_add_left hy1 1
        _ ≤ z := h1
    have hz_eq : z = x + 2 := le_antisymm hlast hz2
    have hy_le : y ≤ x + 1 := by
      by_contra hgt
      have h2 : x + 2 ≤ y := by
        have : (x + 1) + 1 ≤ y := Order.succ_le_of_lt (not_le.mp hgt)
        rwa [add_assoc, show (1 : O) + 1 = 2 by norm_num] at this
      exact not_lt_of_ge (hz_eq ▸ h2) hyz
    have hy_eq : y = x + 1 := le_antisymm hy_le hy1
    rw [hy_eq, hz_eq]

end BasicFact

/-! ### 2. Uniform `ω`-step and `ω²`-step classification blocks below `ω³` -/

section OmegaBlocks

/-- Every nontrivial `Fact` starting strictly below `α` has all elements `< α`
(same as `NoCrossing α`). We also use the convenient form `BoundedAt p` meaning
every nontrivial `Fact` starting `≤ p` has last element `< p + ω`. -/
def BoundedAt (p : O) : Prop :=
  ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
    zs[0]'(by omega) ≤ p → zs.getLast (by intro h; simp [h] at hlen) < p + ω

private theorem no_isSuccLimit_between_add_omega (p : O) {x : O}
    (h1 : p < x) (h2 : x < p + ω) : ¬ Order.IsSuccLimit x := by
  intro hlim
  have hsub : x - p < ω := by
    have hadd : p + (x - p) = x := Ordinal.add_sub_cancel_of_le h1.le
    rw [← hadd] at h2
    exact (add_lt_add_iff_left p).mp h2
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
  have hx : x = p + (n : O) := by rw [← hn, Ordinal.add_sub_cancel_of_le h1.le]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hx
    exact lt_irrefl _ (hx ▸ h1)
  | succ m =>
    have hsucc : Order.succ (p + (m : O)) = x := by
      rw [hx, Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
    exact hlim.2 _ (hsucc ▸ Order.covBy_succ _)

private theorem noCrossing_add_omega_of_boundedAt {p : O} (hb : BoundedAt p) :
    NoCrossing (p + ω) := by
  intro zs l hf hlen h0 z hz
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  have hz0_le : zs[0]'(by omega) ≤ p := by
    by_contra hgt
    exact no_isSuccLimit_between_add_omega p (not_le.mp hgt) h0 hlim
  have hlast_lt : zs.getLast hne < p + ω := hb zs l hf hlen hz0_le
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have hle : zs[j] ≤ zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with heq | hlt
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hsh.1 j (zs.length - 1) hj (by omega) hlt).le
  exact hle.trans_lt hlast_lt

private theorem exists_nat_above_finset_lt_add_omega (p : O) (F : Finset O) :
    ∃ K : ℕ, ∀ x ∈ F, x < p + ω → x < p + (K : O) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s _ ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases ha : a < p + ω
    · by_cases hap : a < p
      · refine ⟨max K 1, fun x hx hlt => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hap.trans_le (le_self_add)
        · exact (hK x hx' hlt).trans_le
            (add_le_add_right (Nat.cast_le.mpr (le_max_left K 1)) p)
      · have hle : p ≤ a := not_lt.mp hap
        have hsub : a - p < ω := by
          have hadd : p + (a - p) = a := Ordinal.add_sub_cancel_of_le hle
          rw [← hadd] at ha
          exact (add_lt_add_iff_left p).mp ha
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
        have ha_eq : a = p + (n : O) := by rw [← hn, Ordinal.add_sub_cancel_of_le hle]
        refine ⟨max K (n + 1), fun x hx hlt => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [ha_eq]
          exact add_lt_add_right
            (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right K (n + 1)))) p
        · exact (hK x hx' hlt).trans_le
            (add_le_add_right (Nat.cast_le.mpr (le_max_left K (n + 1))) p)
    · refine ⟨K, fun x hx hlt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact absurd hlt ha
      · exact hK x hx' hlt

/-- **Uniform `ω`-step block (part 1):** If `BoundedAt p`, then
`Fact [p + ω, p + ω + 1, p + ω + 2] 1` holds. -/
theorem fact_add_omega_triple_of_boundedAt {p : O} (hb : BoundedAt p) :
    SubtleOmega.Fact [p + ω, p + ω + 1, p + ω + 2] 1 := by
  classical
  have hnc := noCrossing_add_omega_of_boundedAt hb
  have hlt01 : p + ω < p + ω + 1 := Order.lt_succ _
  have hlt12 : p + ω + 1 < p + ω + 2 := add_lt_add_right (by norm_num) (p + ω)
  have hpw : ([p + ω, p + ω + 1, p + ω + 2] : List O).Pairwise (· < ·) := by
    simp [hlt01, hlt12, hlt01.trans hlt12]
  have hc : ([p + ω, p + ω + 1, p + ω + 2] : List O).getLast? = some (p + ω + 2) := rfl
  refine fact_of_basic hc ⟨⟨hpw, Nat.zero_lt_one, by simp⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨K, hK⟩ := exists_nat_above_finset_lt_add_omega p F
    let h : O → O := fun x =>
      if x < p + ω then x
      else if x = p + ω then p + (K : O)
      else p + ω
    have hlt_K : p + (K : O) < p + ω := add_lt_add_right (Ordinal.natCast_lt_omega0 K) p
    have hF_cases : ∀ x ∈ F, x < p + ω ∨ x = p + ω ∨ x = p + ω + 1 := by
      intro x hx
      have hxlt : x < p + ω + 2 := hlow x hx
      by_cases h1 : x < p + ω
      · exact Or.inl h1
      · right
        have hge : p + ω ≤ x := not_lt.mp h1
        rcases hge.eq_or_lt with rfl | hgt
        · exact Or.inl rfl
        · right
          have hge1 : p + ω + 1 ≤ x := Order.succ_le_of_lt hgt
          have hle1 : x ≤ p + ω + 1 := by
            have : x < Order.succ (p + ω + 1) := by
              rw [Order.succ_eq_add_one, show p + ω + 1 + 1 = p + ω + 2 by rw [add_assoc (p + ω)]; norm_num]
              exact hxlt
            exact Order.lt_succ_iff.mp this
          exact le_antisymm hle1 hge1
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases hF_cases x hx with hx1 | rfl | rfl <;> rcases hF_cases y hy with hy1 | rfl | rfl
      · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
      · simp only [h, if_pos hx1, if_neg (lt_irrefl _)]; exact hK x hx hx1
      · simp only [h, if_pos hx1, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']; exact hx1
      · exact absurd (hxy.trans hy1) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · simp only [h, if_neg (lt_irrefl _), if_neg (not_lt_of_ge hlt01.le),
          if_neg hlt01.ne']; exact hlt_K
      · exact absurd (hlt01.trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd (hlt01.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
    · intro x hx hlt_all
      have hxlt : x < p + ω := hlt_all (p + ω) (by simp)
      simp only [h, if_pos hxlt]
    · intro i a b ha hb _
      have hi : i = 0 := by
        have hbi := (List.getElem?_eq_some_iff.mp hb).1
        simp at hbi
        omega
      subst hi
      simp only [Nat.zero_add] at ha hb
      cases ha; cases hb
      simp only [h, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']
    · intro ys m ⟨hyf, hylast⟩ hsub
      have hysh := fact_shape hyf
      have hne : ys ≠ [] := by intro he; have := hysh.2.2; simp [he] at this
      have hmono_ys : ∀ x ∈ ys, ∀ y ∈ ys, x < y → h x < h y := by
        intro x hx y hy hxy
        rcases hF_cases x (hsub x hx) with hx1 | rfl | rfl <;>
          rcases hF_cases y (hsub y hy) with hy1 | rfl | rfl
        · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
        · simp only [h, if_pos hx1, if_neg (lt_irrefl _)]; exact hK x (hsub x hx) hx1
        · simp only [h, if_pos hx1, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']; exact hx1
        · exact absurd (hxy.trans hy1) (lt_irrefl _)
        · exact absurd hxy (lt_irrefl _)
        · simp only [h, if_neg (lt_irrefl _), if_neg (not_lt_of_ge hlt01.le),
            if_neg hlt01.ne']; exact hlt_K
        · exact absurd (hlt01.trans (hxy.trans hy1)) (lt_irrefl _)
        · exact absurd (hlt01.trans hxy) (lt_irrefl _)
        · exact absurd hxy (lt_irrefl _)
      have hlt_c : ∀ y ∈ ys, h y < p + ω + 2 := by
        intro y hy
        rcases hF_cases y (hsub y hy) with hy1 | rfl | rfl
        · simp only [h, if_pos hy1]; exact hy1.trans (hlt01.trans hlt12)
        · simp only [h, if_neg (lt_irrefl _)]
          exact hlt_K.trans (hlt01.trans hlt12)
        · simp only [h, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']
          exact hlt01.trans hlt12
      by_cases hlen : ys.length = m + 1
      · refine ⟨fact_of_len_eq_succ ?_ hysh.2.1 (by simp [hlen]), ?_⟩
        · exact List.pairwise_map.mpr
            (hysh.1.imp_of_mem fun {x y} hx hy hxy => hmono_ys x hx y hy hxy)
        · intro d hd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
          exact hlt_c y hy
      · have hlen2 : m + 2 ≤ ys.length := by have := hysh.2.2; omega
        have h0_lt : ys[0]'(by omega) < p + ω := by
          have hy0_mem : ys[0]'(by omega) ∈ F := hsub _ (List.getElem_mem _)
          rcases hF_cases _ hy0_mem with h1 | heq | heq
          · exact h1
          · have hlast_ge : p + ω + 2 ≤ ys.getLast hne := by
              have hlen3 : 3 ≤ ys.length := by have := hysh.2.1; omega
              have hle_last : ys[0]'(by omega) + ((ys.length - 1 : ℕ) : O) ≤ ys.getLast hne := by
                have hstep : ∀ k : ℕ, (hk : k < ys.length) → ys[0]'(by omega) + (k : O) ≤ ys[k]'hk := by
                  intro k; induction k with
                  | zero => intro _; simp
                  | succ k ih =>
                    intro hk
                    have hk' : k < ys.length := by omega
                    have h1 := List.pairwise_iff_getElem.mp hysh.1 k (k + 1) hk' hk (Nat.lt_succ_self k)
                    rw [show ys[0]'(by omega) + ((k + 1 : ℕ) : O) = Order.succ (ys[0]'(by omega) + (k : O)) by
                      rw [Order.succ_eq_add_one, Nat.cast_succ, add_assoc]]
                    exact Order.succ_le_of_lt ((ih hk').trans_lt h1)
                rw [List.getLast_eq_getElem hne]
                exact hstep (ys.length - 1) (by omega)
              calc p + ω + 2 = ys[0]'(by omega) + ((2 : ℕ) : O) := by rw [heq]
                _ ≤ ys[0]'(by omega) + ((ys.length - 1 : ℕ) : O) :=
                    add_le_add_right (Nat.cast_le.mpr (by omega)) _
                _ ≤ ys.getLast hne := hle_last
            have hlast_lt : ys.getLast hne < p + ω + 2 :=
              hylast _ (List.getLast?_eq_some_getLast hne)
            exact absurd hlast_ge (not_le.mpr hlast_lt)
          · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hlen2
            rw [heq] at hlim
            exact absurd (Order.covBy_succ (p + ω)) (by
              rw [Order.succ_eq_add_one]
              exact fun hc => hlim.2 _ hc)
        have hall_lt : ∀ y ∈ ys, y < p + ω := hnc ys m hyf hlen2 h0_lt
        have hmap_eq : ys.map h = ys := by
          conv_rhs => rw [← List.map_id ys]
          exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
        rw [hmap_eq]
        exact ⟨hyf, hylast⟩
  · intro h1 h2; simp at h2
  · rintro ⟨h1, h2⟩; simp at h1; omega

/-- **Uniform `ω`-step block (part 2):** If `BoundedAt p`, then every nontrivial `Fact zs l`
with `zs[0] = p + ω` has `l = 1` and `zs = [p + ω, p + ω + 1, p + ω + 2]`. -/
theorem eq_triple_add_omega_of_boundedAt {p : O} (hb : BoundedAt p)
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = p + ω) :
    l = 1 ∧ zs = [p + ω, p + ω + 1, p + ω + 2] := by
  classical
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hlast_le : zs.getLast hne ≤ p + ω + 2 := by
    by_contra hgt
    have hlt_c : p + ω + 2 < zs.getLast hne := not_le.mp hgt
    let c := zs.getLast hne
    have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
    have hrefl := (fact_unfold hc hf).1.2.1
    have hlt01 : p + ω < p + ω + 1 := Order.lt_succ _
    have hlt12 : p + ω + 1 < p + ω + 2 := add_lt_add_right (by norm_num) (p + ω)
    have hp_lt : p < p + ω := by
      simp
    let F : Finset O := {p, p + ω, p + ω + 1, p + ω + 2, zs[l]'(by omega)}
    have hlow : ∀ y ∈ F, y < c := by
      intro y hy
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact hp_lt.trans (hlt01.trans (hlt12.trans hlt_c))
      · exact hlt01.trans (hlt12.trans hlt_c)
      · exact hlt12.trans hlt_c
      · exact hlt_c
      · rw [show c = zs[zs.length - 1]'(by omega) from List.getLast_eq_getElem hne]
        exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
    obtain ⟨h, hmono, hfix, hpin, hpres⟩ := hrefl F hlow
    have hfp : h p = p := by
      refine hfix p (by simp [F]) fun z hz => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      rw [List.getElem_dropLast]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rwa [h0]
      · exact (h0 ▸ hp_lt).trans
          (List.pairwise_iff_getElem.mp hsh.1 0 j (by omega) (by simp at hj; omega) hjpos)
    have hdrop0 : zs.dropLast[0]? = some (p + ω) := by
      rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0]
    have hdropl : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
      rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
    have hfl : h (zs[l]'(by omega)) = p + ω :=
      hpin 0 (p + ω) (zs[l]'(by omega)) hdrop0 hdropl (by simp [F])
    have ha_lt_zl : p + ω < zs[l]'(by omega) := by
      rw [← h0]
      exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
    have hha_gt : p < h (p + ω) := by
      have := hmono p (by simp [F]) (p + ω) (by simp [F]) hp_lt
      rwa [hfp] at this
    have hha_lt : h (p + ω) < p + ω :=
      (hmono (p + ω) (by simp [F]) (zs[l]'(by omega)) (by simp [F]) ha_lt_zl).trans_eq hfl
    have htr : BelowR SubtleOmega.Fact c [p + ω, p + ω + 1, p + ω + 2] 1 :=
      ⟨fact_add_omega_triple_of_boundedAt hb, fun d hd => by
        simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hd
        cases hd
        exact hlt_c⟩
    have himg : SubtleOmega.Fact ([p + ω, p + ω + 1, p + ω + 2].map h) 1 :=
      (hpres _ 1 htr (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp [F])).1
    have hlim := fact_head_isSuccLimit_of_nontrivial himg (by simp)
    simp only [List.map_cons, List.getElem_cons_zero] at hlim
    exact no_isSuccLimit_between_add_omega p hha_gt hha_lt hlim
  have hlen3 : 3 ≤ zs.length := by have := hsh.2.1; omega
  have hzs_eq := eq_triple_of_head_last_le_two hsh.1 hlen3 h0 hlast_le
  have hl1 : l = 1 := by
    have h1 := hsh.2.1
    have h2 : zs.length = 3 := by rw [hzs_eq]; rfl
    omega
  exact ⟨hl1, hzs_eq⟩

/-- **Uniform `ω`-step block (part 3):** `BoundedAt` propagates from `p` to `p + ω`. -/
theorem boundedAt_add_omega {p : O} (hb : BoundedAt p) : BoundedAt (p + ω) := by
  intro zs l hf hlen h0
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  rcases h0.eq_or_lt with heq | hlt
  · obtain ⟨_, hzs⟩ := eq_triple_add_omega_of_boundedAt hb hf hlen heq
    have hlast : zs.getLast hne = p + ω + 2 := by
      have : zs.getLast? = some (p + ω + 2) := by rw [hzs]; rfl
      rw [List.getLast?_eq_some_getLast hne] at this
      exact Option.some.inj this
    rw [hlast]
    exact add_lt_add_right (Ordinal.natCast_lt_omega0 2) (p + ω)
  · have hlt1 := noCrossing_getLast (noCrossing_add_omega_of_boundedAt hb) hf hlen hlt
    exact hlt1.trans (by simp)

/-- Iterating `BoundedAt` across `base + ω * j` for all `j : ℕ`. -/
theorem boundedAt_add_omega_mul {base : O} (hb : BoundedAt base) :
    ∀ j : ℕ, BoundedAt (base + ω * (j : O))
  | 0 => by simpa using hb
  | j + 1 => by
    have ih := boundedAt_add_omega_mul hb j
    have heq : base + ω * ((j + 1 : ℕ) : O) = (base + ω * (j : O)) + ω := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
    rw [heq]
    exact boundedAt_add_omega ih

/-- Every nontrivial `Fact` starting in `(base, base + ω²)` (when `BoundedAt base`) is
`[base + ω * (j + 1), base + ω * (j + 1) + 1, base + ω * (j + 1) + 2]` with `l = 1`. -/
theorem eq_triple_between_omega_sq {base : O} (hb : BoundedAt base)
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (hgt : base < zs[0]'(by omega)) (hlt : zs[0]'(by omega) < base + ω ^ (2 : O)) :
    ∃ j : ℕ, l = 1 ∧
      zs = [base + ω * ((j + 1 : ℕ) : O),
            base + ω * ((j + 1 : ℕ) : O) + 1,
            base + ω * ((j + 1 : ℕ) : O) + 2] := by
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  have hsub_lt : zs[0]'(by omega) - base < ω * ω := by
    have hadd : base + (zs[0]'(by omega) - base) = zs[0]'(by omega) :=
      Ordinal.add_sub_cancel_of_le hgt.le
    have hsq : (ω : O) ^ (2 : O) = ω * ω := by
      rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
    rw [hsq, ← hadd] at hlt
    exact (add_lt_add_iff_left base).mp hlt
  have hdiv_lt : (zs[0]'(by omega) - base) / ω < ω := by
    rwa [← Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero]
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv_lt
  have hmod_lt : (zs[0]'(by omega) - base) % ω < ω := Ordinal.mod_lt _ Ordinal.omega0_ne_zero
  obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp hmod_lt
  have hdecomp : zs[0]'(by omega) = base + ω * (m : O) + (r : O) := by
    have h1 := Ordinal.div_add_mod (zs[0]'(by omega) - base) ω
    rw [hm, hr] at h1
    rw [add_assoc, h1, Ordinal.add_sub_cancel_of_le hgt.le]
  cases r with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hdecomp
    cases m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero] at hdecomp
      exact absurd (hdecomp ▸ hgt) (lt_irrefl _)
    | succ j =>
      have hbd := boundedAt_add_omega_mul hb j
      have heq : base + ω * ((j + 1 : ℕ) : O) = (base + ω * (j : O)) + ω := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
      rw [heq] at hdecomp
      obtain ⟨hl1, hzs⟩ := eq_triple_add_omega_of_boundedAt hbd hf hlen hdecomp
      rw [← heq] at hzs
      exact ⟨j, hl1, hzs⟩
  | succ r' =>
    have hsucc : Order.succ (base + ω * (m : O) + (r' : O)) = zs[0]'(by omega) := by
      rw [hdecomp, Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
    exact absurd (hsucc ▸ Order.covBy_succ _) (hlim.2 _)

/-- `NoCrossing (base + ω²)` whenever `BoundedAt base`. -/
theorem noCrossing_add_omega_sq {base : O} (hb : BoundedAt base) :
    NoCrossing (base + ω ^ (2 : O)) := by
  intro zs l hf hlen h0 z hz
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hsq : (ω : O) ^ (2 : O) = ω * ω := by
    rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
  have hlast_lt : zs.getLast hne < base + ω ^ (2 : O) := by
    by_cases hle : zs[0]'(by omega) ≤ base
    · have h1 : zs.getLast hne < base + ω := hb zs l hf hlen hle
      have h2 : (ω : O) < ω ^ (2 : O) := by
        rw [hsq]
        calc (ω : O) = ω * 1 := (mul_one ω).symm
          _ < ω * ω := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono Ordinal.one_lt_omega0
      exact h1.trans (add_lt_add_right h2 base)
    · obtain ⟨j, _, hzs⟩ := eq_triple_between_omega_sq hb hf hlen (not_le.mp hle) h0
      have hlast : zs.getLast hne = base + ω * ((j + 1 : ℕ) : O) + 2 := by
        have : zs.getLast? = some (base + ω * ((j + 1 : ℕ) : O) + 2) := by rw [hzs]; rfl
        rw [List.getLast?_eq_some_getLast hne] at this
        exact Option.some.inj this
      rw [hlast, hsq, add_assoc]
      apply add_lt_add_right
      calc ω * ((j + 1 : ℕ) : O) + 2
          < ω * ((j + 1 : ℕ) : O) + ω := add_lt_add_right (Ordinal.natCast_lt_omega0 2) _
        _ = ω * ((j + 2 : ℕ) : O) := by
            rw [show ((j + 2 : ℕ) : O) = ((j + 1 : ℕ) : O) + 1 by push_cast; rw [add_assoc]; norm_num, mul_add, mul_one]
        _ < ω * ω := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
            (Ordinal.natCast_lt_omega0 (j + 2))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hle : zs[i] ≤ zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hsh.1 i (zs.length - 1) hi (by omega) hlt).le
  exact hle.trans_lt hlast_lt

private theorem exists_omega_mul_above_finset_lt_add_omega_sq (base : O) (F : Finset O) :
    ∃ K : ℕ, ∀ x ∈ F, x < base + ω ^ (2 : O) → x < base + ω * ((K + 1 : ℕ) : O) := by
  classical
  have hsq : (ω : O) ^ (2 : O) = ω * ω := by
    rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases ha : a < base + ω ^ (2 : O)
    · by_cases hab : a < base
      · refine ⟨K, fun x hx hlt => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hab.trans_le (le_self_add)
        · exact hK x hx' hlt
      · have hle : base ≤ a := not_lt.mp hab
        have hsub : a - base < ω * ω := by
          have hadd : base + (a - base) = a := Ordinal.add_sub_cancel_of_le hle
          rw [hsq, ← hadd] at ha
          exact (add_lt_add_iff_left base).mp ha
        have hdiv : (a - base) / ω < ω := by
          rwa [← Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero]
        obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv
        have hmod : (a - base) % ω < ω := Ordinal.mod_lt _ Ordinal.omega0_ne_zero
        have ha_lt : a < base + ω * ((m + 1 : ℕ) : O) := by
          have h1 := Ordinal.div_add_mod (a - base) ω
          rw [hm] at h1
          calc a = base + (a - base) := (Ordinal.add_sub_cancel_of_le hle).symm
            _ = base + (ω * (m : O) + (a - base) % ω) := by rw [h1]
            _ < base + (ω * (m : O) + ω) := add_lt_add_right (add_lt_add_right hmod _) base
            _ = base + ω * ((m + 1 : ℕ) : O) := by
                rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        refine ⟨max K m, fun x hx hlt => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha_lt.trans_le (add_le_add_right
            (mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_right K m) 1)) ω)
            base)
        · exact (hK x hx' hlt).trans_le (add_le_add_right
            (mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left K m) 1)) ω)
            base)
    · refine ⟨K, fun x hx hlt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact absurd hlt ha
      · exact hK x hx' hlt

/-- **Uniform `ω²`-step block (part 1):** If `BoundedAt base`, then at `a := base + ω²`,
`Fact [a, a + 1, a + 2] 1` holds. -/
theorem fact_add_omega_sq_triple_1 {base : O} (hb : BoundedAt base) :
    SubtleOmega.Fact [base + ω ^ (2 : O), base + ω ^ (2 : O) + 1, base + ω ^ (2 : O) + 2] 1 := by
  classical
  let a : O := base + ω ^ (2 : O)
  have hnc : NoCrossing a := noCrossing_add_omega_sq hb
  have hsq : (ω : O) ^ (2 : O) = ω * ω := by
    rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
  have hlt01 : a < a + 1 := Order.lt_succ _
  have hlt12 : a + 1 < a + 2 := add_lt_add_right (by norm_num) a
  have hpw : ([a, a + 1, a + 2] : List O).Pairwise (· < ·) := by
    simp [hlt01, hlt12, hlt01.trans hlt12]
  have hc : ([a, a + 1, a + 2] : List O).getLast? = some (a + 2) := rfl
  refine fact_of_basic hc ⟨⟨hpw, Nat.zero_lt_one, by simp⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨K, hK⟩ := exists_omega_mul_above_finset_lt_add_omega_sq base F
    let wK : O := base + ω * ((K + 1 : ℕ) : O)
    have hwK_lt : wK < a := by
      show base + ω * ((K + 1 : ℕ) : O) < base + ω ^ (2 : O)
      rw [hsq]
      exact add_lt_add_right ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
        (Ordinal.natCast_lt_omega0 (K + 1))) base
    let h : O → O := fun x =>
      if x < a then x else if x = a then wK else a
    have hF_cases : ∀ x ∈ F, x < a ∨ x = a ∨ x = a + 1 := by
      intro x hx
      have hxlt : x < a + 2 := hlow x hx
      by_cases h1 : x < a
      · exact Or.inl h1
      · right
        rcases (not_lt.mp h1).eq_or_lt with rfl | hgt
        · exact Or.inl rfl
        · right
          have hge1 : a + 1 ≤ x := Order.succ_le_of_lt hgt
          have hle1 : x ≤ a + 1 := by
            have : x < Order.succ (a + 1) := by
              rw [Order.succ_eq_add_one, show a + 1 + 1 = a + 2 by rw [add_assoc a]; norm_num]
              exact hxlt
            exact Order.lt_succ_iff.mp this
          exact le_antisymm hle1 hge1
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      rcases hF_cases x hx with hx1 | rfl | rfl <;> rcases hF_cases y hy with hy1 | rfl | rfl
      · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
      · simp only [h, if_pos hx1, if_neg (lt_irrefl _)]; exact hK x hx hx1
      · simp only [h, if_pos hx1, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']; exact hx1
      · exact absurd (hxy.trans hy1) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · simp only [h, if_neg (lt_irrefl _), if_neg (not_lt_of_ge hlt01.le),
          if_neg hlt01.ne']; exact hwK_lt
      · exact absurd (hlt01.trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd (hlt01.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x _ hlt_all
      simp only [h, if_pos (hlt_all a (by simp [a]))]
    · intro i u v hu hv _
      have hi : i = 0 := by
        have hvi := (List.getElem?_eq_some_iff.mp hv).1
        simp at hvi; omega
      subst hi
      simp only [Nat.zero_add] at hu hv
      cases hu; cases hv
      change h (a + 1) = a
      simp only [h, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']
    · intro ys m ⟨hyf, hylast⟩ hsub
      have hysh := fact_shape hyf
      have hne : ys ≠ [] := by intro he; have := hysh.2.2; simp [he] at this
      have hlt_c : ∀ y ∈ ys, h y < a + 2 := by
        intro y hy
        rcases hF_cases y (hsub y hy) with hy1 | rfl | rfl
        · simp only [h, if_pos hy1]; exact hy1.trans (hlt01.trans hlt12)
        · simp only [h, if_neg (lt_irrefl _)]; exact hwK_lt.trans (hlt01.trans hlt12)
        · simp only [h, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']; exact hlt01.trans hlt12
      by_cases hlen : ys.length = m + 1
      · refine ⟨fact_of_len_eq_succ ?_ hysh.2.1 (by simp [hlen]), ?_⟩
        · exact List.pairwise_map.mpr
            (hysh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
        · intro d hd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
          exact hlt_c y hy
      · have hlen2 : m + 2 ≤ ys.length := by have := hysh.2.2; omega
        have h0_lt : ys[0]'(by omega) < a := by
          rcases hF_cases _ (hsub _ (List.getElem_mem _)) with h1 | heq | heq
          · exact h1
          · have hlast_lt : ys.getLast hne < a + 2 :=
              hylast _ (List.getLast?_eq_some_getLast hne)
            have hlen_le := length_le_of_pairwise_head_last hysh.1 hne heq.ge
              (show ys.getLast hne ≤ a + ((1 : ℕ) : O) by
                have : ys.getLast hne < Order.succ (a + 1) := by
                  rw [Order.succ_eq_add_one, show a + 1 + 1 = a + 2 by rw [add_assoc a]; norm_num]
                  exact hlast_lt
                simpa using Order.lt_succ_iff.mp this)
            have := hysh.2.1; omega
          · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hlen2
            rw [heq] at hlim
            exact absurd (Order.covBy_succ a) (by
              rw [Order.succ_eq_add_one]; exact fun hc => hlim.2 _ hc)
        have hall_lt : ∀ y ∈ ys, y < a := hnc ys m hyf hlen2 h0_lt
        have hmap_eq : ys.map h = ys := by
          conv_rhs => rw [← List.map_id ys]
          exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
        rw [hmap_eq]
        exact ⟨hyf, hylast⟩
  · intro _ h2; simp at h2
  · rintro ⟨h1, _⟩; simp at h1; omega

/-- **Uniform `ω²`-step block (part 2):** At `a := base + ω²` (with `BoundedAt base`),
EVERY strictly increasing list `ys` with `ys[0] = a`, `ys[m] = a + 3`, `ys.getLast = a + 4`,
`0 < m`, `ys.length = m + 2` is a `SubtleOmega.Fact ys m`.
(In particular `[a, a + 3, a + 4]` at `m = 1` and `[a, a + 1, a + 3, a + 4]` at `m = 2`.) -/
theorem fact_add_omega_sq_shift_three {base : O} (hb : BoundedAt base)
    {zs : List O} {m : ℕ} (hpw : zs.Pairwise (· < ·)) (hm : 0 < m) (hlen : zs.length = m + 2)
    (h0 : zs[0]'(by omega) = base + ω ^ (2 : O))
    (hm_eq : zs[m]'(by omega) = base + ω ^ (2 : O) + 3)
    (hlast : zs.getLast (by intro h; simp [h] at hlen) = base + ω ^ (2 : O) + 4) :
    SubtleOmega.Fact zs m := by
  classical
  let a : O := base + ω ^ (2 : O)
  have hnc : NoCrossing a := noCrossing_add_omega_sq hb
  have htr1 : SubtleOmega.Fact [a, a + 1, a + 2] 1 := fact_add_omega_sq_triple_1 hb
  have hsq : (ω : O) ^ (2 : O) = ω * ω := by
    rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hc : zs.getLast? = some (a + 4) := by
    rw [List.getLast?_eq_some_getLast hne, hlast]
  have hlen_le5 : zs.length ≤ 5 :=
    length_le_of_pairwise_head_last hpw hne h0.ge (by simpa [a] using hlast.le)
  refine fact_of_basic hc ⟨⟨hpw, hm, by omega⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨K, hK⟩ := exists_omega_mul_above_finset_lt_add_omega_sq base F
    let wK : O := base + ω * ((K + 1 : ℕ) : O)
    have hwK_add2_lt : wK + 2 < a := by
      show base + ω * ((K + 1 : ℕ) : O) + 2 < base + ω ^ (2 : O)
      rw [hsq, add_assoc]
      apply add_lt_add_right
      calc ω * ((K + 1 : ℕ) : O) + 2
          < ω * ((K + 1 : ℕ) : O) + ω := add_lt_add_right (Ordinal.natCast_lt_omega0 2) _
        _ = ω * ((K + 2 : ℕ) : O) := by
            rw [show ((K + 2 : ℕ) : O) = ((K + 1 : ℕ) : O) + 1 by push_cast; rw [add_assoc]; norm_num, mul_add, mul_one]
        _ < ω * ω := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
            (Ordinal.natCast_lt_omega0 (K + 2))
    let h : O → O := fun x =>
      if x < a then x
      else if x = a then wK
      else if x = a + 1 then wK + 1
      else if x = a + 2 then wK + 2
      else a
    have hF_cases : ∀ x ∈ F, x < a ∨ x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3 := by
      intro x hx
      have hxlt : x < a + 4 := hlow x hx
      by_cases h0' : x < a
      · exact Or.inl h0'
      · right
        have hge : a ≤ x := not_lt.mp h0'
        have hsub : x - a < 4 := by
          have hadd : a + (x - a) = x := Ordinal.add_sub_cancel_of_le hge
          rw [← hadd] at hxlt
          exact (add_lt_add_iff_left a).mp hxlt
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hsub.trans (Ordinal.natCast_lt_omega0 4))
        have hn4 : n < 4 := Nat.cast_lt.mp (hn ▸ hsub)
        have hxeq : x = a + (n : O) := by rw [← hn, Ordinal.add_sub_cancel_of_le hge]
        interval_cases n
        · left; simpa using hxeq
        · right; left; simpa using hxeq
        · right; right; left; simpa using hxeq
        · right; right; right; simpa using hxeq
    have hlt01 : a < a + 1 := Order.lt_succ _
    have hlt12 : a + 1 < a + 2 := add_lt_add_right (by norm_num) a
    have hlt23 : a + 2 < a + 3 := add_lt_add_right (by norm_num) a
    have hlt34 : a + 3 < a + 4 := add_lt_add_right (by norm_num) a
    have hw01 : wK < wK + 1 := Order.lt_succ _
    have hw12 : wK + 1 < wK + 2 := add_lt_add_right (by norm_num) wK
    have hval0 : h a = wK := by simp [h]
    have hval1 : h (a + 1) = wK + 1 := by
      simp [h, not_lt_of_ge hlt01.le, hlt01.ne']
    have hval2 : h (a + 2) = wK + 2 := by
      have h02 := hlt01.trans hlt12
      simp [h, not_lt_of_ge h02.le, h02.ne', hlt12.ne']
    have hval3 : h (a + 3) = a := by
      have h03 := hlt01.trans (hlt12.trans hlt23)
      have h13 := hlt12.trans hlt23
      simp [h, not_lt_of_ge h03.le, h03.ne', h13.ne', hlt23.ne']
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      rcases hF_cases x hx with hx1 | rfl | rfl | rfl | rfl <;>
        rcases hF_cases y hy with hy1 | rfl | rfl | rfl | rfl
      · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
      · rw [show h x = x by simp [h, hx1], hval0]; exact hK x hx hx1
      · rw [show h x = x by simp [h, hx1], hval1]; exact (hK x hx hx1).trans hw01
      · rw [show h x = x by simp [h, hx1], hval2]; exact (hK x hx hx1).trans (hw01.trans hw12)
      · rw [show h x = x by simp [h, hx1], hval3]; exact hx1
      · exact absurd (hxy.trans hy1) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · rw [hval0, hval1]; exact hw01
      · rw [hval0, hval2]; exact hw01.trans hw12
      · rw [hval0, hval3]; exact (hw01.trans hw12).trans hwK_add2_lt
      · exact absurd (hlt01.trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd (hlt01.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · rw [hval1, hval2]; exact hw12
      · rw [hval1, hval3]; exact hw12.trans hwK_add2_lt
      · exact absurd ((hlt01.trans hlt12).trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd ((hlt01.trans hlt12).trans hxy) (lt_irrefl _)
      · exact absurd (hlt12.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · rw [hval2, hval3]; exact hwK_add2_lt
      · exact absurd ((hlt01.trans (hlt12.trans hlt23)).trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd ((hlt01.trans (hlt12.trans hlt23)).trans hxy) (lt_irrefl _)
      · exact absurd ((hlt12.trans hlt23).trans hxy) (lt_irrefl _)
      · exact absurd (hlt23.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x _ hlt_all
      have ha_mem : a ∈ zs.dropLast := by
        change base + ω ^ (2 : O) ∈ zs.dropLast
        rw [← h0]
        have hlt_dl : 0 < zs.dropLast.length := by simp [hlen]
        have : zs.dropLast[0]'hlt_dl = zs[0]'(by omega) := List.getElem_dropLast hlt_dl
        rw [← this]
        exact List.getElem_mem hlt_dl
      simp only [h, if_pos (hlt_all a ha_mem)]
    · intro i u v hu hv _
      have hi : i = 0 := by
        have hvi := (List.getElem?_eq_some_iff.mp hv).1
        simp [hlen] at hvi
        omega
      subst hi
      rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0] at hu
      rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hm_eq] at hv
      cases hu; cases hv
      exact hval3
    · intro ys r ⟨hyf, hylast⟩ hsub
      have hysh := fact_shape hyf
      have hyne : ys ≠ [] := by intro he; have := hysh.2.2; simp [he] at this
      have hlt_c : ∀ y ∈ ys, h y < a + 4 := by
        intro y hy
        have h4 : a < a + 4 := hlt01.trans (hlt12.trans (hlt23.trans hlt34))
        rcases hF_cases y (hsub y hy) with hy1 | rfl | rfl | rfl | rfl
        · simp only [h, if_pos hy1]; exact hy1.trans h4
        · rw [hval0]; exact (hw01.trans hw12).trans (hwK_add2_lt.trans h4)
        · rw [hval1]; exact hw12.trans (hwK_add2_lt.trans h4)
        · rw [hval2]; exact hwK_add2_lt.trans h4
        · rw [hval3]; exact h4
      by_cases hylen : ys.length = r + 1
      · refine ⟨fact_of_len_eq_succ ?_ hysh.2.1 (by simp [hylen]), ?_⟩
        · exact List.pairwise_map.mpr
            (hysh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
        · intro d hd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
          exact hlt_c y hy
      · have hylen2 : r + 2 ≤ ys.length := by have := hysh.2.2; omega
        have hy0_mem : ys[0]'(by omega) ∈ F := hsub _ (List.getElem_mem _)
        rcases hF_cases _ hy0_mem with h1 | heq | heq | heq | heq
        · have hall_lt : ∀ y ∈ ys, y < a := hnc ys r hyf hylen2 h1
          have hmap_eq : ys.map h = ys := by
            conv_rhs => rw [← List.map_id ys]
            exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
          rw [hmap_eq]
          exact ⟨hyf, hylast⟩
        · -- ys[0] = a and ys.getLast < a + 4: by crossing-pin kill law, ys.getLast ≤ a + 2!
          have hylast_lt : ys.getLast hyne < a + 4 :=
            hylast _ (List.getLast?_eq_some_getLast hyne)
          have hylast_le2 : ys.getLast hyne ≤ a + 2 := by
            by_contra hgt2
            have hpin_gt : a + 2 < ys[r]'(by omega) :=
              lt_pin_of_noCrossing_fact hnc hyf hylen2 heq htr1 (by simp) rfl (not_le.mp hgt2)
            have hpin_ge3 : a + 3 ≤ ys[r]'(by omega) := by
              have : Order.succ (a + 2) ≤ ys[r]'(by omega) := Order.succ_le_of_lt hpin_gt
              rwa [Order.succ_eq_add_one, add_assoc, show (2 : O) + 1 = 3 by norm_num] at this
            have hpin_lt_last : ys[r]'(by omega) < ys.getLast hyne := by
              rw [List.getLast_eq_getElem hyne]
              exact List.pairwise_iff_getElem.mp hysh.1 r (ys.length - 1) (by omega) (by omega) (by omega)
            have hlast_ge4 : a + 4 ≤ ys.getLast hyne := by
              have : Order.succ (a + 3) ≤ ys.getLast hyne :=
                Order.succ_le_of_lt (hpin_ge3.trans_lt hpin_lt_last)
              rwa [Order.succ_eq_add_one, add_assoc, show (3 : O) + 1 = 4 by norm_num] at this
            exact not_lt_of_ge hlast_ge4 hylast_lt
          have hylen3 : 3 ≤ ys.length := by have := hysh.2.1; omega
          have hys_eq := eq_triple_of_head_last_le_two hysh.1 hylen3 heq hylast_le2
          have hr1 : r = 1 := by
            have := hysh.2.1; have hlen3 : ys.length = 3 := by rw [hys_eq]; rfl
            omega
          subst hr1
          rw [hys_eq]
          simp only [List.map_cons, List.map_nil, hval0, hval1, hval2]
          refine ⟨?_, fun d hd => ?_⟩
          · have hbd := boundedAt_add_omega_mul hb K
            have hwK_eq : wK = (base + ω * (K : O)) + ω := by
              show base + ω * ((K + 1 : ℕ) : O) = (base + ω * (K : O)) + ω
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
            rw [hwK_eq]
            exact fact_add_omega_triple_of_boundedAt hbd
          · simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hd
            cases hd
            exact hwK_add2_lt.trans (hlt01.trans (hlt12.trans (hlt23.trans hlt34)))
        · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hylen2
          rw [heq] at hlim
          exact absurd (Order.covBy_succ a) (by rw [Order.succ_eq_add_one]; exact fun hc => hlim.2 _ hc)
        · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hylen2
          rw [heq] at hlim
          exact absurd (Order.covBy_succ (a + 1)) (by
            rw [Order.succ_eq_add_one, show a + 1 + 1 = a + 2 by rw [add_assoc a]; norm_num]
            exact fun hc => hlim.2 _ hc)
        · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hylen2
          rw [heq] at hlim
          exact absurd (Order.covBy_succ (a + 2)) (by
            rw [Order.succ_eq_add_one, show a + 2 + 1 = a + 3 by rw [add_assoc a]; norm_num]
            exact fun hc => hlim.2 _ hc)
  · intro _ hlen6; omega
  · rintro ⟨hsuit, hm2⟩
    omega

/-- **Uniform `ω²`-step block (part 3):** At `a := base + ω²` (with `BoundedAt base`),
every nontrivial `Fact zs l` with `zs[0] = a` satisfies `zs.getLast ≤ a + 4`. -/
theorem fact_add_omega_sq_head_le_add_four {base : O} (hb : BoundedAt base)
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = base + ω ^ (2 : O)) :
    zs.getLast (by intro h; simp [h] at hlen) ≤ base + ω ^ (2 : O) + 4 := by
  classical
  let a : O := base + ω ^ (2 : O)
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  by_contra hgt
  have hlt_c : a + 4 < zs.getLast hne := not_le.mp hgt
  let c := zs.getLast hne
  have hsh := fact_shape hf
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold hc hf).1.2.1
  have htr1 : SubtleOmega.Fact [a, a + 1, a + 2] 1 := fact_add_omega_sq_triple_1 hb
  have hlt01 : a < a + 1 := Order.lt_succ _
  have hlt12 : a + 1 < a + 2 := add_lt_add_right (by norm_num) a
  have hlt23 : a + 2 < a + 3 := add_lt_add_right (by norm_num) a
  have hlt34 : a + 3 < a + 4 := add_lt_add_right (by norm_num) a
  have htr3 : SubtleOmega.Fact [a, a + 3, a + 4] 1 :=
    fact_add_omega_sq_shift_three hb
      (by simp [hlt01.trans (hlt12.trans hlt23), hlt34, hlt01.trans (hlt12.trans (hlt23.trans hlt34))])
      Nat.zero_lt_one rfl rfl rfl rfl
  have hbase_lt_a : base < a := by
    show base < base + ω ^ (2 : O)
    have hsq : (ω : O) ^ (2 : O) = ω * ω := by
      rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
    rw [hsq]
    simp [Ordinal.omega0_pos]
  let F : Finset O := {base, a, a + 1, a + 2, a + 3, a + 4, zs[l]'(by omega)}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbase_lt_a.trans (hlt01.trans (hlt12.trans (hlt23.trans (hlt34.trans hlt_c))))
    · exact hlt01.trans (hlt12.trans (hlt23.trans (hlt34.trans hlt_c)))
    · exact hlt12.trans (hlt23.trans (hlt34.trans hlt_c))
    · exact hlt23.trans (hlt34.trans hlt_c)
    · exact hlt34.trans hlt_c
    · exact hlt_c
    · rw [show c = zs[zs.length - 1]'(by omega) from List.getLast_eq_getElem hne]
      exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  obtain ⟨h, hmono, hfix, hpin, hpres⟩ := hrefl F hlow
  have hfp : h base = base := by
    refine hfix base (by simp [F]) fun z hz => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rwa [h0]
    · exact (show base < zs[0]'(by omega) by rw [h0]; exact hbase_lt_a).trans
        (List.pairwise_iff_getElem.mp hsh.1 0 j (by omega) (by simp at hj; omega) hjpos)
  have hdrop0 : zs.dropLast[0]? = some a := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0]
  have hdropl : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
  have hfl : h (zs[l]'(by omega)) = a :=
    hpin 0 a (zs[l]'(by omega)) hdrop0 hdropl (by simp [F])
  have ha_lt_zl : a < zs[l]'(by omega) := by
    change base + ω ^ (2 : O) < zs[l]'(by omega)
    rw [← h0]
    exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have hha_gt : base < h a := by
    have := hmono base (by simp [F]) a (by simp [F]) hbase_lt_a
    rwa [hfp] at this
  have hha_lt : h a < a :=
    (hmono a (by simp [F]) (zs[l]'(by omega)) (by simp [F]) ha_lt_zl).trans_eq hfl
  have himg1 : SubtleOmega.Fact ([a, a + 1, a + 2].map h) 1 :=
    (hpres _ 1 ⟨htr1, fun d hd => by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hd; cases hd
      exact hlt23.trans (hlt34.trans hlt_c)⟩
      (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp [F])).1
  have himg3 : SubtleOmega.Fact ([a, a + 3, a + 4].map h) 1 :=
    (hpres _ 1 ⟨htr3, fun d hd => by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hd; cases hd
      exact hlt_c⟩
      (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp [F])).1
  obtain ⟨j1, _, heq1⟩ := eq_triple_between_omega_sq hb himg1 (by simp) (by simpa using hha_gt) (by simpa using hha_lt)
  obtain ⟨j3, _, heq3⟩ := eq_triple_between_omega_sq hb himg3 (by simp) (by simpa using hha_gt) (by simpa using hha_lt)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq1 heq3
  have h13 : h (a + 1) = h (a + 3) := by
    rw [heq1.2.1, ← heq1.1, heq3.1, ← heq3.2.1]
  have hlt13 : h (a + 1) < h (a + 3) :=
    hmono (a + 1) (by simp [F]) (a + 3) (by simp [F]) (hlt12.trans hlt23)
  exact hlt13.ne h13

/-- **Uniform `ω²`-step block (part 4):** `BoundedAt` propagates from `base` to `base + ω²`. -/
theorem boundedAt_add_omega_sq {base : O} (hb : BoundedAt base) :
    BoundedAt (base + ω ^ (2 : O)) := by
  intro zs l hf hlen h0
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  rcases h0.eq_or_lt with heq | hlt
  · have hle := fact_add_omega_sq_head_le_add_four hb hf hlen heq
    exact hle.trans_lt (add_lt_add_right (Ordinal.natCast_lt_omega0 4) _)
  · have hlt1 := noCrossing_getLast (noCrossing_add_omega_sq hb) hf hlen hlt
    exact hlt1.trans (by simp)

/-- Base case: `BoundedAt 0` holds vacuously (every nontrivial `Fact` has `ω ≤ zs[0]`). -/
theorem boundedAt_zero : BoundedAt 0 := by
  intro zs l hf hlen h0
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  have hw := omega0_le_of_isSuccLimit hlim
  exact absurd (hw.trans h0) (not_le_of_gt Ordinal.omega0_pos)

/-- Inducting across `ω² * k` for all `k : ℕ`: `BoundedAt (ω² * k)`. -/
theorem boundedAt_omega_sq_mul : ∀ k : ℕ, BoundedAt ((ω : O) ^ (2 : O) * (k : O))
  | 0 => by simpa using boundedAt_zero
  | k + 1 => by
    have ih := boundedAt_omega_sq_mul k
    have heq : (ω : O) ^ (2 : O) * ((k + 1 : ℕ) : O) = (ω : O) ^ (2 : O) * (k : O) + ω ^ (2 : O) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [heq]
    exact boundedAt_add_omega_sq ih

private theorem omega_cube_eq : (ω : O) ^ (3 : O) = ω ^ (2 : O) * ω := by
  rw [show (3 : O) = ((3 : ℕ) : O) by norm_num, show (2 : O) = ((2 : ℕ) : O) by norm_num,
    Ordinal.opow_natCast, Ordinal.opow_natCast, pow_succ]

/-- **Full `< ω³` bound**: every nontrivial `Fact zs l` with `zs[0] < ω³` satisfies
`zs.getLast ≤ zs[0] + 4` (and `zs.getLast < ω³`). -/
theorem nontrivial_fact_lt_omega_cube_bound {zs : List O} {l : ℕ}
    (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) < (ω : O) ^ (3 : O)) :
    zs.getLast (by intro h; simp [h] at hlen) ≤ zs[0]'(by omega) + 4 := by
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hw2_pos : (0 : O) < ω ^ (2 : O) := Ordinal.opow_pos (2 : O) Ordinal.omega0_pos
  have hw2_ne : (ω : O) ^ (2 : O) ≠ 0 := hw2_pos.ne'
  have hdiv_lt : zs[0]'(by omega) / (ω ^ (2 : O)) < ω := by
    rw [← Ordinal.lt_mul_iff_div_lt hw2_ne, ← omega_cube_eq]
    exact h0
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiv_lt
  have hmod_lt : zs[0]'(by omega) % (ω ^ (2 : O)) < ω ^ (2 : O) := Ordinal.mod_lt _ hw2_ne
  have hdecomp : zs[0]'(by omega) = ω ^ (2 : O) * (k : O) + zs[0]'(by omega) % (ω ^ (2 : O)) := by
    rw [← hk, Ordinal.div_add_mod]
  have hge_k : ω ^ (2 : O) * (k : O) ≤ zs[0]'(by omega) := by
    rw [hdecomp]; exact le_self_add
  have hlt_succ : zs[0]'(by omega) < ω ^ (2 : O) * (k : O) + ω ^ (2 : O) := by
    rw [hdecomp]; exact add_lt_add_right hmod_lt _
  rcases hge_k.eq_or_lt with heq | hgt
  · cases k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero] at heq
      have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
      exact absurd (omega0_le_of_isSuccLimit hlim |>.trans heq.symm.le) (not_le_of_gt Ordinal.omega0_pos)
    | succ k' =>
      have heq' : zs[0]'(by omega) = ω ^ (2 : O) * (k' : O) + ω ^ (2 : O) := by
        rw [← heq, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have hle := fact_add_omega_sq_head_le_add_four (boundedAt_omega_sq_mul k') hf hlen heq'
      rwa [← heq'] at hle
  · obtain ⟨j, _, hzs⟩ := eq_triple_between_omega_sq (boundedAt_omega_sq_mul k) hf hlen hgt hlt_succ
    have hhead : zs[0]'(by omega) = ω ^ (2 : O) * (k : O) + ω * ((j + 1 : ℕ) : O) := by
      have : zs[0]? = some (ω ^ (2 : O) * (k : O) + ω * ((j + 1 : ℕ) : O)) := by rw [hzs]; rfl
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hlast : zs.getLast hne = ω ^ (2 : O) * (k : O) + ω * ((j + 1 : ℕ) : O) + 2 := by
      have : zs.getLast? = some (ω ^ (2 : O) * (k : O) + ω * ((j + 1 : ℕ) : O) + 2) := by rw [hzs]; rfl
      rw [List.getLast?_eq_some_getLast hne] at this
      exact Option.some.inj this
    rw [hlast, ← hhead]
    exact add_le_add_right (by norm_num) _

/-- `NoCrossing (ω ^ 3)` holds unconditionally in ZFC. -/
theorem noCrossing_omega_cube : NoCrossing ((ω : O) ^ (3 : O)) := by
  intro zs l hf hlen h0 z hz
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hle4 := nontrivial_fact_lt_omega_cube_bound hf hlen h0
  have hw3_lim : Order.IsSuccLimit ((ω : O) ^ (3 : O)) := by
    rw [omega_cube_eq]
    exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos (2 : O) Ordinal.omega0_pos)
      Ordinal.isSuccLimit_omega0
  have hlast_lt : zs.getLast hne < (ω : O) ^ (3 : O) := by
    have h1 : zs[0]'(by omega) + 1 < ω ^ (3 : O) := hw3_lim.succ_lt h0
    have h2 : zs[0]'(by omega) + 2 < ω ^ (3 : O) := by
      rw [show zs[0]'(by omega) + (2 : O) = Order.succ (zs[0]'(by omega) + 1) by
        rw [Order.succ_eq_add_one, add_assoc (zs[0]'(by omega))]; norm_num]
      exact hw3_lim.succ_lt h1
    have h3 : zs[0]'(by omega) + 3 < ω ^ (3 : O) := by
      rw [show zs[0]'(by omega) + (3 : O) = Order.succ (zs[0]'(by omega) + 2) by
        rw [Order.succ_eq_add_one, add_assoc (zs[0]'(by omega))]; norm_num]
      exact hw3_lim.succ_lt h2
    have h4 : zs[0]'(by omega) + 4 < ω ^ (3 : O) := by
      rw [show zs[0]'(by omega) + (4 : O) = Order.succ (zs[0]'(by omega) + 3) by
        rw [Order.succ_eq_add_one, add_assoc (zs[0]'(by omega))]; norm_num]
      exact hw3_lim.succ_lt h3
    exact hle4.trans_lt h4
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hle : zs[i] ≤ zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hsh.1 i (zs.length - 1) hi (by omega) hlt).le
  exact hle.trans_lt hlast_lt

end OmegaBlocks

/-! ### 3. Exact `ω³`-boundary 3-level 2-spaced parity law -/

section OmegaCubeBoundary

private theorem exists_omega_sq_mul_above_finset_lt_omega_cube (F : Finset O) :
    ∃ K : ℕ, ∀ x ∈ F, x < (ω : O) ^ (3 : O) → x < (ω : O) ^ (2 : O) * ((K + 1 : ℕ) : O) := by
  classical
  have hw2_pos : (0 : O) < ω ^ (2 : O) := Ordinal.opow_pos (2 : O) Ordinal.omega0_pos
  have hw2_ne : (ω : O) ^ (2 : O) ≠ 0 := hw2_pos.ne'
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases ha : a < (ω : O) ^ (3 : O)
    · have hdiv : a / (ω ^ (2 : O)) < ω := by
        rw [← Ordinal.lt_mul_iff_div_lt hw2_ne, ← omega_cube_eq]; exact ha
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv
      have hmod : a % (ω ^ (2 : O)) < ω ^ (2 : O) := Ordinal.mod_lt a hw2_ne
      have ha_lt : a < ω ^ (2 : O) * ((m + 1 : ℕ) : O) := by
        have h1 := Ordinal.div_add_mod a (ω ^ (2 : O))
        rw [hm] at h1
        calc a = ω ^ (2 : O) * (m : O) + a % (ω ^ (2 : O)) := h1.symm
          _ < ω ^ (2 : O) * (m : O) + ω ^ (2 : O) := add_lt_add_right hmod _
          _ = ω ^ (2 : O) * ((m + 1 : ℕ) : O) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      refine ⟨max K m, fun x hx hlt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha_lt.trans_le (mul_le_mul_right
          (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_right K m) 1)) _)
      · exact (hK x hx' hlt).trans_le (mul_le_mul_right
          (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left K m) 1)) _)
    · refine ⟨K, fun x hx hlt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact absurd hlt ha
      · exact hK x hx' hlt

private theorem omega_sq_mul_succ_add_four_lt_omega_cube (K : ℕ) :
    (ω : O) ^ (2 : O) * ((K + 1 : ℕ) : O) + 4 < (ω : O) ^ (3 : O) := by
  have hw2_pos : (0 : O) < ω ^ (2 : O) := Ordinal.opow_pos (2 : O) Ordinal.omega0_pos
  have h4_lt : (4 : O) < ω ^ (2 : O) := by
    have hsq : (ω : O) ^ (2 : O) = ω * ω := by
      rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
    rw [hsq]
    calc (4 : O) < ω := Ordinal.natCast_lt_omega0 4
      _ = ω * 1 := (mul_one ω).symm
      _ < ω * ω := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono Ordinal.one_lt_omega0
  rw [omega_cube_eq]
  calc ω ^ (2 : O) * ((K + 1 : ℕ) : O) + 4
      < ω ^ (2 : O) * ((K + 1 : ℕ) : O) + ω ^ (2 : O) := add_lt_add_right h4_lt _
    _ = ω ^ (2 : O) * ((K + 2 : ℕ) : O) := by
        rw [show ((K + 2 : ℕ) : O) = ((K + 1 : ℕ) : O) + 1 by push_cast; rw [add_assoc]; norm_num, mul_add, mul_one]
    _ < ω ^ (2 : O) * ω :=
        (Ordinal.isNormal_mul_right hw2_pos).strictMono (Ordinal.natCast_lt_omega0 (K + 2))

/-- `Fact [ω³, ω³ + 1, ω³ + 2] 1` holds. -/
theorem fact_omega_cube_triple_1 :
    SubtleOmega.Fact [(ω : O) ^ (3 : O), ω ^ (3 : O) + 1, ω ^ (3 : O) + 2] 1 := by
  classical
  let a : O := ω ^ (3 : O)
  have hnc : NoCrossing a := noCrossing_omega_cube
  have hlt01 : a < a + 1 := Order.lt_succ _
  have hlt12 : a + 1 < a + 2 := add_lt_add_right (by norm_num) a
  have hpw : ([a, a + 1, a + 2] : List O).Pairwise (· < ·) := by simp [hlt01, hlt12, hlt01.trans hlt12]
  have hc : ([a, a + 1, a + 2] : List O).getLast? = some (a + 2) := rfl
  refine fact_of_basic hc ⟨⟨hpw, Nat.zero_lt_one, by simp⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨K, hK⟩ := exists_omega_sq_mul_above_finset_lt_omega_cube F
    let wK : O := ω ^ (2 : O) * ((K + 1 : ℕ) : O)
    have hwK_lt : wK < a :=
      lt_of_le_of_lt (le_self_add) (omega_sq_mul_succ_add_four_lt_omega_cube K)
    let h : O → O := fun x => if x < a then x else if x = a then wK else a
    have hF_cases : ∀ x ∈ F, x < a ∨ x = a ∨ x = a + 1 := by
      intro x hx
      by_cases h1 : x < a
      · exact Or.inl h1
      · right
        rcases (not_lt.mp h1).eq_or_lt with rfl | hgt
        · exact Or.inl rfl
        · right
          have hge1 : a + 1 ≤ x := Order.succ_le_of_lt hgt
          have hle1 : x ≤ a + 1 := by
            have : x < Order.succ (a + 1) := by
              rw [Order.succ_eq_add_one, show a + 1 + 1 = a + 2 by rw [add_assoc a]; norm_num]
              exact hlow x hx
            exact Order.lt_succ_iff.mp this
          exact le_antisymm hle1 hge1
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      rcases hF_cases x hx with hx1 | rfl | rfl <;> rcases hF_cases y hy with hy1 | rfl | rfl
      · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
      · simp only [h, if_pos hx1, if_neg (lt_irrefl _)]; exact hK x hx hx1
      · simp only [h, if_pos hx1, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']; exact hx1
      · exact absurd (hxy.trans hy1) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · simp only [h, if_neg (lt_irrefl _), if_neg (not_lt_of_ge hlt01.le),
          if_neg hlt01.ne']; exact hwK_lt
      · exact absurd (hlt01.trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd (hlt01.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x _ hlt_all; simp only [h, if_pos (hlt_all a (by simp [a]))]
    · intro i u v hu hv _
      have hi : i = 0 := by have hvi := (List.getElem?_eq_some_iff.mp hv).1; simp at hvi; omega
      subst hi
      simp only [Nat.zero_add] at hu hv
      cases hu; cases hv
      change h (a + 1) = a
      simp only [h, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']
    · intro ys m ⟨hyf, hylast⟩ hsub
      have hysh := fact_shape hyf
      have hyne : ys ≠ [] := by intro he; have := hysh.2.2; simp [he] at this
      have hlt_c : ∀ y ∈ ys, h y < a + 2 := by
        intro y hy
        rcases hF_cases y (hsub y hy) with hy1 | rfl | rfl
        · simp only [h, if_pos hy1]; exact hy1.trans (hlt01.trans hlt12)
        · simp only [h, if_neg (lt_irrefl _)]; exact hwK_lt.trans (hlt01.trans hlt12)
        · simp only [h, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']; exact hlt01.trans hlt12
      by_cases hlen : ys.length = m + 1
      · refine ⟨fact_of_len_eq_succ ?_ hysh.2.1 (by simp [hlen]), ?_⟩
        · exact List.pairwise_map.mpr
            (hysh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
        · intro d hd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
          exact hlt_c y hy
      · have hlen2 : m + 2 ≤ ys.length := by have := hysh.2.2; omega
        have h0_lt : ys[0]'(by omega) < a := by
          rcases hF_cases _ (hsub _ (List.getElem_mem _)) with h1 | heq | heq
          · exact h1
          · have hlast_lt : ys.getLast hyne < a + 2 := hylast _ (List.getLast?_eq_some_getLast hyne)
            have hlen_le := length_le_of_pairwise_head_last hysh.1 hyne heq.ge
              (show ys.getLast hyne ≤ a + ((1 : ℕ) : O) by
                have : ys.getLast hyne < Order.succ (a + 1) := by
                  rw [Order.succ_eq_add_one, show a + 1 + 1 = a + 2 by rw [add_assoc a]; norm_num]; exact hlast_lt
                simpa using Order.lt_succ_iff.mp this)
            have := hysh.2.1; omega
          · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hlen2
            rw [heq] at hlim
            exact absurd (Order.covBy_succ a) (by rw [Order.succ_eq_add_one]; exact fun hc => hlim.2 _ hc)
        have hall_lt : ∀ y ∈ ys, y < a := hnc ys m hyf hlen2 h0_lt
        have hmap_eq : ys.map h = ys := by
          conv_rhs => rw [← List.map_id ys]
          exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
        rw [hmap_eq]; exact ⟨hyf, hylast⟩
  · intro _ h2; simp at h2
  · rintro ⟨h1, _⟩; simp at h1; omega

/-- `Fact [ω³, ω³ + 3, ω³ + 4] 1` holds. -/
theorem fact_omega_cube_triple_3 :
    SubtleOmega.Fact [(ω : O) ^ (3 : O), ω ^ (3 : O) + 3, ω ^ (3 : O) + 4] 1 := by
  classical
  let a : O := ω ^ (3 : O)
  have hnc : NoCrossing a := noCrossing_omega_cube
  have htr1 : SubtleOmega.Fact [a, a + 1, a + 2] 1 := fact_omega_cube_triple_1
  have hlt01 : a < a + 1 := Order.lt_succ _
  have hlt12 : a + 1 < a + 2 := add_lt_add_right (by norm_num) a
  have hlt23 : a + 2 < a + 3 := add_lt_add_right (by norm_num) a
  have hlt34 : a + 3 < a + 4 := add_lt_add_right (by norm_num) a
  have hpw : ([a, a + 3, a + 4] : List O).Pairwise (· < ·) := by
    simp [hlt01.trans (hlt12.trans hlt23), hlt34, hlt01.trans (hlt12.trans (hlt23.trans hlt34))]
  have hc : ([a, a + 3, a + 4] : List O).getLast? = some (a + 4) := rfl
  refine fact_of_basic hc ⟨⟨hpw, Nat.zero_lt_one, by simp⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨K, hK⟩ := exists_omega_sq_mul_above_finset_lt_omega_cube F
    let wK : O := ω ^ (2 : O) * ((K + 1 : ℕ) : O)
    have hwK_add2_lt : wK + 2 < a :=
      lt_of_le_of_lt (add_le_add_right (by norm_num) wK) (omega_sq_mul_succ_add_four_lt_omega_cube K)
    let h : O → O := fun x =>
      if x < a then x
      else if x = a then wK
      else if x = a + 1 then wK + 1
      else if x = a + 2 then wK + 2
      else a
    have hF_cases : ∀ x ∈ F, x < a ∨ x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3 := by
      intro x hx
      by_cases h0' : x < a
      · exact Or.inl h0'
      · right
        have hge : a ≤ x := not_lt.mp h0'
        have hsub : x - a < 4 := by
          have hadd : a + (x - a) = x := Ordinal.add_sub_cancel_of_le hge
          have hxlt := hlow x hx; rw [← hadd] at hxlt; exact (add_lt_add_iff_left a).mp hxlt
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hsub.trans (Ordinal.natCast_lt_omega0 4))
        have hn4 : n < 4 := Nat.cast_lt.mp (hn ▸ hsub)
        have hxeq : x = a + (n : O) := by rw [← hn, Ordinal.add_sub_cancel_of_le hge]
        interval_cases n
        · left; simpa using hxeq
        · right; left; simpa using hxeq
        · right; right; left; simpa using hxeq
        · right; right; right; simpa using hxeq
    have hw01 : wK < wK + 1 := Order.lt_succ _
    have hw12 : wK + 1 < wK + 2 := add_lt_add_right (by norm_num) wK
    have hval0 : h a = wK := by simp [h]
    have hval1 : h (a + 1) = wK + 1 := by simp [h, not_lt_of_ge hlt01.le, hlt01.ne']
    have hval2 : h (a + 2) = wK + 2 := by
      have h02 := hlt01.trans hlt12; simp [h, not_lt_of_ge h02.le, h02.ne', hlt12.ne']
    have hval3 : h (a + 3) = a := by
      have h03 := hlt01.trans (hlt12.trans hlt23); have h13 := hlt12.trans hlt23
      simp [h, not_lt_of_ge h03.le, h03.ne', h13.ne', hlt23.ne']
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      rcases hF_cases x hx with hx1 | rfl | rfl | rfl | rfl <;>
        rcases hF_cases y hy with hy1 | rfl | rfl | rfl | rfl
      · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
      · rw [show h x = x by simp [h, hx1], hval0]; exact hK x hx hx1
      · rw [show h x = x by simp [h, hx1], hval1]; exact (hK x hx hx1).trans hw01
      · rw [show h x = x by simp [h, hx1], hval2]; exact (hK x hx hx1).trans (hw01.trans hw12)
      · rw [show h x = x by simp [h, hx1], hval3]; exact hx1
      · exact absurd (hxy.trans hy1) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · rw [hval0, hval1]; exact hw01
      · rw [hval0, hval2]; exact hw01.trans hw12
      · rw [hval0, hval3]; exact (hw01.trans hw12).trans hwK_add2_lt
      · exact absurd (hlt01.trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd (hlt01.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · rw [hval1, hval2]; exact hw12
      · rw [hval1, hval3]; exact hw12.trans hwK_add2_lt
      · exact absurd ((hlt01.trans hlt12).trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd ((hlt01.trans hlt12).trans hxy) (lt_irrefl _)
      · exact absurd (hlt12.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
      · rw [hval2, hval3]; exact hwK_add2_lt
      · exact absurd ((hlt01.trans (hlt12.trans hlt23)).trans (hxy.trans hy1)) (lt_irrefl _)
      · exact absurd ((hlt01.trans (hlt12.trans hlt23)).trans hxy) (lt_irrefl _)
      · exact absurd ((hlt12.trans hlt23).trans hxy) (lt_irrefl _)
      · exact absurd (hlt23.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x _ hlt_all; simp only [h, if_pos (hlt_all a (by simp [a]))]
    · intro i u v hu hv _
      have hi : i = 0 := by have hvi := (List.getElem?_eq_some_iff.mp hv).1; simp at hvi; omega
      subst hi
      simp only [Nat.zero_add] at hu hv
      cases hu; cases hv; exact hval3
    · intro ys r ⟨hyf, hylast⟩ hsub
      have hysh := fact_shape hyf
      have hyne : ys ≠ [] := by intro he; have := hysh.2.2; simp [he] at this
      have hlt_c : ∀ y ∈ ys, h y < a + 4 := by
        intro y hy
        have h4 : a < a + 4 := hlt01.trans (hlt12.trans (hlt23.trans hlt34))
        rcases hF_cases y (hsub y hy) with hy1 | rfl | rfl | rfl | rfl
        · simp only [h, if_pos hy1]; exact hy1.trans h4
        · rw [hval0]; exact (hw01.trans hw12).trans (hwK_add2_lt.trans h4)
        · rw [hval1]; exact hw12.trans (hwK_add2_lt.trans h4)
        · rw [hval2]; exact hwK_add2_lt.trans h4
        · rw [hval3]; exact h4
      by_cases hylen : ys.length = r + 1
      · refine ⟨fact_of_len_eq_succ ?_ hysh.2.1 (by simp [hylen]), ?_⟩
        · exact List.pairwise_map.mpr
            (hysh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
        · intro d hd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
          exact hlt_c y hy
      · have hylen2 : r + 2 ≤ ys.length := by have := hysh.2.2; omega
        rcases hF_cases _ (hsub _ (List.getElem_mem _)) with h1 | heq | heq | heq | heq
        · have hall_lt : ∀ y ∈ ys, y < a := hnc ys r hyf hylen2 h1
          have hmap_eq : ys.map h = ys := by
            conv_rhs => rw [← List.map_id ys]
            exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
          rw [hmap_eq]; exact ⟨hyf, hylast⟩
        · have hylast_lt : ys.getLast hyne < a + 4 := hylast _ (List.getLast?_eq_some_getLast hyne)
          have hylast_le2 : ys.getLast hyne ≤ a + 2 := by
            by_contra hgt2
            have hpin_gt : a + 2 < ys[r]'(by omega) :=
              lt_pin_of_noCrossing_fact hnc hyf hylen2 heq htr1 (by simp) rfl (not_le.mp hgt2)
            have hpin_ge3 : a + 3 ≤ ys[r]'(by omega) := by
              have : Order.succ (a + 2) ≤ ys[r]'(by omega) := Order.succ_le_of_lt hpin_gt
              rwa [Order.succ_eq_add_one, add_assoc, show (2 : O) + 1 = 3 by norm_num] at this
            have hpin_lt_last : ys[r]'(by omega) < ys.getLast hyne := by
              rw [List.getLast_eq_getElem hyne]
              exact List.pairwise_iff_getElem.mp hysh.1 r (ys.length - 1) (by omega) (by omega) (by omega)
            have hlast_ge4 : a + 4 ≤ ys.getLast hyne := by
              have : Order.succ (a + 3) ≤ ys.getLast hyne := Order.succ_le_of_lt (hpin_ge3.trans_lt hpin_lt_last)
              rwa [Order.succ_eq_add_one, add_assoc, show (3 : O) + 1 = 4 by norm_num] at this
            exact not_lt_of_ge hlast_ge4 hylast_lt
          have hys_eq := eq_triple_of_head_last_le_two hysh.1 (by have := hysh.2.1; omega) heq hylast_le2
          have hr1 : r = 1 := by have := hysh.2.1; have : ys.length = 3 := (by rw [hys_eq]; rfl); omega
          subst hr1; rw [hys_eq]
          simp only [List.map_cons, List.map_nil, hval0, hval1, hval2]
          refine ⟨?_, fun d hd => ?_⟩
          · have hwK_eq : wK = ω ^ (2 : O) * (K : O) + ω ^ (2 : O) := by
              show ω ^ (2 : O) * ((K + 1 : ℕ) : O) = ω ^ (2 : O) * (K : O) + ω ^ (2 : O)
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            rw [hwK_eq]
            exact fact_add_omega_sq_triple_1 (boundedAt_omega_sq_mul K)
          · simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hd; cases hd
            exact hwK_add2_lt.trans (hlt01.trans (hlt12.trans (hlt23.trans hlt34)))
        · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hylen2; rw [heq] at hlim
          exact absurd (Order.covBy_succ a) (by rw [Order.succ_eq_add_one]; exact fun hc => hlim.2 _ hc)
        · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hylen2; rw [heq] at hlim
          exact absurd (Order.covBy_succ (a + 1)) (by
            rw [Order.succ_eq_add_one, show a + 1 + 1 = a + 2 by rw [add_assoc a]; norm_num]; exact fun hc => hlim.2 _ hc)
        · have hlim := fact_head_isSuccLimit_of_nontrivial hyf hylen2; rw [heq] at hlim
          exact absurd (Order.covBy_succ (a + 2)) (by
            rw [Order.succ_eq_add_one, show a + 2 + 1 = a + 3 by rw [add_assoc a]; norm_num]; exact fun hc => hlim.2 _ hc)
  · intro _ h2; simp at h2
  · rintro ⟨h1, _⟩; simp at h1; omega

/-- `Fact [ω³, ω³ + 5, ω³ + 6] 1` holds (3rd 2-spaced odd triple at `ω³`). -/
theorem fact_omega_cube_triple_5 :
    SubtleOmega.Fact [(ω : O) ^ (3 : O), ω ^ (3 : O) + 5, ω ^ (3 : O) + 6] 1 := by
  classical
  let a : O := ω ^ (3 : O)
  have hnc : NoCrossing a := noCrossing_omega_cube
  have htr1 : SubtleOmega.Fact [a, a + 1, a + 2] 1 := fact_omega_cube_triple_1
  have htr3 : SubtleOmega.Fact [a, a + 3, a + 4] 1 := fact_omega_cube_triple_3
  have hlt01 : a < a + 1 := Order.lt_succ _
  have hlt12 : a + 1 < a + 2 := add_lt_add_right (by norm_num) a
  have hlt23 : a + 2 < a + 3 := add_lt_add_right (by norm_num) a
  have hlt34 : a + 3 < a + 4 := add_lt_add_right (by norm_num) a
  have hlt45 : a + 4 < a + 5 := by rw [show a + 5 = (a + 4) + 1 by rw [add_assoc]; norm_num]; exact Order.lt_succ _
  have hlt56 : a + 5 < a + 6 := by rw [show a + 6 = (a + 5) + 1 by rw [add_assoc]; norm_num]; exact Order.lt_succ _
  have hpw : ([a, a + 5, a + 6] : List O).Pairwise (· < ·) := by
    simp [hlt01.trans (hlt12.trans (hlt23.trans (hlt34.trans hlt45))), hlt56,
      hlt01.trans (hlt12.trans (hlt23.trans (hlt34.trans (hlt45.trans hlt56))))]
  have hc : ([a, a + 5, a + 6] : List O).getLast? = some (a + 6) := rfl
  refine fact_of_basic hc ⟨⟨hpw, Nat.zero_lt_one, by simp⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨K, hK⟩ := exists_omega_sq_mul_above_finset_lt_omega_cube F
    let wK : O := ω ^ (2 : O) * ((K + 1 : ℕ) : O)
    have hwK_add4_lt : wK + 4 < a := omega_sq_mul_succ_add_four_lt_omega_cube K
    let h : O → O := fun x =>
      if x < a then x
      else if x = a then wK
      else if x = a + 1 then wK + 1
      else if x = a + 2 then wK + 2
      else if x = a + 3 then wK + 3
      else if x = a + 4 then wK + 4
      else a
    have hF_cases : ∀ x ∈ F, x < a ∨ ∃ n : ℕ, n < 6 ∧ x = a + (n : O) := by
      intro x hx
      by_cases h0' : x < a
      · exact Or.inl h0'
      · right
        have hge : a ≤ x := not_lt.mp h0'
        have hsub : x - a < 6 := by
          have hadd : a + (x - a) = x := Ordinal.add_sub_cancel_of_le hge
          have hxlt := hlow x hx; rw [← hadd] at hxlt; exact (add_lt_add_iff_left a).mp hxlt
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hsub.trans (Ordinal.natCast_lt_omega0 6))
        exact ⟨n, Nat.cast_lt.mp (hn ▸ hsub), by rw [← hn, Ordinal.add_sub_cancel_of_le hge]⟩
    have hval_lt5 : ∀ n : ℕ, n < 5 → h (a + (n : O)) = wK + (n : O) := by
      intro n hn
      interval_cases n
      · simp [h]
      · simp [h, not_lt_of_ge hlt01.le, hlt01.ne']
      · have h02 := hlt01.trans hlt12; simp [h, not_lt_of_ge h02.le, h02.ne', hlt12.ne']
      · have h03 := hlt01.trans (hlt12.trans hlt23); have h13 := hlt12.trans hlt23
        simp [h, not_lt_of_ge h03.le, h03.ne', h13.ne', hlt23.ne']
      · have h04 := hlt01.trans (hlt12.trans (hlt23.trans hlt34))
        have h14 := hlt12.trans (hlt23.trans hlt34); have h24 := hlt23.trans hlt34
        simp [h, not_lt_of_ge h04.le, h04.ne', h14.ne', h24.ne', hlt34.ne']
    have hval5 : h (a + 5) = a := by
      have h05 := hlt01.trans (hlt12.trans (hlt23.trans (hlt34.trans hlt45)))
      have h15 := hlt12.trans (hlt23.trans (hlt34.trans hlt45))
      have h25 := hlt23.trans (hlt34.trans hlt45); have h35 := hlt34.trans hlt45
      simp [h, not_lt_of_ge h05.le, h05.ne', h15.ne', h25.ne', h35.ne', hlt45.ne']
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      rcases hF_cases x hx with hx1 | ⟨nx, hnx, rfl⟩
      · rcases hF_cases y hy with hy1 | ⟨ny, hny, rfl⟩
        · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
        · by_cases hny5 : ny < 5
          · rw [show h x = x by simp [h, hx1], hval_lt5 ny hny5]
            exact (hK x hx hx1).trans_le (le_self_add)
          · have hny_eq : ny = 5 := by omega
            subst hny_eq
            rw [show h x = x by simp [h, hx1], show a + ((5 : ℕ) : O) = a + 5 by norm_num, hval5]
            exact hx1
      · rcases hF_cases y hy with hy1 | ⟨ny, hny, rfl⟩
        · exact absurd ((le_self_add).trans_lt (hxy.trans hy1)) (lt_irrefl _)
        · have hnx_lt_ny : nx < ny := Nat.cast_lt.mp ((add_lt_add_iff_left a).mp hxy)
          have hnx5 : nx < 5 := by omega
          rw [hval_lt5 nx hnx5]
          by_cases hny5 : ny < 5
          · rw [hval_lt5 ny hny5]; exact add_lt_add_right (Nat.cast_lt.mpr hnx_lt_ny) wK
          · have hny_eq : ny = 5 := by omega
            subst hny_eq
            rw [show a + ((5 : ℕ) : O) = a + 5 by norm_num, hval5]
            exact (add_le_add_right (Nat.cast_le.mpr (show nx ≤ 4 by omega)) wK).trans_lt
              (by simpa using hwK_add4_lt)
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x _ hlt_all; simp only [h, if_pos (hlt_all a (by simp [a]))]
    · intro i u v hu hv _
      have hi : i = 0 := by have hvi := (List.getElem?_eq_some_iff.mp hv).1; simp at hvi; omega
      subst hi
      simp only [Nat.zero_add] at hu hv
      cases hu; cases hv; exact hval5
    · intro ys r ⟨hyf, hylast⟩ hsub
      have hysh := fact_shape hyf
      have hyne : ys ≠ [] := by intro he; have := hysh.2.2; simp [he] at this
      have hlt_c : ∀ y ∈ ys, h y < a + 6 := by
        intro y hy
        have h6 : a < a + 6 := hlt01.trans (hlt12.trans (hlt23.trans (hlt34.trans (hlt45.trans hlt56))))
        rcases hF_cases y (hsub y hy) with hy1 | ⟨ny, hny, rfl⟩
        · simp only [h, if_pos hy1]; exact hy1.trans h6
        · by_cases hny5 : ny < 5
          · rw [hval_lt5 ny hny5]
            exact ((add_le_add_right (Nat.cast_le.mpr (show ny ≤ 4 by omega)) wK).trans_lt
              (by simpa using hwK_add4_lt)).trans h6
          · have hny_eq : ny = 5 := by omega
            subst hny_eq
            rw [show a + ((5 : ℕ) : O) = a + 5 by norm_num, hval5]; exact h6
      by_cases hylen : ys.length = r + 1
      · refine ⟨fact_of_len_eq_succ ?_ hysh.2.1 (by simp [hylen]), ?_⟩
        · exact List.pairwise_map.mpr
            (hysh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
        · intro d hd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
          exact hlt_c y hy
      · have hylen2 : r + 2 ≤ ys.length := by have := hysh.2.2; omega
        rcases hF_cases _ (hsub _ (List.getElem_mem _)) with h1 | ⟨n0, hn0, heq0⟩
        · have hall_lt : ∀ y ∈ ys, y < a := hnc ys r hyf hylen2 h1
          have hmap_eq : ys.map h = ys := by
            conv_rhs => rw [← List.map_id ys]
            exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
          rw [hmap_eq]; exact ⟨hyf, hylast⟩
        · have hn0_eq : n0 = 0 := by
            cases n0 with
            | zero => rfl
            | succ m =>
              have hlim := fact_head_isSuccLimit_of_nontrivial hyf hylen2
              rw [heq0] at hlim
              have hsucc : Order.succ (a + (m : O)) = a + ((m + 1 : ℕ) : O) := by
                rw [Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
              exact absurd (hsucc ▸ Order.covBy_succ _) (hlim.2 _)
          subst hn0_eq
          simp only [Nat.cast_zero, add_zero] at heq0
          -- ys[0] = a and ys.getLast < a + 6: by crossing-pin kill law against htr3, ys.getLast ≤ a + 4!
          have hylast_lt : ys.getLast hyne < a + 6 := hylast _ (List.getLast?_eq_some_getLast hyne)
          have hylast_le4 : ys.getLast hyne ≤ a + 4 := by
            by_contra hgt4
            have hpin_gt : a + 4 < ys[r]'(by omega) :=
              lt_pin_of_noCrossing_fact hnc hyf hylen2 heq0 htr3 (by simp) rfl (not_le.mp hgt4)
            have hpin_ge5 : a + 5 ≤ ys[r]'(by omega) := by
              have : Order.succ (a + 4) ≤ ys[r]'(by omega) := Order.succ_le_of_lt hpin_gt
              rwa [Order.succ_eq_add_one, add_assoc, show (4 : O) + 1 = 5 by norm_num] at this
            have hpin_lt_last : ys[r]'(by omega) < ys.getLast hyne := by
              rw [List.getLast_eq_getElem hyne]
              exact List.pairwise_iff_getElem.mp hysh.1 r (ys.length - 1) (by omega) (by omega) (by omega)
            have hlast_ge6 : a + 6 ≤ ys.getLast hyne := by
              have : Order.succ (a + 5) ≤ ys.getLast hyne := Order.succ_le_of_lt (hpin_ge5.trans_lt hpin_lt_last)
              rwa [Order.succ_eq_add_one, add_assoc, show (5 : O) + 1 = 6 by norm_num] at this
            exact not_lt_of_ge hlast_ge6 hylast_lt
          have hmap_pw : (ys.map h).Pairwise (· < ·) :=
            List.pairwise_map.mpr
              (hysh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
          have hwK_eq : wK = ω ^ (2 : O) * (K : O) + ω ^ (2 : O) := by
            show ω ^ (2 : O) * ((K + 1 : ℕ) : O) = ω ^ (2 : O) * (K : O) + ω ^ (2 : O)
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          by_cases hle2 : ys.getLast hyne ≤ a + 2
          · have hys_eq := eq_triple_of_head_last_le_two hysh.1 (by have := hysh.2.1; omega) heq0 hle2
            have hr1 : r = 1 := by have := hysh.2.1; have : ys.length = 3 := (by rw [hys_eq]; rfl); omega
            subst hr1; rw [hys_eq]
            have hv0 := hval_lt5 0 (by omega); simp only [Nat.cast_zero, add_zero] at hv0
            have hv1 := hval_lt5 1 (by omega); simp only [Nat.cast_one] at hv1
            have hv2 := hval_lt5 2 (by omega); simp only [Nat.cast_ofNat] at hv2
            simp only [List.map_cons, List.map_nil, hv0, hv1, hv2]
            refine ⟨?_, fun d hd => ?_⟩
            · rw [hwK_eq]; exact fact_add_omega_sq_triple_1 (boundedAt_omega_sq_mul K)
            · simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hd; cases hd
              exact (lt_of_le_of_lt (add_le_add_right (by norm_num) wK) hwK_add4_lt).trans
                (hlt01.trans (hlt12.trans (hlt23.trans (hlt34.trans (hlt45.trans hlt56)))))
          · -- a + 2 < ys.getLast ≤ a + 4: by crossing-pin kill law against htr1, a + 3 ≤ ys[r] < ys.getLast ≤ a + 4!
            have hpin_gt2 : a + 2 < ys[r]'(by omega) :=
              lt_pin_of_noCrossing_fact hnc hyf hylen2 heq0 htr1 (by simp) rfl (not_le.mp hle2)
            have hpin_ge3 : a + 3 ≤ ys[r]'(by omega) := by
              have : Order.succ (a + 2) ≤ ys[r]'(by omega) := Order.succ_le_of_lt hpin_gt2
              rwa [Order.succ_eq_add_one, add_assoc, show (2 : O) + 1 = 3 by norm_num] at this
            have hpin_lt_last : ys[r]'(by omega) < ys.getLast hyne := by
              rw [List.getLast_eq_getElem hyne]
              exact List.pairwise_iff_getElem.mp hysh.1 r (ys.length - 1) (by omega) (by omega) (by omega)
            have hlast_ge4 : a + 4 ≤ ys.getLast hyne := by
              have : Order.succ (a + 3) ≤ ys.getLast hyne := Order.succ_le_of_lt (hpin_ge3.trans_lt hpin_lt_last)
              rwa [Order.succ_eq_add_one, add_assoc, show (3 : O) + 1 = 4 by norm_num] at this
            have hlast_eq4 : ys.getLast hyne = a + 4 := le_antisymm hylast_le4 hlast_ge4
            have hpin_eq3 : ys[r]'(by omega) = a + 3 := by
              have hle3 : ys[r]'(by omega) ≤ a + 3 := by
                have : ys[r]'(by omega) < Order.succ (a + 3) := by
                  rw [Order.succ_eq_add_one, add_assoc, show (3 : O) + 1 = 4 by norm_num, ← hlast_eq4]
                  exact hpin_lt_last
                exact Order.lt_succ_iff.mp this
              exact le_antisymm hle3 hpin_ge3
            have hlen_eq : ys.length = r + 2 := by
              by_contra hne_len
              have hr1_lt : r + 1 < ys.length - 1 := by omega
              have h1 : ys[r]'(by omega) < ys[r + 1]'(by omega) :=
                List.pairwise_iff_getElem.mp hysh.1 r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r)
              have h2 : ys[r + 1]'(by omega) < ys.getLast hyne := by
                rw [List.getLast_eq_getElem hyne]
                exact List.pairwise_iff_getElem.mp hysh.1 (r + 1) (ys.length - 1) (by omega) (by omega) hr1_lt
              rw [hpin_eq3] at h1
              rw [hlast_eq4] at h2
              have hge4 : a + 4 ≤ ys[r + 1]'(by omega) := by
                have : Order.succ (a + 3) ≤ ys[r + 1]'(by omega) := Order.succ_le_of_lt h1
                rwa [Order.succ_eq_add_one, add_assoc, show (3 : O) + 1 = 4 by norm_num] at this
              exact not_lt_of_ge hge4 h2
            refine ⟨?_, fun d hd => ?_⟩
            · have hv0 : (ys.map h)[0]'(by simp; omega) = ω ^ (2 : O) * (K : O) + ω ^ (2 : O) := by
                rw [List.getElem_map, heq0, ← hwK_eq]
                simpa using hval_lt5 0 (by omega)
              have hvr : (ys.map h)[r]'(by simp; omega) = ω ^ (2 : O) * (K : O) + ω ^ (2 : O) + 3 := by
                rw [List.getElem_map, hpin_eq3, ← hwK_eq]
                simpa using hval_lt5 3 (by omega)
              have hvlast : (ys.map h).getLast (by simp [hyne]) = ω ^ (2 : O) * (K : O) + ω ^ (2 : O) + 4 := by
                rw [List.getLast_map, hlast_eq4, ← hwK_eq]
                simpa using hval_lt5 4 (by omega)
              exact fact_add_omega_sq_shift_three (boundedAt_omega_sq_mul K) hmap_pw hysh.2.1
                (by simp [hlen_eq]) hv0 hvr hvlast
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
              exact hlt_c y hy
  · intro _ h2; simp at h2
  · rintro ⟨h1, _⟩; simp at h1; omega

/-- `¬ Fact [ω³, ω³ + 2, ω³ + 3] 1` (even-offset parity obstruction at `ω³`). -/
theorem not_fact_omega_cube_triple_2 :
    ¬ SubtleOmega.Fact [(ω : O) ^ (3 : O), ω ^ (3 : O) + 2, ω ^ (3 : O) + 3] 1 := by
  intro hf
  have hlt := lt_pin_of_noCrossing_fact noCrossing_omega_cube hf (by simp) rfl
    fact_omega_cube_triple_1 (by simp) rfl (by
      simp only [List.getLast_cons_cons, List.getLast_singleton]
      rw [show (ω : O) ^ (3 : O) + 3 = (ω ^ (3 : O) + 2) + 1 by rw [add_assoc]; norm_num]
      exact Order.lt_succ _)
  simp at hlt

/-- `¬ Fact [ω³, ω³ + 4, ω³ + 5] 1` (second even-offset parity obstruction at `ω³`). -/
theorem not_fact_omega_cube_triple_4 :
    ¬ SubtleOmega.Fact [(ω : O) ^ (3 : O), ω ^ (3 : O) + 4, ω ^ (3 : O) + 5] 1 := by
  intro hf
  have hlt := lt_pin_of_noCrossing_fact noCrossing_omega_cube hf (by simp) rfl
    fact_omega_cube_triple_3 (by simp) rfl (by
      simp only [List.getLast_cons_cons, List.getLast_singleton]
      rw [show (ω : O) ^ (3 : O) + 5 = (ω ^ (3 : O) + 4) + 1 by rw [add_assoc]; norm_num]
      exact Order.lt_succ _)
  simp at hlt

/-- **Sharp `ω³`-head upper bound**: every nontrivial `Fact zs l` with `zs[0] = ω³` satisfies
`zs.getLast ≤ ω³ + 6` (by 6-step strict-monotonicity pigeonhole against `< ω³`'s `+4` cap). -/
theorem fact_omega_cube_head_le_add_six {zs : List O} {l : ℕ}
    (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = (ω : O) ^ (3 : O)) :
    zs.getLast (by intro h; simp [h] at hlen) ≤ (ω : O) ^ (3 : O) + 6 := by
  classical
  let a : O := ω ^ (3 : O)
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  by_contra hgt
  have hlt_c : a + 6 < zs.getLast hne := not_le.mp hgt
  let c := zs.getLast hne
  have hsh := fact_shape hf
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold hc hf).1.2.1
  let P : Finset O := (Finset.range 7).image (fun n : ℕ => a + (n : O))
  let F : Finset O := P ∪ {zs[l]'(by omega)}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, P, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hy
    rcases hy with ⟨n, hn, rfl⟩ | rfl
    · exact (add_le_add_right (Nat.cast_le.mpr (show n ≤ 6 by omega)) a).trans_lt (by simpa using hlt_c)
    · rw [show c = zs[zs.length - 1]'(by omega) from List.getLast_eq_getElem hne]
      exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  obtain ⟨h, hmono, _, hpin, hpres⟩ := hrefl F hlow
  have hmemP : ∀ n : ℕ, n ≤ 6 → a + (n : O) ∈ F := fun n hn => by
    simp only [F, P, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨n, by omega, rfl⟩
  have hdrop0 : zs.dropLast[0]? = some a := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0]
  have hdropl : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
  have hfl : h (zs[l]'(by omega)) = a :=
    hpin 0 a (zs[l]'(by omega)) hdrop0 hdropl (by simp [F])
  have ha_lt_zl : a < zs[l]'(by omega) := by
    change (ω : O) ^ (3 : O) < zs[l]'(by omega)
    rw [← h0]; exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have hha_lt : h a < a :=
    (hmono a (by simpa using hmemP 0 (by omega)) (zs[l]'(by omega)) (by simp [F]) ha_lt_zl).trans_eq hfl
  have himg5 : SubtleOmega.Fact ([a, a + 5, a + 6].map h) 1 :=
    (hpres _ 1 ⟨fact_omega_cube_triple_5, fun d hd => by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hd; cases hd; exact hlt_c⟩
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · simpa using hmemP 0 (by omega)
        · simpa using hmemP 5 (by omega)
        · simpa using hmemP 6 (by omega))).1
  have hle4 := nontrivial_fact_lt_omega_cube_bound himg5 (by simp) (by simpa using hha_lt)
  have hge6 : h a + ((6 : ℕ) : O) ≤ h (a + ((6 : ℕ) : O)) :=
    add_nat_le_of_strictMono_chain 6 fun i j hij hj =>
      hmono _ (hmemP i (by omega)) _ (hmemP j hj) (add_lt_add_right (Nat.cast_lt.mpr hij) a)
  simp only [List.map_cons, List.map_nil, List.getLast_cons_cons, List.getLast_singleton,
    List.getElem_cons_zero] at hle4
  have h6le4 : h a + 6 ≤ h a + 4 := (by simpa using hge6 : h a + 6 ≤ h (a + 6)).trans hle4
  have : (6 : O) ≤ 4 := (add_le_add_iff_left (h a)).mp h6le4
  have : (6 : ℕ) ≤ 4 := Nat.cast_le.mp (by simpa using this)
  omega

/-- `¬ Fact [ω³, b, c] 1` for all `b ≥ ω³ + 6`. -/
theorem not_fact_omega_cube_ge_six (b c : O) (hb : (ω : O) ^ (3 : O) + 6 ≤ b) :
    ¬ SubtleOmega.Fact [(ω : O) ^ (3 : O), b, c] 1 := by
  intro hf
  have hsh := fact_shape hf
  have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsh.1).2).1 c (by simp)
  have hle6 := fact_omega_cube_head_le_add_six hf (by simp) rfl
  simp only [List.getLast_cons_cons, List.getLast_singleton] at hle6
  exact not_lt_of_ge hle6 (hb.trans_lt hbc)

/-- `NoCrossing (ω³ + 7)` holds unconditionally in ZFC. -/
theorem noCrossing_omega_cube_add_seven : NoCrossing ((ω : O) ^ (3 : O) + 7) := by
  intro zs l hf hlen h0 z hz
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  have hz0_le : zs[0]'(by omega) ≤ (ω : O) ^ (3 : O) := by
    by_contra hgt
    have h1 : (ω : O) ^ (3 : O) < zs[0]'(by omega) := not_le.mp hgt
    have h2 : zs[0]'(by omega) < (ω : O) ^ (3 : O) + ω :=
      h0.trans (add_lt_add_right (Ordinal.natCast_lt_omega0 7) _)
    exact no_isSuccLimit_between_add_omega ((ω : O) ^ (3 : O)) h1 h2 hlim
  have hlast_lt : zs.getLast hne < (ω : O) ^ (3 : O) + 7 := by
    rcases hz0_le.eq_or_lt with heq | hlt
    · have hle6 := fact_omega_cube_head_le_add_six hf hlen heq
      exact hle6.trans_lt (add_lt_add_right (by norm_num) _)
    · exact (noCrossing_getLast noCrossing_omega_cube hf hlen hlt).trans
        (by simp)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hle : zs[i] ≤ zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hsh.1 i (zs.length - 1) hi (by omega) hlt).le
  exact hle.trans_lt hlast_lt

end OmegaCubeBoundary


/-! ### 4. Finite-block pinning gluing and `Covers (ω³ + 7) S_I` -/

section StageOneCovers

/-- Stage-1 `I`-closure ordinal `S_I := ImageCore.next (0 : Ordinal.{0})`. -/
noncomputable abbrev stageOneI : O := ImageCore.next (0 : O)

private lemma countable_Iio_zero : (Set.Iio (0 : O)).Countable := by
  have : Set.Iio (0 : O) = ∅ := by
    ext x; simp
  rw [this]; exact Set.countable_empty

/-- **General Finite-Block Pinning Gluing Theorem:**
If `α ≤ S_I`, `NoCrossing α`, and there is a finite witness block `P` such that every
`Copy 0 (F ∪ P)` sends every `q ∈ F` with `α ≤ q` to some `g q ≥ α`, then `Covers α S_I`. -/
theorem covers_stageOneI_of_noCrossing_pinnedBlock
    {α : O} (hα : α ≤ stageOneI) (hnc : NoCrossing α)
    (P : Finset O)
    (hpin : ∀ (F : Finset O) (g : O → O), P ⊆ F →
      ImageCore.Copy (0 : O) F g → ∀ q ∈ F, α ≤ q → α ≤ g q) :
    ImageCore.Covers α stageOneI := by
  have hcov0 : ImageCore.Covers (0 : O) stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.1
  intro F
  let F' : Finset O := F ∪ P
  obtain ⟨g, cg, hglt⟩ := hcov0 F'
  let h : O → O := fun x => if x < α then x else g x
  have hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
    intro p hp q hq hpq
    by_cases hpα : p < α
    · by_cases hqα : q < α
      · simp [h, hpα, hqα, hpq]
      · have hgq : α ≤ g q :=
          hpin F' g Finset.subset_union_right cg q (Finset.mem_union_left P hq) (not_lt.mp hqα)
        simp only [h, hpα, hqα, ↓reduceIte]
        exact hpα.trans_le hgq
    · have hqα : ¬ q < α := fun hlt => hpα (hpq.trans hlt)
      simp only [h, hpα, hqα, ↓reduceIte]
      exact cg.1 p (Finset.mem_union_left P hp) q (Finset.mem_union_left P hq) hpq
  refine ⟨h, ⟨hmono, ?_, ?_⟩, ?_⟩
  · intro p _ hpα
    simp [h, hpα]
  · intro ys m hys
    by_cases htriv : ys.length = m + 1
    · constructor
      · intro hf
        have hsh := fact_shape hf
        exact fact_of_len_eq_succ
          (List.pairwise_map.mpr (hsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hys x hx) y (hys y hy) hxy))
          hsh.2.1 (by simp [htriv])
      · intro hf
        have hsh := fact_shape hf
        have hpw : ys.Pairwise (· < ·) := by
          have hpw' := List.pairwise_map.mp hsh.1
          exact hpw'.imp_of_mem fun {x y} hx hy hhxy => by
            by_contra hle
            rcases (not_lt.mp hle).eq_or_lt with rfl | hlt
            · exact lt_irrefl _ hhxy
            · exact not_lt_of_gt hhxy (hmono y (hys y hy) x (hys x hx) hlt)
        exact fact_of_len_eq_succ hpw hsh.2.1 htriv
    · cases ys with
      | nil => simp
      | cons x xs =>
        have hxF : x ∈ F := hys x (by simp)
        by_cases hxα : x < α
        · constructor
          · intro hf
            have hlen2 : m + 2 ≤ (x :: xs).length := by have := (fact_shape hf).2.2; omega
            have hall : ∀ z ∈ (x :: xs), z < α :=
              hnc (x :: xs) m hf hlen2 (by simpa using hxα)
            have hmap : (x :: xs).map h = x :: xs := by
              conv_rhs => rw [← List.map_id (x :: xs)]
              exact List.map_congr_left fun z hz => by simp [h, hall z hz]
            rwa [hmap]
          · intro hf
            have hlen2 : m + 2 ≤ ((x :: xs).map h).length := by
              have hlen_map := (fact_shape hf).2.2
              rw [List.length_map] at hlen_map ⊢
              omega
            have hall_img : ∀ z' ∈ (x :: xs).map h, z' < α :=
              hnc ((x :: xs).map h) m hf hlen2 (by simp [h, hxα])
            have hall : ∀ z ∈ (x :: xs), z < α := by
              intro z hz
              by_contra hzα
              have hgz : α ≤ g z :=
                hpin F' g Finset.subset_union_right cg z
                  (Finset.mem_union_left P (hys z hz)) (not_lt.mp hzα)
              have hhz : h z < α := hall_img (h z) (List.mem_map_of_mem hz)
              simp only [h, hzα, ↓reduceIte] at hhz
              exact not_lt_of_ge hgz hhz
            have hmap : (x :: xs).map h = x :: xs := by
              conv_rhs => rw [← List.map_id (x :: xs)]
              exact List.map_congr_left fun z hz => by simp [h, hall z hz]
            rwa [hmap] at hf
        · have hxge : α ≤ x := not_lt.mp hxα
          have hcg := cg.2.2 (x :: xs) m (fun z hz => Finset.mem_union_left P (hys z hz))
          constructor
          · intro hf
            have hsh := fact_shape hf
            have hall : ∀ z ∈ (x :: xs), ¬ z < α := by
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact hxα
              · have hxz : x < z := (List.pairwise_cons.mp hsh.1).1 z hmem
                exact not_lt_of_ge (hxge.trans hxz.le)
            have hmap : (x :: xs).map h = (x :: xs).map g := by
              apply List.map_congr_left
              intro z hz
              simp [h, hall z hz]
            rw [hmap]
            exact hcg.mp hf
          · intro hf
            have hsh := fact_shape hf
            have hall : ∀ z ∈ (x :: xs), ¬ z < α := by
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact hxα
              · have hhxz : h x < h z :=
                  (List.pairwise_cons.mp hsh.1).1 (h z) (List.mem_map_of_mem hmem)
                have hxz : x < z := by
                  by_contra hzx
                  rcases (not_lt.mp hzx).eq_or_lt with heq | hlt
                  · rw [heq] at hhxz; exact lt_irrefl _ hhxz
                  · exact not_lt_of_gt hhxz (hmono z (hys z hz) x hxF hlt)
                exact not_lt_of_ge (hxge.trans hxz.le)
            have hmap : (x :: xs).map h = (x :: xs).map g := by
              apply List.map_congr_left
              intro z hz
              simp [h, hall z hz]
            rw [hmap] at hf
            exact hcg.mpr hf
  · intro p hp
    by_cases hpα : p < α
    · simp only [h, hpα, ↓reduceIte]
      exact hpα.trans_le hα
    · simp only [h, hpα, ↓reduceIte]
      exact hglt p (Finset.mem_union_left P hp)

/-- The 7-element pinning block `{ω³, ω³ + 1, …, ω³ + 6}`. -/
noncomputable def omegaCubeBlock : Finset O :=
  (Finset.range 7).image (fun n : ℕ => (ω : O) ^ (3 : O) + (n : O))

private lemma mem_omegaCubeBlock {n : ℕ} (hn : n < 7) :
    (ω : O) ^ (3 : O) + (n : O) ∈ omegaCubeBlock :=
  Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩

/-- Any `Copy 0` of a finite set containing `{ω³, …, ω³ + 6}` must satisfy `ω³ ≤ g (ω³)`
and `ω³ + 6 ≤ g (ω³ + 6)`. -/
theorem omega_cube_le_copy_zero {F : Finset O} {g : O → O}
    (hsub : omegaCubeBlock ⊆ F) (cg : ImageCore.Copy (0 : O) F g) :
    (ω : O) ^ (3 : O) ≤ g ((ω : O) ^ (3 : O)) ∧
    (ω : O) ^ (3 : O) + 6 ≤ g ((ω : O) ^ (3 : O) + 6) := by
  have hmem : ∀ n : ℕ, n < 7 → (ω : O) ^ (3 : O) + (n : O) ∈ F := fun n hn =>
    hsub (mem_omegaCubeBlock hn)
  have hge6 : g ((ω : O) ^ (3 : O)) + ((6 : ℕ) : O) ≤ g ((ω : O) ^ (3 : O) + ((6 : ℕ) : O)) :=
    add_nat_le_of_strictMono_chain 6 fun i j hij hj =>
      cg.1 _ (hmem i (by omega)) _ (hmem j (by omega)) (add_lt_add_right (Nat.cast_lt.mpr hij) _)
  have h0 : (ω : O) ^ (3 : O) ≤ g ((ω : O) ^ (3 : O)) := by
    by_contra hlt
    have hlt' : g ((ω : O) ^ (3 : O)) < (ω : O) ^ (3 : O) := not_le.mp hlt
    have himg : SubtleOmega.Fact ([(ω : O) ^ (3 : O), (ω : O) ^ (3 : O) + 5,
        (ω : O) ^ (3 : O) + 6].map g) 1 :=
      (cg.2.2 _ 1 (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · simpa using hmem 0 (by omega)
        · simpa using hmem 5 (by omega)
        · simpa using hmem 6 (by omega))).mp fact_omega_cube_triple_5
    have hle4 := nontrivial_fact_lt_omega_cube_bound himg (by simp) (by simpa using hlt')
    simp only [List.map_cons, List.map_nil, List.getLast_cons_cons, List.getLast_singleton,
      List.getElem_cons_zero] at hle4
    have h6le4 : g ((ω : O) ^ (3 : O)) + 6 ≤ g ((ω : O) ^ (3 : O)) + 4 :=
      (by simpa using hge6 : g ((ω : O) ^ (3 : O)) + 6 ≤ g ((ω : O) ^ (3 : O) + 6)).trans hle4
    have : (6 : O) ≤ 4 := (add_le_add_iff_left (g ((ω : O) ^ (3 : O)))).mp h6le4
    have : (6 : ℕ) ≤ 4 := Nat.cast_le.mp (by simpa using this)
    omega
  refine ⟨h0, ?_⟩
  have h1 : (ω : O) ^ (3 : O) + 6 ≤ g ((ω : O) ^ (3 : O)) + 6 :=
    add_le_add_left h0 6
  exact h1.trans (by simpa using hge6)

/-- Unconditional ZFC lower bound on `S_I`: `ω³ + 6 < S_I`. -/
theorem omega_cube_add_six_lt_stageOneI : (ω : O) ^ (3 : O) + 6 < stageOneI := by
  have hcov0 : ImageCore.Covers (0 : O) stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.1
  obtain ⟨g, cg, hglt⟩ := hcov0 omegaCubeBlock
  have h6 : (ω : O) ^ (3 : O) + 6 ≤ g ((ω : O) ^ (3 : O) + 6) :=
    (omega_cube_le_copy_zero (Finset.Subset.refl _) cg).2
  exact h6.trans_lt (hglt _ (by simpa using mem_omegaCubeBlock (n := 6) (by omega)))

/-- Unconditional ZFC lower bound `ω³ + 7 ≤ S_I`. -/
theorem omega_cube_add_seven_le_stageOneI : (ω : O) ^ (3 : O) + 7 ≤ stageOneI := by
  have h : Order.succ ((ω : O) ^ (3 : O) + 6) ≤ stageOneI :=
    Order.succ_le_of_lt omega_cube_add_six_lt_stageOneI
  rw [Order.succ_eq_add_one, add_assoc] at h
  simpa [show (6 : O) + 1 = 7 by norm_num] using h

/-- **Main Theorem:** `Covers (ω³ + 7) S_I` holds unconditionally in ZFC. -/
theorem covers_omega_cube_add_seven_stageOneI :
    ImageCore.Covers ((ω : O) ^ (3 : O) + 7) stageOneI := by
  apply covers_stageOneI_of_noCrossing_pinnedBlock
    omega_cube_add_seven_le_stageOneI noCrossing_omega_cube_add_seven omegaCubeBlock
  intro F g hsub cg q hq hqge
  have h6le : (ω : O) ^ (3 : O) + 6 ≤ g ((ω : O) ^ (3 : O) + 6) :=
    (omega_cube_le_copy_zero hsub cg).2
  have h6lt : (ω : O) ^ (3 : O) + 6 < q :=
    (add_lt_add_right (by norm_num : (6 : O) < 7) _).trans_le hqge
  have hglt : g ((ω : O) ^ (3 : O) + 6) < g q :=
    cg.1 _ (hsub (by simpa using mem_omegaCubeBlock (n := 6) (by omega))) q hq h6lt
  have hsucc : Order.succ ((ω : O) ^ (3 : O) + 6) ≤ g q :=
    Order.succ_le_of_lt (h6le.trans_lt hglt)
  rw [Order.succ_eq_add_one, add_assoc] at hsucc
  simpa [show (6 : O) + 1 = 7 by norm_num] using hsucc

/-- Resolves the concrete `q = ω²` open question from `2026-12-18-0523`: `Covers (ω² + 1) S_I`. -/
theorem covers_omega_sq_add_one_stageOneI :
    ImageCore.Covers ((ω : O) ^ (2 : O) + 1) stageOneI := by
  refine ImageCore.Covers.mono_left covers_omega_cube_add_seven_stageOneI ?_
  have h1 : (ω : O) ^ (2 : O) + 1 ≤ (ω : O) ^ (3 : O) := by
    have hlt : (ω : O) ^ (2 : O) < (ω : O) ^ (3 : O) :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (by norm_num)
    have hlim : Order.IsSuccLimit ((ω : O) ^ (3 : O)) := by
      have : (ω : O) ^ (3 : O) = (ω : O) ^ (2 : O) * ω := by
        rw [show (3 : O) = 2 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
      rw [this]
      exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos (2 : O) Ordinal.omega0_pos)
        Ordinal.isSuccLimit_omega0
    have hsucc := hlim.succ_lt hlt
    rw [Order.succ_eq_add_one] at hsucc
    exact hsucc.le
  exact h1.trans (le_self_add)

/-- Also covers `ω² + 5` (past the entire `ω²`-boundary block). -/
theorem covers_omega_sq_add_five_stageOneI :
    ImageCore.Covers ((ω : O) ^ (2 : O) + 5) stageOneI := by
  refine ImageCore.Covers.mono_left covers_omega_cube_add_seven_stageOneI ?_
  have hlt : (ω : O) ^ (2 : O) < (ω : O) ^ (3 : O) :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (by norm_num)
  have hlim : Order.IsSuccLimit ((ω : O) ^ (3 : O)) := by
    have : (ω : O) ^ (3 : O) = (ω : O) ^ (2 : O) * ω := by
      rw [show (3 : O) = 2 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
    rw [this]
    exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos (2 : O) Ordinal.omega0_pos)
      Ordinal.isSuccLimit_omega0
  have hle : (ω : O) ^ (2 : O) + 5 ≤ (ω : O) ^ (3 : O) := by
    have h5 : (ω : O) ^ (2 : O) + 5 < (ω : O) ^ (2 : O) + ω :=
      add_lt_add_right (Ordinal.natCast_lt_omega0 5) _
    have hadd : (ω : O) ^ (2 : O) + ω ≤ (ω : O) ^ (3 : O) := by
      have hsub : (ω : O) ^ (2 : O) + ω ≤ (ω : O) ^ (2 : O) + (ω : O) ^ (2 : O) :=
        add_le_add_right (by
          rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
          exact (mul_one (ω : O)).symm.le.trans (mul_le_mul_right Ordinal.one_lt_omega0.le ω)) _
      have h2 : (ω : O) ^ (2 : O) + (ω : O) ^ (2 : O) = (ω : O) ^ (2 : O) * 2 := by
        rw [Ordinal.mul_two]
      have h3 : (ω : O) ^ (2 : O) * 2 ≤ (ω : O) ^ (2 : O) * ω :=
        mul_le_mul_right (Ordinal.natCast_lt_omega0 2).le _
      have h4 : (ω : O) ^ (2 : O) * ω = (ω : O) ^ (3 : O) := by
        rw [show (3 : O) = 2 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
      exact hsub.trans (h2 ▸ h3.trans_eq h4)
    exact (h5.trans_le hadd).le
  exact hle.trans (le_self_add)

/-- `Covers (ω³) S_I` as an immediate corollary. -/
theorem covers_omega_cube_stageOneI :
    ImageCore.Covers ((ω : O) ^ (3 : O)) stageOneI :=
  ImageCore.Covers.mono_left covers_omega_cube_add_seven_stageOneI (le_self_add)

/-- **Stage-1 Constancy up to `ω³ + 7`:** `ImageCore.next p = S_I` for all `p ≤ ω³ + 7`. -/
theorem next_eq_stageOneI_of_le_omega_cube_add_seven {p : O}
    (hp : p ≤ (ω : O) ^ (3 : O) + 7) :
    ImageCore.next p = stageOneI := by
  have hle_p : p ≤ stageOneI := hp.trans omega_cube_add_seven_le_stageOneI
  have hcp : (Set.Iio p).Countable :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.2.1.mono fun y hy =>
      lt_of_lt_of_le (Set.mem_Iio.mp hy) hle_p
  have h1 : ImageCore.next p ≤ stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal hcp).2.2.2 stageOneI hle_p
      (ImageCore.Covers.mono_left covers_omega_cube_add_seven_stageOneI hp)
  have h2 : stageOneI ≤ ImageCore.next p :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.2.2 (ImageCore.next p)
      zero_le
      (ImageCore.Covers.mono_left (ImageCore.next_spec ImageCore.reg_ordinal hcp).2.1
        zero_le)
  exact le_antisymm h1 h2

/-- **Sharpened Least Failing Successor-Threshold on `I`:** if `S_I < C_I` (i.e. `¬ Covers S_I S_I`),
then there is a threshold `q` with `ω³ + 7 ≤ q < S_I`, `Covers q S_I`, and `¬ Covers (q + 1) S_I`. -/
theorem exists_omega_cube_add_seven_le_failing_threshold_of_not_covers_stageOneI
    (hfail : ¬ ImageCore.Covers stageOneI stageOneI) :
    ∃ q : O, (ω : O) ^ (3 : O) + 7 ≤ q ∧ q < stageOneI ∧
      ImageCore.Covers q stageOneI ∧ ¬ ImageCore.Covers (q + 1) stageOneI := by
  classical
  set s := stageOneI
  let Bad : Set O := {p | ¬ ImageCore.Covers p s}
  have hne : Bad.Nonempty := ⟨s, hfail⟩
  let pstar := wellFounded_lt.min Bad hne
  have hpstar_bad : ¬ ImageCore.Covers pstar s := wellFounded_lt.min_mem Bad hne
  have hpstar_le : pstar ≤ s := not_lt.mp (wellFounded_lt.not_lt_min Bad hfail)
  have hbelow_good : ∀ p < pstar, ImageCore.Covers p s := fun p hp =>
    by_contra fun hbad => wellFounded_lt.not_lt_min Bad hbad hp
  have hnot_lim : ¬ Order.IsSuccLimit pstar := by
    intro hlim
    apply hpstar_bad
    intro F
    let Flo := F.filter (· < pstar)
    have hex : ∃ a < pstar, ∀ p ∈ F, p < pstar → p < a := by
      rcases Flo.eq_empty_or_nonempty with hemp | hneF
      · refine ⟨0, Ordinal.omega0_pos.trans_le (omega0_le_of_isSuccLimit hlim), fun p hp hlt => ?_⟩
        have : p ∈ Flo := Finset.mem_filter.mpr ⟨hp, hlt⟩
        rw [hemp] at this; exact (Finset.notMem_empty p this).elim
      · let m := Flo.max' hneF
        have hm : m < pstar := (Finset.mem_filter.mp (Finset.max'_mem Flo hneF)).2
        have hms : Order.succ m < pstar := hlim.succ_lt hm
        exact ⟨Order.succ m, hms, fun p hp hlt =>
          (Finset.le_max' Flo p (Finset.mem_filter.mpr ⟨hp, hlt⟩)).trans_lt (Order.lt_succ m)⟩
    obtain ⟨a, hap, haF⟩ := hex
    obtain ⟨h, ch, hlt⟩ := hbelow_good a hap F
    exact ⟨h, ⟨ch.1, fun p hp hlt' => ch.2.1 p hp (haF p hp hlt'), ch.2.2⟩, hlt⟩
  have hgt : (ω : O) ^ (3 : O) + 7 < pstar := by
    by_contra hle'
    exact hpstar_bad (ImageCore.Covers.mono_left covers_omega_cube_add_seven_stageOneI (not_lt.mp hle'))
  have hpos : (0 : O) < pstar :=
    ((Ordinal.opow_pos (3 : O) Ordinal.omega0_pos).trans_le (le_self_add)).trans hgt
  have hpred : ∃ q, Order.succ q = pstar := by
    have hnotmin : ¬ IsMin pstar := fun hm => (not_lt_of_ge (hm zero_le)) hpos
    by_contra hnopred
    exact hnot_lim ⟨hnotmin, fun b hb => hnopred ⟨b, hb.succ_eq⟩⟩
  obtain ⟨q, hq_succ⟩ := hpred
  have hq : q + 1 = pstar := by rwa [Order.succ_eq_add_one] at hq_succ
  have hq_lt_pstar : q < pstar := hq ▸ lt_add_one q
  refine ⟨q, ?_, hq_lt_pstar.trans_le hpstar_le, hbelow_good q hq_lt_pstar, hq.symm ▸ hpstar_bad⟩
  have hsucc_le : Order.succ ((ω : O) ^ (3 : O) + 7) ≤ Order.succ q :=
    hq_succ.symm ▸ Order.succ_le_of_lt hgt
  exact Order.succ_le_succ_iff.mp hsucc_le

end StageOneCovers

/-! ### 5. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oFive : ONote := ONote.oadd ONote.zero 5 ONote.zero
private def oSix : ONote := ONote.oadd ONote.zero 6 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqAdd2 : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaCube : ONote := ONote.oadd oThree 1 ONote.zero
private def oOmegaCubeAdd1 : ONote := ONote.oadd oThree 1 oOne
private def oOmegaCubeAdd2 : ONote := ONote.oadd oThree 1 oTwo
private def oOmegaCubeAdd3 : ONote := ONote.oadd oThree 1 oThree
private def oOmegaCubeAdd4 : ONote := ONote.oadd oThree 1 oFour
private def oOmegaCubeAdd5 : ONote := ONote.oadd oThree 1 oFive
private def oOmegaCubeAdd6 : ONote := ONote.oadd oThree 1 oSix

/-- Kernel-verified `R1Calculator` checks corroborating the 3-level parity divergence at `ω³`:
- pure `R₁` endpoints: `endpoint ω = ω + 1`, `endpoint (ω²) = ω² + 2`, `endpoint (ω³) = ω³ + 3`,
- pure `R₁` intervals at `ω³`: `+1, +2, +3` are `true`; `+4, +5, +6` are `false`,
- whereas `SubtleOmega.Fact` (`l = 1`) at `ω³` holds on `+1, +3, +5` (`[ω³, ω³+2k+1, ω³+2k+2]`
  for `k = 0, 1, 2`) and fails on `+2, +4` and all `b ≥ ω³ + 6`. -/
theorem r1check_omega_cube_parity_divergence :
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaSq = oOmegaSqAdd2 ∧
    endpoint oOmegaCube = oOmegaCubeAdd3 ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubeAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubeAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubeAdd3, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubeAdd4, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubeAdd5, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubeAdd6, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers

#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.nontrivial_fact_lt_omega_cube_bound
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.noCrossing_omega_cube
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.fact_omega_cube_triple_1
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.fact_omega_cube_triple_3
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.fact_omega_cube_triple_5
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.not_fact_omega_cube_triple_2
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.not_fact_omega_cube_triple_4
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.fact_omega_cube_head_le_add_six
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.not_fact_omega_cube_ge_six
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.noCrossing_omega_cube_add_seven
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.covers_stageOneI_of_noCrossing_pinnedBlock
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.omega_cube_le_copy_zero
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.omega_cube_add_six_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.omega_cube_add_seven_le_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.covers_omega_cube_add_seven_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.covers_omega_sq_add_one_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.covers_omega_sq_add_five_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.covers_omega_cube_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.next_eq_stageOneI_of_le_omega_cube_add_seven
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.exists_omega_cube_add_seven_le_failing_threshold_of_not_covers_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaCubeCovers.r1check_omega_cube_parity_divergence

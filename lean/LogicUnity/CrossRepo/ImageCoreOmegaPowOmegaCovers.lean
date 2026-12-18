import LogicUnity.CrossRepo.ImageCoreStages
import R1Calculator.Correctness

/-! # `ImageCore` (`I`-Side) — Uniform `ω^n` Classification, `Covers (ω^ω) S_I`, and the Infinite Parity Ladder at `ω^ω`

Addresses `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side)
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses), resolving Claim 14
of `2026-12-18-0916-imagecore-omega-cube-covers.md` uniformly for all `n : ℕ` and extending
the analysis to `ω^ω`:

1. **Uniform block induction (`blockSpec_all`)**:
   For every `n : ℕ` and every `base : Ordinal.{0}` satisfying `BoundedAt base`, setting
   `a := base + ω ^ ((n + 1 : ℕ) : O)`:
   - every nontrivial `Fact zs l` starting in `(base, a)` satisfies `zs.getLast ≤ zs[0] + 2 * n`;
   - `NoCrossing a` holds;
   - for every `k ≤ n`, every `r > 0`, and every strictly increasing `ys` of length `r + 2` with
     `ys[0] = a`, `ys[r] = a + (2 * k + 1)`, and `ys.getLast = a + (2 * k + 2)`,
     `SubtleOmega.Fact ys r` holds;
   - every nontrivial `Fact zs l` starting at `a` satisfies `zs.getLast ≤ a + 2 * (n + 1)`, and
     moreover has `zs.length = l + 2`, `zs[l] = a + (2 * k + 1)`, `zs.getLast = a + (2 * k + 2)`
     for some `k ≤ n`.

2. **Uniform `ω^n` classification and stage-1 coverage for all `n ≥ 1`**:
   - `nontrivial_fact_lt_omega_pow_bound`, `noCrossing_omega_pow`,
   - `fact_omega_pow_triple_odd`, `not_fact_omega_pow_triple_even`, `fact_omega_pow_head_classify`,
   - `noCrossing_omega_pow_add`, `omega_pow_le_copy_zero`, `omega_pow_add_lt_stageOneI`,
   - `covers_omega_pow_add_stageOneI`.

3. **Limit transition to `ω^ω`**:
   - `noCrossing_omega_pow_omega`: `NoCrossing (ω ^ ω)`.
   - `omega_pow_omega_le_stageOneI`: `ω ^ ω ≤ S_I`.
   - `covers_omega_pow_omega_stageOneI`: `ImageCore.Covers (ω ^ ω) S_I`.
   - `next_eq_stageOneI_of_le_omega_pow_omega`: `∀ p ≤ ω ^ ω, ImageCore.next p = S_I`.
   - `exists_omega_pow_omega_le_failing_threshold_of_not_covers_stageOneI`: if `S_I < C_I`,
     the least failing successor threshold `q` satisfies `ω ^ ω ≤ q < S_I`.

4. **Infinite 2-spaced parity ladder at `ω^ω`**:
   - `fact_omega_pow_omega_valid` and `fact_omega_pow_omega_triple_odd`: for EVERY `k : ℕ`,
     `Fact [ω^ω, ω^ω + 2*k + 1, ω^ω + 2*k + 2] 1` holds.
   - `not_fact_omega_pow_omega_triple_even`: for EVERY `k : ℕ`,
     `¬ Fact [ω^ω, ω^ω + 2*k + 2, ω^ω + 2*k + 3] 1`.
   - `fact_omega_pow_omega_lt_add_omega_classify`: complete classification of all nontrivial
     `Fact`s starting at `ω^ω` with last element `< ω^ω + ω`.

5. **`R1Calculator` kernel checks (`by decide`)** at `ω⁴` and `ω^ω`.
-/

namespace LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers

open Ordinal Order
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

/-! ### 1. Basic `SubtleOmega.Fact` helpers, `NoCrossing`, and crossing-pin kill law -/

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

/-- In any nontrivial `Fact zs l` (`l + 2 ≤ zs.length`), `zs[0]` is a limit ordinal. -/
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
  have hnotmin : ¬ IsMin (zs[0]'h0_lt) := fun hmin => (not_lt_of_ge (hmin zero_le)) hpos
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

private theorem add_nat_lt_of_isSuccLimit {a x : O} (hlim : Order.IsSuccLimit a) (hx : x < a) :
    ∀ n : ℕ, x + (n : O) < a
  | 0 => by simpa using hx
  | n + 1 => by
    have ih := add_nat_lt_of_isSuccLimit hlim hx n
    have h1 : x + ((n + 1 : ℕ) : O) = Order.succ (x + (n : O)) := by
      rw [Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
    rw [h1]
    exact hlim.succ_lt ih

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

/-- No nontrivial `SubtleOmega.Fact` crosses `α`. -/
def NoCrossing (α : O) : Prop :=
  ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
    zs[0]'(by omega) < α → ∀ z ∈ zs, z < α

/-- Every nontrivial `Fact` starting `≤ p` has last element `< p + ω`. -/
def BoundedAt (p : O) : Prop :=
  ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
    zs[0]'(by omega) ≤ p → zs.getLast (by intro h; simp [h] at hlen) < p + ω

theorem boundedAt_zero : BoundedAt (0 : O) := by
  intro zs l hf hlen h0
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  exact absurd ((omega0_le_of_isSuccLimit hlim).trans h0) (not_le_of_gt Ordinal.omega0_pos)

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

/-- **General exact classification below `a + (2 * k + 2)`:**
If `NoCrossing a` and every odd-offset triple `[a, a + 2j + 1, a + 2j + 2]` (`j < k`) is a `Fact`,
then any nontrivial `Fact ts m` with `ts[0] = a` and `ts.getLast < a + (2 * k + 2)` has
`∃ j < k, ts.length = m + 2 ∧ ts[m] = a + (2 * j + 1) ∧ ts.getLast = a + (2 * j + 2)`. -/
theorem classify_at_head_lt {a : O} {k : ℕ}
    (hnc : NoCrossing a)
    (htriples : ∀ j : ℕ, j < k →
      SubtleOmega.Fact [a, a + ((2 * j + 1 : ℕ) : O), a + ((2 * j + 2 : ℕ) : O)] 1)
    {ts : List O} {m : ℕ} (htf : SubtleOmega.Fact ts m) (htlen : m + 2 ≤ ts.length)
    (ht0 : ts[0]'(by omega) = a)
    (htlast_lt : ts.getLast (by intro h; simp [h] at htlen) < a + ((2 * k + 2 : ℕ) : O)) :
    ∃ j : ℕ, j < k ∧ ts.length = m + 2 ∧
      ts[m]'(by omega) = a + ((2 * j + 1 : ℕ) : O) ∧
      ts.getLast (by intro h; simp [h] at htlen) = a + ((2 * j + 2 : ℕ) : O) := by
  have hsht := fact_shape htf
  have htne : ts ≠ [] := by intro h; simp [h] at htlen
  have ha_le_last : a ≤ ts.getLast htne := by
    rw [← ht0, List.getLast_eq_getElem htne]
    exact (List.pairwise_iff_getElem.mp hsht.1 0 (ts.length - 1) (by omega) (by omega) (by omega)).le
  have hsub_lt : ts.getLast htne - a < ((2 * k + 2 : ℕ) : O) := by
    have hadd := Ordinal.add_sub_cancel_of_le ha_le_last
    rw [← hadd] at htlast_lt
    exact (add_lt_add_iff_left a).mp htlast_lt
  obtain ⟨d, hd⟩ := Ordinal.lt_omega0.mp (hsub_lt.trans (Ordinal.natCast_lt_omega0 (2 * k + 2)))
  have hd_lt : d < 2 * k + 2 := Nat.cast_lt.mp (hd ▸ hsub_lt)
  have hlast_eq : ts.getLast htne = a + (d : O) := by
    rw [← hd, Ordinal.add_sub_cancel_of_le ha_le_last]
  have hd_ge2 : 2 ≤ d := by
    have hlen_le := length_le_of_pairwise_head_last hsht.1 htne ht0.ge hlast_eq.le
    have := hsht.2.1
    omega
  have hd_even : d % 2 = 0 := by
    by_contra hodd
    have hd_mod1 : d % 2 = 1 := by omega
    let j := (d - 1) / 2
    have hdj : d = 2 * j + 1 := by omega
    have hj_pos : 1 ≤ j := by omega
    have hj1_lt : j - 1 < k := by omega
    have htr := htriples (j - 1) hj1_lt
    have hlast_tr : ([a, a + ((2 * (j - 1) + 1 : ℕ) : O), a + ((2 * (j - 1) + 2 : ℕ) : O)] : List O).getLast (by simp) <
        ts.getLast htne := by
      simp only [List.getLast_cons_cons, List.getLast_singleton, hlast_eq]
      exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) a
    have hpin_gt := lt_pin_of_noCrossing_fact hnc htf htlen ht0 htr (by simp) rfl hlast_tr
    simp only [List.getLast_cons_cons, List.getLast_singleton] at hpin_gt
    have hpin_ge : a + (d : O) ≤ ts[m]'(by omega) := by
      have hsucc := Order.succ_le_of_lt hpin_gt
      rw [Order.succ_eq_add_one, add_assoc] at hsucc
      have heq : ((2 * (j - 1) + 2 : ℕ) : O) + 1 = (d : O) := by
        exact_mod_cast (show 2 * (j - 1) + 2 + 1 = d by omega)
      rwa [heq] at hsucc
    have hpin_lt_last : ts[m]'(by omega) < ts.getLast htne := by
      rw [List.getLast_eq_getElem htne]
      exact List.pairwise_iff_getElem.mp hsht.1 m (ts.length - 1) (by omega) (by omega) (by omega)
    exact not_lt_of_ge (hlast_eq ▸ hpin_ge) hpin_lt_last
  obtain ⟨j, hdj⟩ : ∃ j : ℕ, d = 2 * j + 2 := ⟨(d - 2) / 2, by omega⟩
  have hj_lt : j < k := by omega
  have hlast_j : ts.getLast htne = a + ((2 * j + 2 : ℕ) : O) := by rw [hlast_eq, hdj]
  have hpin_ge : a + ((2 * j + 1 : ℕ) : O) ≤ ts[m]'(by omega) := by
    cases j with
    | zero =>
      have htr := eq_triple_of_head_last_le_two hsht.1 (by have := hsht.2.1; omega) ht0
        (by simpa using hlast_j.le)
      have hlen3 : ts.length = 3 := by rw [htr]; rfl
      have hm1 : m = 1 := by have := hsht.2.1; omega
      subst hm1
      have : ts[1]'(by omega) = a + 1 := by
        have : ts[1]? = some (a + 1) := by rw [htr]; rfl
        rw [List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      simpa using this.ge
    | succ j' =>
      have htr := htriples j' (by omega)
      have hlast_tr : ([a, a + ((2 * j' + 1 : ℕ) : O), a + ((2 * j' + 2 : ℕ) : O)] : List O).getLast (by simp) <
          ts.getLast htne := by
        simp only [List.getLast_cons_cons, List.getLast_singleton, hlast_j]
        exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) a
      have hpin_gt := lt_pin_of_noCrossing_fact hnc htf htlen ht0 htr (by simp) rfl hlast_tr
      simp only [List.getLast_cons_cons, List.getLast_singleton] at hpin_gt
      have hsucc := Order.succ_le_of_lt hpin_gt
      rw [Order.succ_eq_add_one, add_assoc] at hsucc
      have heq : ((2 * j' + 2 : ℕ) : O) + 1 = ((2 * (j' + 1) + 1 : ℕ) : O) := by
        exact_mod_cast (show 2 * j' + 2 + 1 = 2 * (j' + 1) + 1 by omega)
      rwa [heq] at hsucc
  refine ⟨j, hj_lt, ?_, ?_, hlast_j⟩
  · have hmp1_lt : m + 1 < ts.length := by omega
    have hmp1_ge : a + ((2 * j + 2 : ℕ) : O) ≤ ts[m + 1]'hmp1_lt := by
      have hlt : ts[m]'(by omega) < ts[m + 1]'hmp1_lt :=
        List.pairwise_iff_getElem.mp hsht.1 m (m + 1) (by omega) hmp1_lt (Nat.lt_succ_self m)
      have hsucc := Order.succ_le_of_lt (hpin_ge.trans_lt hlt)
      rw [Order.succ_eq_add_one, add_assoc] at hsucc
      have heq : ((2 * j + 1 : ℕ) : O) + 1 = ((2 * j + 2 : ℕ) : O) := by
        exact_mod_cast (show 2 * j + 1 + 1 = 2 * j + 2 by omega)
      rwa [heq] at hsucc
    by_contra hne_len
    have hlt_last : m + 1 < ts.length - 1 := by omega
    have hgt_last : a + ((2 * j + 2 : ℕ) : O) < ts.getLast htne := by
      rw [List.getLast_eq_getElem htne]
      exact hmp1_ge.trans_lt (List.pairwise_iff_getElem.mp hsht.1 (m + 1) (ts.length - 1) hmp1_lt (by omega) hlt_last)
    exact lt_irrefl _ (hlast_j ▸ hgt_last)
  · have hpin_lt_last : ts[m]'(by omega) < a + ((2 * j + 2 : ℕ) : O) := by
      rw [← hlast_j, List.getLast_eq_getElem htne]
      exact List.pairwise_iff_getElem.mp hsht.1 m (ts.length - 1) (by omega) (by omega) (by omega)
    have hpin_le : ts[m]'(by omega) ≤ a + ((2 * j + 1 : ℕ) : O) := by
      have : ts[m]'(by omega) < Order.succ (a + ((2 * j + 1 : ℕ) : O)) := by
        rw [Order.succ_eq_add_one, add_assoc,
          show ((2 * j + 1 : ℕ) : O) + 1 = ((2 * j + 2 : ℕ) : O) by
            exact_mod_cast (show 2 * j + 1 + 1 = 2 * j + 2 by omega)]
        exact hpin_lt_last
      exact Order.lt_succ_iff.mp this
    exact le_antisymm hpin_le hpin_ge

private lemma add_nat_pos_lt (a : O) {m : ℕ} (hm : 0 < m) : a < a + (m : O) := by
  simpa using add_lt_add_right (Nat.cast_lt.mpr hm) a

private lemma pairwise_triple_lt {a b c : O} (h1 : a < b) (h2 : b < c) :
    ([a, b, c] : List O).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · rw [List.mem_singleton.mp hx]; exact h1.trans h2
  · intro x hx
    rw [List.mem_singleton.mp hx]; exact h2

end BasicFact

/-! ### 2. Uniform block induction `BlockSpec n` for all `n : ℕ` -/

section UniformBlocks

/-- Uniform inductive specification for `a := base + ω ^ (n + 1)` above any `base` with `BoundedAt base`. -/
structure BlockSpec (n : ℕ) : Prop where
  interior : ∀ {base : O}, BoundedAt base →
    ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
      base < zs[0]'(by omega) → zs[0]'(by omega) < base + (ω : O) ^ ((n + 1 : ℕ) : O) →
      zs.getLast (by intro h; simp [h] at hlen) ≤ zs[0]'(by omega) + ((2 * n : ℕ) : O)
  valid_fact : ∀ {base : O}, BoundedAt base →
    ∀ {k : ℕ}, k ≤ n → ∀ {r : ℕ} {ys : List O},
      ys.Pairwise (· < ·) → 0 < r → (hlen : ys.length = r + 2) →
      ys[0]'(by omega) = base + (ω : O) ^ ((n + 1 : ℕ) : O) →
      ys[r]'(by omega) = base + (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * k + 1 : ℕ) : O) →
      ys.getLast (by intro h; simp [h] at hlen) = base + (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * k + 2 : ℕ) : O) →
      SubtleOmega.Fact ys r
  head_bound : ∀ {base : O}, BoundedAt base →
    ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
      zs[0]'(by omega) = base + (ω : O) ^ ((n + 1 : ℕ) : O) →
      zs.getLast (by intro h; simp [h] at hlen) ≤
        base + (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * (n + 1) : ℕ) : O)

private theorem omega_pow_succ_eq (n : ℕ) :
    (ω : O) ^ ((n + 1 : ℕ) : O) = (ω : O) ^ (n : O) * ω := by
  rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]

private theorem omega_le_omega_pow_succ (n : ℕ) :
    (ω : O) ≤ (ω : O) ^ ((n + 1 : ℕ) : O) := by
  calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
    _ ≤ (ω : O) ^ ((n + 1 : ℕ) : O) :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (by
          rw [← Nat.cast_one]; exact Nat.cast_le.mpr (by omega))

private theorem isSuccLimit_omega_pow_succ (n : ℕ) :
    Order.IsSuccLimit ((ω : O) ^ ((n + 1 : ℕ) : O)) := by
  rw [omega_pow_succ_eq]
  exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos (n : O) Ordinal.omega0_pos)
    Ordinal.isSuccLimit_omega0

private theorem isSuccLimit_add_omega_pow_succ (base : O) (n : ℕ) :
    Order.IsSuccLimit (base + (ω : O) ^ ((n + 1 : ℕ) : O)) :=
  Ordinal.isSuccLimit_add base (isSuccLimit_omega_pow_succ n)

private theorem noCrossing_of_boundedAt_interior {base : O} {n : ℕ} (hb : BoundedAt base)
    (hint : ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
      base < zs[0]'(by omega) → zs[0]'(by omega) < base + (ω : O) ^ ((n + 1 : ℕ) : O) →
      zs.getLast (by intro h; simp [h] at hlen) ≤ zs[0]'(by omega) + ((2 * n : ℕ) : O)) :
    NoCrossing (base + (ω : O) ^ ((n + 1 : ℕ) : O)) := by
  intro zs l hf hlen h0 z hz
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hlast_lt : zs.getLast hne < base + (ω : O) ^ ((n + 1 : ℕ) : O) := by
    by_cases hle : zs[0]'(by omega) ≤ base
    · exact (hb zs l hf hlen hle).trans_le (add_le_add_right (omega_le_omega_pow_succ n) base)
    · have hle2n := hint zs l hf hlen (not_le.mp hle) h0
      exact hle2n.trans_lt (add_nat_lt_of_isSuccLimit (isSuccLimit_add_omega_pow_succ base n) h0 (2 * n))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hle : zs[i] ≤ zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hsh.1 i (zs.length - 1) hi (by omega) hlt).le
  exact hle.trans_lt hlast_lt

private theorem exists_mul_above_finset_lt_add_omega_pow (base : O) (n : ℕ) (F : Finset O) :
    ∃ K : ℕ, ∀ x ∈ F, x < base + (ω : O) ^ ((n + 1 : ℕ) : O) →
      x < base + (ω : O) ^ (n : O) * ((K + 1 : ℕ) : O) := by
  classical
  have hwn_pos : (0 : O) < (ω : O) ^ (n : O) := Ordinal.opow_pos (n : O) Ordinal.omega0_pos
  have hwn_ne : (ω : O) ^ (n : O) ≠ 0 := hwn_pos.ne'
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s _ ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases hx : x < base + (ω : O) ^ ((n + 1 : ℕ) : O)
    · by_cases hxb : x < base
      · refine ⟨K, fun y hy hlt => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxb.trans_le le_self_add
        · exact hK y hy' hlt
      · have hge : base ≤ x := not_lt.mp hxb
        have hsub_lt : x - base < (ω : O) ^ ((n + 1 : ℕ) : O) := by
          have hadd := Ordinal.add_sub_cancel_of_le hge
          rw [← hadd] at hx
          exact (add_lt_add_iff_left base).mp hx
        have hdiv : (x - base) / ((ω : O) ^ (n : O)) < ω := by
          rw [← Ordinal.lt_mul_iff_div_lt hwn_ne, ← omega_pow_succ_eq]
          exact hsub_lt
        obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv
        have hmod : (x - base) % ((ω : O) ^ (n : O)) < (ω : O) ^ (n : O) :=
          Ordinal.mod_lt _ hwn_ne
        have hx_lt : x < base + (ω : O) ^ (n : O) * ((m + 1 : ℕ) : O) := by
          have h1 := Ordinal.div_add_mod (x - base) ((ω : O) ^ (n : O))
          rw [hm] at h1
          have hsub_lt' : x - base < (ω : O) ^ (n : O) * ((m + 1 : ℕ) : O) :=
            calc x - base = (ω : O) ^ (n : O) * (m : O) + (x - base) % ((ω : O) ^ (n : O)) := h1.symm
              _ < (ω : O) ^ (n : O) * (m : O) + (ω : O) ^ (n : O) := add_lt_add_right hmod _
              _ = (ω : O) ^ (n : O) * ((m + 1 : ℕ) : O) := by
                  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          rw [← Ordinal.add_sub_cancel_of_le hge]
          exact add_lt_add_right hsub_lt' base
        refine ⟨max K m, fun y hy hlt => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hx_lt.trans_le (add_le_add_right
            (mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_right K m) 1)) _) base)
        · exact (hK y hy' hlt).trans_le (add_le_add_right
            (mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left K m) 1)) _) base)
    · refine ⟨K, fun y hy hlt => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd hlt hx
      · exact hK y hy' hlt

private theorem mul_succ_add_nat_lt_add_omega_pow_succ (base : O) (n K m : ℕ) :
    base + (ω : O) ^ ((n + 1 : ℕ) : O) * ((K + 1 : ℕ) : O) + (m : O) <
      base + (ω : O) ^ ((n + 2 : ℕ) : O) := by
  have hwn_pos : (0 : O) < (ω : O) ^ ((n + 1 : ℕ) : O) :=
    Ordinal.opow_pos ((n + 1 : ℕ) : O) Ordinal.omega0_pos
  have hm_lt : (m : O) < (ω : O) ^ ((n + 1 : ℕ) : O) :=
    (Ordinal.natCast_lt_omega0 m).trans_le (omega_le_omega_pow_succ n)
  rw [add_assoc, omega_pow_succ_eq (n + 1)]
  apply add_lt_add_right
  calc (ω : O) ^ ((n + 1 : ℕ) : O) * ((K + 1 : ℕ) : O) + (m : O)
      < (ω : O) ^ ((n + 1 : ℕ) : O) * ((K + 1 : ℕ) : O) + (ω : O) ^ ((n + 1 : ℕ) : O) :=
        add_lt_add_right hm_lt _
    _ = (ω : O) ^ ((n + 1 : ℕ) : O) * ((K + 2 : ℕ) : O) := by
        rw [show ((K + 2 : ℕ) : O) = ((K + 1 : ℕ) : O) + 1 by
          exact_mod_cast (show K + 2 = (K + 1) + 1 by omega), mul_add, mul_one]
    _ < (ω : O) ^ ((n + 1 : ℕ) : O) * ω :=
        (Ordinal.isNormal_mul_right hwn_pos).strictMono (Ordinal.natCast_lt_omega0 (K + 2))

/-- Uniform boundary upper bound from `interior` + the top odd triple `[a, a + 2n + 1, a + 2n + 2]`. -/
private theorem head_bound_of_interior_and_triple {base : O} {n : ℕ}
    (hint : ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
      base < zs[0]'(by omega) → zs[0]'(by omega) < base + (ω : O) ^ ((n + 1 : ℕ) : O) →
      zs.getLast (by intro h; simp [h] at hlen) ≤ zs[0]'(by omega) + ((2 * n : ℕ) : O))
    (htop : SubtleOmega.Fact
      [base + (ω : O) ^ ((n + 1 : ℕ) : O),
       base + (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * n + 1 : ℕ) : O),
       base + (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * n + 2 : ℕ) : O)] 1)
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = base + (ω : O) ^ ((n + 1 : ℕ) : O)) :
    zs.getLast (by intro h; simp [h] at hlen) ≤
      base + (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * (n + 1) : ℕ) : O) := by
  classical
  let a : O := base + (ω : O) ^ ((n + 1 : ℕ) : O)
  by_contra hgt
  have hgt' : a + ((2 * n + 2 : ℕ) : O) < zs.getLast (by intro h; simp [h] at hlen) := by
    have := not_le.mp hgt
    simpa [a, show 2 * (n + 1) = 2 * n + 2 by omega] using this
  have hsh := fact_shape hf
  have hzne : zs ≠ [] := by intro h; simp [h] at hlen
  let c := zs.getLast hzne
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hzne
  have hrefl := (fact_unfold hc hf).1.2.1
  let block : Finset O := (Finset.range (2 * n + 3)).image (fun j : ℕ => a + (j : O))
  let F : Finset O := insert base (insert (zs[l]'(by omega)) block)
  have h0a : zs[0]'(by omega) = a := h0
  have hbase_lt_a : base < a := by
    simp [a]
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, block, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with rfl | rfl | ⟨j, hj, rfl⟩
    · exact hbase_lt_a.trans (le_self_add.trans_lt hgt')
    · rw [show c = zs[zs.length - 1]'(by omega) from List.getLast_eq_getElem hzne]
      exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
    · exact (add_le_add_right (Nat.cast_le.mpr (by omega)) a).trans_lt hgt'
  obtain ⟨h, hmono, hfix, hpin, hpres⟩ := hrefl F hlow
  have hbase_lt_all : ∀ z ∈ zs.dropLast, base < z := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact h0a ▸ hbase_lt_a
    · exact (h0a ▸ hbase_lt_a).trans
        (List.pairwise_iff_getElem.mp hsh.1 0 j (by omega) (by simp at hj; omega) hjpos)
  have hbase_fix : h base = base := hfix base (by simp [F]) hbase_lt_all
  have hdrop0 : zs.dropLast[0]? = some a := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0a]
  have hdropl : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
  have hzl_map : h (zs[l]'(by omega)) = a :=
    hpin 0 a (zs[l]'(by omega)) hdrop0 hdropl (by simp [F])
  have hmem_j : ∀ j : ℕ, j ≤ 2 * n + 2 → a + (j : O) ∈ F := fun j hj => by
    simp only [F, block, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
  have ha_mem : a ∈ F := by simpa using hmem_j 0 (by omega)
  have ha_lt_zl : a < zs[l]'(by omega) := by
    rw [← h0a]
    exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have hbase_lt_ha : base < h a := by
    rw [← hbase_fix]
    exact hmono base (by simp [F]) a ha_mem hbase_lt_a
  have hha_lt_a : h a < a := by
    have hlt := hmono a ha_mem (zs[l]'(by omega)) (by simp [F]) ha_lt_zl
    rwa [hzl_map] at hlt
  have htop_below : BelowR SubtleOmega.Fact c
      [a, a + ((2 * n + 1 : ℕ) : O), a + ((2 * n + 2 : ℕ) : O)] 1 :=
    ⟨htop, fun d hd => by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hd
      cases hd; exact hgt'⟩
  have htop_sub : ∀ y ∈ ([a, a + ((2 * n + 1 : ℕ) : O), a + ((2 * n + 2 : ℕ) : O)] : List O), y ∈ F := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha_mem
    · exact hmem_j (2 * n + 1) (by omega)
    · exact hmem_j (2 * n + 2) (by omega)
  have himg : SubtleOmega.Fact
      ([a, a + ((2 * n + 1 : ℕ) : O), a + ((2 * n + 2 : ℕ) : O)].map h) 1 :=
    (hpres _ 1 htop_below htop_sub).1
  have hle_2n := hint _ 1 himg (by simp) (by simpa using hbase_lt_ha) (by simpa [a] using hha_lt_a)
  simp only [List.map_cons, List.map_nil, List.getLast_cons_cons, List.getLast_singleton,
    List.getElem_cons_zero] at hle_2n
  have hge_2n2 : h a + ((2 * n + 2 : ℕ) : O) ≤ h (a + ((2 * n + 2 : ℕ) : O)) :=
    add_nat_le_of_strictMono_chain (2 * n + 2) fun i j hij hj =>
      hmono _ (hmem_j i (by omega)) _ (hmem_j j (by omega))
        (add_lt_add_right (Nat.cast_lt.mpr hij) a)
  have hcontra : h a + ((2 * n + 2 : ℕ) : O) ≤ h a + ((2 * n : ℕ) : O) := hge_2n2.trans hle_2n
  have hnat : (2 * n + 2 : ℕ) ≤ 2 * n := Nat.cast_le.mp ((add_le_add_iff_left (h a)).mp hcontra)
  omega

/-- Base case `BlockSpec 0` (`base + ω`). -/
theorem blockSpec_zero : BlockSpec 0 := by
  have hint : ∀ {base : O}, BoundedAt base →
      ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
        base < zs[0]'(by omega) → zs[0]'(by omega) < base + (ω : O) ^ ((1 : ℕ) : O) →
        zs.getLast (by intro h; simp [h] at hlen) ≤ zs[0]'(by omega) + ((0 : ℕ) : O) := by
    intro base _ zs l hf hlen hgt hlt
    have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
    have hlt' : zs[0]'(by omega) < base + ω := by simpa using hlt
    exact absurd hlim (no_isSuccLimit_between_add_omega base hgt hlt')
  have hvalid : ∀ {base : O}, BoundedAt base →
      ∀ {k : ℕ}, k ≤ 0 → ∀ {r : ℕ} {ys : List O},
        ys.Pairwise (· < ·) → 0 < r → (hlen : ys.length = r + 2) →
        ys[0]'(by omega) = base + (ω : O) ^ ((1 : ℕ) : O) →
        ys[r]'(by omega) = base + (ω : O) ^ ((1 : ℕ) : O) + ((2 * k + 1 : ℕ) : O) →
        ys.getLast (by intro h; simp [h] at hlen) = base + (ω : O) ^ ((1 : ℕ) : O) + ((2 * k + 2 : ℕ) : O) →
        SubtleOmega.Fact ys r := by
    classical
    intro base hb k hk r ys hpw hr hlen h0 hpin_eq hlast_eq
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    let a : O := base + (ω : O) ^ ((1 : ℕ) : O)
    have h0a : ys[0]'(by omega) = a := h0
    have hnc : NoCrossing a := noCrossing_of_boundedAt_interior hb (hint hb)
    have hne : ys ≠ [] := by intro h; simp [h] at hlen
    have hc : ys.getLast? = some (a + 2) := by
      rw [List.getLast?_eq_some_getLast hne]
      simpa [a] using hlast_eq
    refine fact_of_basic hc ⟨⟨hpw, hr, by omega⟩, ?_, ?_⟩ ?_
    · intro F hlow
      obtain ⟨K, hK⟩ := exists_mul_above_finset_lt_add_omega_pow base 0 F
      let wK : O := base + ((K + 1 : ℕ) : O)
      have hwK_lt : wK < a := by
        simpa [a, wK] using add_lt_add_right (Ordinal.natCast_lt_omega0 (K + 1)) base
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
                rw [Order.succ_eq_add_one, add_assoc a, show (1 : O) + 1 = 2 by norm_num]
                exact hlow x hx
              exact Order.lt_succ_iff.mp this
            exact le_antisymm hle1 hge1
      have hlt01 : a < a + 1 := Order.lt_succ a
      have hlt12 : a + 1 < a + 2 := add_lt_add_right (by norm_num) a
      have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
        intro x hx y hy hxy
        rcases hF_cases x hx with hx1 | rfl | rfl <;> rcases hF_cases y hy with hy1 | rfl | rfl
        · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
        · simp only [h, if_pos hx1, if_neg (lt_irrefl _)]
          simpa [wK] using hK x hx hx1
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
        have hxa : x < a := hlt_all a (by
          rw [← h0a]
          exact List.mem_of_getElem? (i := 0) (by
            rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]))
        simp only [h, if_pos hxa]
      · intro i u v hu hv _
        have hvi := (List.getElem?_eq_some_iff.mp hv).1
        rw [List.length_dropLast, hlen] at hvi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [Nat.zero_add] at hu hv
        rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0] at hu
        rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hpin_eq] at hv
        cases hu; cases hv
        change h (a + ((1 : ℕ) : O)) = a
        simp only [Nat.cast_one, h, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']
      · intro ts m ⟨htf, htlast⟩ hsub
        have htsh := fact_shape htf
        have htne : ts ≠ [] := by intro he; have := htsh.2.2; simp [he] at this
        have hlt_c : ∀ y ∈ ts, h y < a + 2 := by
          intro y hy
          rcases hF_cases y (hsub y hy) with hy1 | rfl | rfl
          · simp only [h, if_pos hy1]; exact hy1.trans (hlt01.trans hlt12)
          · simp only [h, if_neg (lt_irrefl _)]; exact hwK_lt.trans (hlt01.trans hlt12)
          · simp only [h, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']; exact hlt01.trans hlt12
        by_cases htlen : ts.length = m + 1
        · refine ⟨fact_of_len_eq_succ ?_ htsh.2.1 (by simp [htlen]), ?_⟩
          · exact List.pairwise_map.mpr
              (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
          · intro d hd
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
            exact hlt_c y hy
        · have htlen2 : m + 2 ≤ ts.length := by have := htsh.2.2; omega
          have ht0_lt : ts[0]'(by omega) < a := by
            rcases hF_cases _ (hsub _ (List.getElem_mem _)) with h1 | heq | heq
            · exact h1
            · have hlast_lt : ts.getLast htne < a + 2 := htlast _ (List.getLast?_eq_some_getLast htne)
              have hlen_le := length_le_of_pairwise_head_last htsh.1 htne heq.ge
                (show ts.getLast htne ≤ a + ((1 : ℕ) : O) by
                  have : ts.getLast htne < Order.succ (a + 1) := by
                    rw [Order.succ_eq_add_one, add_assoc a, show (1 : O) + 1 = 2 by norm_num]
                    exact hlast_lt
                  simpa using Order.lt_succ_iff.mp this)
              have := htsh.2.1; omega
            · have hlim := fact_head_isSuccLimit_of_nontrivial htf htlen2
              rw [heq] at hlim
              exact absurd (Order.covBy_succ a)
                (by rw [Order.succ_eq_add_one]; exact fun hc' => hlim.2 _ hc')
          have hall_lt : ∀ y ∈ ts, y < a := hnc ts m htf htlen2 ht0_lt
          have hmap_eq : ts.map h = ts := by
            conv_rhs => rw [← List.map_id ts]
            exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
          rw [hmap_eq]; exact ⟨htf, htlast⟩
    · intro h3 h6; omega
    · rintro ⟨h1, h2⟩; omega
  refine ⟨hint, hvalid, ?_⟩
  intro base hb zs l hf hlen h0
  have htr : SubtleOmega.Fact
      [base + (ω : O) ^ ((1 : ℕ) : O),
       base + (ω : O) ^ ((1 : ℕ) : O) + ((1 : ℕ) : O),
       base + (ω : O) ^ ((1 : ℕ) : O) + ((2 : ℕ) : O)] 1 :=
    hvalid hb (le_refl 0) (by
      have h1 : base + (ω : O) ^ ((1 : ℕ) : O) < base + (ω : O) ^ ((1 : ℕ) : O) + ((1 : ℕ) : O) :=
        add_nat_pos_lt _ (by omega)
      have h2 : base + (ω : O) ^ ((1 : ℕ) : O) + ((1 : ℕ) : O) <
          base + (ω : O) ^ ((1 : ℕ) : O) + ((2 : ℕ) : O) :=
        add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
      exact pairwise_triple_lt h1 h2) Nat.zero_lt_one rfl rfl rfl rfl
  exact head_bound_of_interior_and_triple (hint hb) htr hf hlen h0

/-- Inductive step: `BlockSpec n → BlockSpec (n + 1)`. -/
theorem blockSpec_succ (n : ℕ) (ih : BlockSpec n) : BlockSpec (n + 1) := by
  -- Step 1: `BoundedAt (base + ω^(n+1) * q)` for all `q : ℕ`.
  have hbounded_mul : ∀ {base : O}, BoundedAt base → ∀ q : ℕ,
      BoundedAt (base + (ω : O) ^ ((n + 1 : ℕ) : O) * (q : O)) := by
    intro base hb q
    induction q with
    | zero => simpa using hb
    | succ q ihq =>
      have hrew : base + (ω : O) ^ ((n + 1 : ℕ) : O) * ((q + 1 : ℕ) : O) =
          (base + (ω : O) ^ ((n + 1 : ℕ) : O) * (q : O)) + (ω : O) ^ ((n + 1 : ℕ) : O) := by
        rw [show ((q + 1 : ℕ) : O) = (q : O) + 1 by exact_mod_cast (rfl : q + 1 = q + 1),
          mul_add, mul_one, add_assoc]
      rw [hrew]
      let base' := base + (ω : O) ^ ((n + 1 : ℕ) : O) * (q : O)
      let a' := base' + (ω : O) ^ ((n + 1 : ℕ) : O)
      have hnc' : NoCrossing a' := noCrossing_of_boundedAt_interior ihq (ih.interior ihq)
      intro zs l hf hlen h0
      rcases h0.eq_or_lt with heq | hlt
      · have hle := ih.head_bound ihq zs l hf hlen heq
        exact hle.trans_lt (add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * (n + 1))) a')
      · exact (noCrossing_getLast hnc' hf hlen hlt).trans
          (lt_add_of_pos_right a' Ordinal.omega0_pos)
  -- Step 2: `interior` for `base + ω^(n+2)`.
  have hint : ∀ {base : O}, BoundedAt base →
      ∀ zs l, SubtleOmega.Fact zs l → (hlen : l + 2 ≤ zs.length) →
        base < zs[0]'(by omega) → zs[0]'(by omega) < base + (ω : O) ^ ((n + 2 : ℕ) : O) →
        zs.getLast (by intro h; simp [h] at hlen) ≤ zs[0]'(by omega) + ((2 * (n + 1) : ℕ) : O) := by
    intro base hb zs l hf hlen hgt hlt
    have hwn1_pos : (0 : O) < (ω : O) ^ ((n + 1 : ℕ) : O) :=
      Ordinal.opow_pos ((n + 1 : ℕ) : O) Ordinal.omega0_pos
    have hwn1_ne : (ω : O) ^ ((n + 1 : ℕ) : O) ≠ 0 := hwn1_pos.ne'
    have hsub_lt : zs[0]'(by omega) - base < (ω : O) ^ ((n + 2 : ℕ) : O) := by
      have hadd := Ordinal.add_sub_cancel_of_le hgt.le
      rw [← hadd] at hlt
      exact (add_lt_add_iff_left base).mp hlt
    have hdiv_lt : (zs[0]'(by omega) - base) / ((ω : O) ^ ((n + 1 : ℕ) : O)) < ω := by
      rw [← Ordinal.lt_mul_iff_div_lt hwn1_ne, ← omega_pow_succ_eq (n + 1)]
      exact hsub_lt
    obtain ⟨q, hq⟩ := Ordinal.lt_omega0.mp hdiv_lt
    have hmod_lt : (zs[0]'(by omega) - base) % ((ω : O) ^ ((n + 1 : ℕ) : O)) <
        (ω : O) ^ ((n + 1 : ℕ) : O) := Ordinal.mod_lt _ hwn1_ne
    have hdecomp : zs[0]'(by omega) =
        base + (ω : O) ^ ((n + 1 : ℕ) : O) * (q : O) +
          (zs[0]'(by omega) - base) % ((ω : O) ^ ((n + 1 : ℕ) : O)) := by
      have h1 := Ordinal.div_add_mod (zs[0]'(by omega) - base) ((ω : O) ^ ((n + 1 : ℕ) : O))
      rw [hq] at h1
      rw [add_assoc, h1, Ordinal.add_sub_cancel_of_le hgt.le]
    let bq : O := base + (ω : O) ^ ((n + 1 : ℕ) : O) * (q : O)
    have hge_bq : bq ≤ zs[0]'(by omega) := by rw [hdecomp]; exact le_self_add
    have hlt_bq_next : zs[0]'(by omega) < bq + (ω : O) ^ ((n + 1 : ℕ) : O) := by
      rw [hdecomp]; exact add_lt_add_right hmod_lt bq
    rcases hge_bq.eq_or_lt with heq | hgt_bq
    · cases q with
      | zero =>
        simp only [bq, Nat.cast_zero, mul_zero, add_zero] at heq
        exact absurd (heq ▸ hgt) (lt_irrefl _)
      | succ q' =>
        have heq' : zs[0]'(by omega) =
            (base + (ω : O) ^ ((n + 1 : ℕ) : O) * (q' : O)) + (ω : O) ^ ((n + 1 : ℕ) : O) := by
          rw [← heq]
          simp only [bq, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
        have hle := ih.head_bound (hbounded_mul hb q') zs l hf hlen heq'
        rwa [← heq'] at hle
    · have hle := ih.interior (hbounded_mul hb q) zs l hf hlen hgt_bq hlt_bq_next
      exact hle.trans (add_le_add_right (Nat.cast_le.mpr (by omega)) _)
  -- Step 3: `valid_fact` for `base + ω^(n+2)` by strong induction on `k ≤ n + 1`.
  have hvalid : ∀ {base : O}, BoundedAt base →
      ∀ {k : ℕ}, k ≤ n + 1 → ∀ {r : ℕ} {ys : List O},
        ys.Pairwise (· < ·) → 0 < r → (hlen : ys.length = r + 2) →
        ys[0]'(by omega) = base + (ω : O) ^ ((n + 2 : ℕ) : O) →
        ys[r]'(by omega) = base + (ω : O) ^ ((n + 2 : ℕ) : O) + ((2 * k + 1 : ℕ) : O) →
        ys.getLast (by intro h; simp [h] at hlen) =
          base + (ω : O) ^ ((n + 2 : ℕ) : O) + ((2 * k + 2 : ℕ) : O) →
        SubtleOmega.Fact ys r := by
    classical
    intro base hb k
    induction k using Nat.strong_induction_on with
    | h k ihk =>
      intro hk r ys hpw hr hlen h0 hpin_eq hlast_eq
      let a : O := base + (ω : O) ^ ((n + 2 : ℕ) : O)
      have h0a : ys[0]'(by omega) = a := h0
      have hpin_a : ys[r]'(by omega) = a + ((2 * k + 1 : ℕ) : O) := hpin_eq
      have hnc : NoCrossing a := noCrossing_of_boundedAt_interior hb (hint hb)
      have hne : ys ≠ [] := by intro h; simp [h] at hlen
      have hc : ys.getLast? = some (a + ((2 * k + 2 : ℕ) : O)) := by
        rw [List.getLast?_eq_some_getLast hne, hlast_eq]
      refine fact_of_basic hc ⟨⟨hpw, hr, by omega⟩, ?_, ?_⟩ ?_
      · intro F hlow
        obtain ⟨K, hK⟩ := exists_mul_above_finset_lt_add_omega_pow base (n + 1) F
        let bK : O := base + (ω : O) ^ ((n + 1 : ℕ) : O) * (K : O)
        let wK : O := base + (ω : O) ^ ((n + 1 : ℕ) : O) * ((K + 1 : ℕ) : O)
        have hwK_eq : wK = bK + (ω : O) ^ ((n + 1 : ℕ) : O) := by
          simp only [wK, bK, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
        have hwK_add_lt : wK + ((2 * k + 1 : ℕ) : O) < a :=
          mul_succ_add_nat_lt_add_omega_pow_succ base n K (2 * k + 1)
        let h : O → O := fun x =>
          if x < a then x
          else if x < a + ((2 * k + 1 : ℕ) : O) then wK + (x - a)
          else a
        have hF_top : ∀ x ∈ F, a + ((2 * k + 1 : ℕ) : O) ≤ x → x = a + ((2 * k + 1 : ℕ) : O) := by
          intro x hx hge
          have hlt := hlow x hx
          have hsucc : x < Order.succ (a + ((2 * k + 1 : ℕ) : O)) := by
            rw [Order.succ_eq_add_one, add_assoc,
              show ((2 * k + 1 : ℕ) : O) + 1 = ((2 * k + 2 : ℕ) : O) by
                exact_mod_cast (show 2 * k + 1 + 1 = 2 * k + 2 by omega)]
            exact hlt
          exact le_antisymm (Order.lt_succ_iff.mp hsucc) hge
        have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
          intro x hx y hy hxy
          by_cases hx1 : x < a
          · by_cases hy1 : y < a
            · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
            · by_cases hy2 : y < a + ((2 * k + 1 : ℕ) : O)
              · simp only [h, if_pos hx1, if_neg hy1, if_pos hy2]
                exact (hK x hx hx1).trans_le le_self_add
              · simp only [h, if_pos hx1, if_neg hy1, if_neg hy2]; exact hx1
          · have hy1 : ¬ y < a := fun hlt => hx1 (hxy.trans hlt)
            by_cases hx2 : x < a + ((2 * k + 1 : ℕ) : O)
            · by_cases hy2 : y < a + ((2 * k + 1 : ℕ) : O)
              · simp only [h, if_neg hx1, if_pos hx2, if_neg hy1, if_pos hy2]
                have hsub_lt : x - a < y - a := by
                  by_contra hle
                  have h1 : y = a + (y - a) := (Ordinal.add_sub_cancel_of_le (not_lt.mp hy1)).symm
                  have h2 : x = a + (x - a) := (Ordinal.add_sub_cancel_of_le (not_lt.mp hx1)).symm
                  have : y ≤ x := by rw [h1, h2]; exact add_le_add_right (not_lt.mp hle) a
                  exact not_lt_of_ge this hxy
                exact add_lt_add_right hsub_lt wK
              · simp only [h, if_neg hx1, if_pos hx2, if_neg hy1, if_neg hy2]
                have hsub_lt : x - a < ((2 * k + 1 : ℕ) : O) := by
                  have hadd := Ordinal.add_sub_cancel_of_le (not_lt.mp hx1)
                  rw [← hadd] at hx2
                  exact (add_lt_add_iff_left a).mp hx2
                exact (add_lt_add_right hsub_lt wK).trans hwK_add_lt
            · have hy2 : ¬ y < a + ((2 * k + 1 : ℕ) : O) := fun hlt => hx2 (hxy.trans hlt)
              have hx_eq := hF_top x hx (not_lt.mp hx2)
              have hy_eq := hF_top y hy (not_lt.mp hy2)
              exact absurd (hx_eq ▸ hy_eq ▸ hxy) (lt_irrefl _)
        refine ⟨h, hmono, ?_, ?_, ?_⟩
        · intro x _ hlt_all
          have hxa : x < a := hlt_all a (by
            rw [← h0a]
            exact List.mem_of_getElem? (i := 0) (by
              rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]))
          simp only [h, if_pos hxa]
        · intro i u v hu hv _
          have hvi := (List.getElem?_eq_some_iff.mp hv).1
          rw [List.length_dropLast, hlen] at hvi
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [Nat.zero_add] at hu hv
          rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0a] at hu
          rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hpin_a] at hv
          cases hu; cases hv
          have hnot_lt_a : ¬ a + ((2 * k + 1 : ℕ) : O) < a :=
            not_lt_of_ge le_self_add
          simp only [h, if_neg hnot_lt_a, if_neg (lt_irrefl _)]
        · intro ts m ⟨htf, htlast⟩ hsub
          have htsh := fact_shape htf
          have htne : ts ≠ [] := by intro he; have := htsh.2.2; simp [he] at this
          have hlt_c : ∀ y ∈ ts, h y < a + ((2 * k + 2 : ℕ) : O) := by
            intro y hy
            have ha_lt_c : a < a + ((2 * k + 2 : ℕ) : O) := add_nat_pos_lt a (by omega)
            by_cases hy1 : y < a
            · simp only [h, if_pos hy1]; exact hy1.trans ha_lt_c
            · by_cases hy2 : y < a + ((2 * k + 1 : ℕ) : O)
              · simp only [h, if_neg hy1, if_pos hy2]
                have hsub_lt : y - a < ((2 * k + 1 : ℕ) : O) := by
                  have hadd := Ordinal.add_sub_cancel_of_le (not_lt.mp hy1)
                  rw [← hadd] at hy2
                  exact (add_lt_add_iff_left a).mp hy2
                exact ((add_lt_add_right hsub_lt wK).trans hwK_add_lt).trans ha_lt_c
              · simp only [h, if_neg hy1, if_neg hy2]; exact ha_lt_c
          by_cases htlen : ts.length = m + 1
          · refine ⟨fact_of_len_eq_succ ?_ htsh.2.1 (by simp [htlen]), ?_⟩
            · exact List.pairwise_map.mpr
                (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
            · intro d hd
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
              exact hlt_c y hy
          · have htlen2 : m + 2 ≤ ts.length := by have := htsh.2.2; omega
            by_cases ht0_lt : ts[0]'(by omega) < a
            · have hall_lt : ∀ y ∈ ts, y < a := hnc ts m htf htlen2 ht0_lt
              have hmap_eq : ts.map h = ts := by
                conv_rhs => rw [← List.map_id ts]
                exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
              rw [hmap_eq]; exact ⟨htf, htlast⟩
            · rcases (not_lt.mp ht0_lt).eq_or_lt with ht0_eq | ht0_gt
              · -- `ts[0] = a`: classify via `ihk` and `classify_at_head_lt`, then transport to `wK` via `ih.valid_fact`!
                have htriples : ∀ j : ℕ, j < k →
                    SubtleOmega.Fact [a, a + ((2 * j + 1 : ℕ) : O), a + ((2 * j + 2 : ℕ) : O)] 1 := by
                  intro j hjk
                  have hpwj : ([a, a + ((2 * j + 1 : ℕ) : O), a + ((2 * j + 2 : ℕ) : O)] : List O).Pairwise (· < ·) := by
                    have h1 : a < a + ((2 * j + 1 : ℕ) : O) := add_nat_pos_lt a (by omega)
                    have h2 : a + ((2 * j + 1 : ℕ) : O) < a + ((2 * j + 2 : ℕ) : O) :=
                      add_lt_add_right (Nat.cast_lt.mpr (by omega)) a
                    exact pairwise_triple_lt h1 h2
                  exact ihk j hjk (by omega) hpwj Nat.zero_lt_one rfl rfl rfl rfl
                have hts_last_lt : ts.getLast htne < a + ((2 * k + 2 : ℕ) : O) :=
                  htlast _ (List.getLast?_eq_some_getLast htne)
                obtain ⟨j, hjk, hts_len, hts_pin, hts_last⟩ :=
                  classify_at_head_lt hnc htriples htf htlen2 ht0_eq.symm hts_last_lt
                have hmap_val : ∀ y ∈ ts, h y = wK + (y - a) := by
                  intro y hy
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
                  have hy_ge : a ≤ ts[idx] := by
                    rcases Nat.eq_zero_or_pos idx with rfl | hpos
                    · exact ht0_eq.le
                    · exact ht0_eq.le.trans
                        (List.pairwise_iff_getElem.mp htsh.1 0 idx (by omega) hidx hpos).le
                  have hy_le_last : ts[idx] ≤ a + ((2 * j + 2 : ℕ) : O) := by
                    rw [← hts_last, List.getLast_eq_getElem htne]
                    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt'
                    · simp [heq]
                    · exact (List.pairwise_iff_getElem.mp htsh.1 idx (ts.length - 1) hidx (by omega) hlt').le
                  have hy_lt_mid : ts[idx] < a + ((2 * k + 1 : ℕ) : O) :=
                    hy_le_last.trans_lt (add_lt_add_right (Nat.cast_lt.mpr (by omega)) a)
                  simp only [h, if_neg (not_lt_of_ge hy_ge), if_pos hy_lt_mid]
                have hpw_img : (ts.map h).Pairwise (· < ·) :=
                  List.pairwise_map.mpr
                    (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
                have h0_img : (ts.map h)[0]'(by simp; omega) = bK + (ω : O) ^ ((n + 1 : ℕ) : O) := by
                  rw [List.getElem_map, hmap_val _ (List.getElem_mem _), ← ht0_eq,
                    Ordinal.sub_self, add_zero, hwK_eq]
                have hpin_img : (ts.map h)[m]'(by simp; omega) =
                    bK + (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * j + 1 : ℕ) : O) := by
                  rw [List.getElem_map, hmap_val _ (List.getElem_mem _), hts_pin,
                    Ordinal.add_sub_cancel, hwK_eq]
                have hlast_img : (ts.map h).getLast (by simp [htne]) =
                    bK + (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * j + 2 : ℕ) : O) := by
                  rw [List.getLast_map, hmap_val _ (List.getLast_mem htne), hts_last,
                    Ordinal.add_sub_cancel, hwK_eq]
                refine ⟨ih.valid_fact (hbounded_mul hb K) (by omega) hpw_img htsh.2.1
                  (by simp [hts_len]) h0_img hpin_img hlast_img, ?_⟩
                intro d hd
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
                exact hlt_c y hy
              · -- `a < ts[0] < a + (2*k + 2)`: successor ordinal, impossible!
                have hlim := fact_head_isSuccLimit_of_nontrivial htf htlen2
                have hts0_lt : ts[0]'(by omega) < a + ω :=
                  (hlow _ (hsub _ (List.getElem_mem _))).trans
                    (add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * k + 2)) a)
                exact absurd hlim (no_isSuccLimit_between_add_omega a ht0_gt hts0_lt)
      · intro h3 h6; omega
      · rintro ⟨h1, h2⟩; omega
  -- Step 4: `head_bound` for `base + ω^(n+2)`.
  refine ⟨hint, hvalid, ?_⟩
  intro base hb zs l hf hlen h0
  have htr : SubtleOmega.Fact
      [base + (ω : O) ^ ((n + 2 : ℕ) : O),
       base + (ω : O) ^ ((n + 2 : ℕ) : O) + ((2 * (n + 1) + 1 : ℕ) : O),
       base + (ω : O) ^ ((n + 2 : ℕ) : O) + ((2 * (n + 1) + 2 : ℕ) : O)] 1 :=
    hvalid hb (le_refl (n + 1)) (by
      have h1 : base + (ω : O) ^ ((n + 2 : ℕ) : O) <
          base + (ω : O) ^ ((n + 2 : ℕ) : O) + ((2 * (n + 1) + 1 : ℕ) : O) :=
        add_nat_pos_lt _ (by omega)
      have h2 : base + (ω : O) ^ ((n + 2 : ℕ) : O) + ((2 * (n + 1) + 1 : ℕ) : O) <
          base + (ω : O) ^ ((n + 2 : ℕ) : O) + ((2 * (n + 1) + 2 : ℕ) : O) :=
        add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
      exact pairwise_triple_lt h1 h2) Nat.zero_lt_one rfl rfl rfl rfl
  exact head_bound_of_interior_and_triple (hint hb) htr hf hlen h0

/-- **Uniform Block Classification Theorem for all `n : ℕ`:** `BlockSpec n` holds for every `n : ℕ`. -/
theorem blockSpec_all : ∀ n : ℕ, BlockSpec n
  | 0 => blockSpec_zero
  | n + 1 => blockSpec_succ n (blockSpec_all n)

end UniformBlocks

/-! ### 3. Uniform `ω^n` classification, stage-1 `Covers` for all `n ≥ 1`, and limit transition to `ω^ω` -/

section OmegaPowCovers

/-- Stage-1 `I`-closure ordinal `S_I := ImageCore.next (0 : Ordinal.{0})`. -/
noncomputable abbrev stageOneI : O := ImageCore.next (0 : O)

private lemma countable_Iio_zero : (Set.Iio (0 : O)).Countable := by
  have : Set.Iio (0 : O) = ∅ := by ext x; simp
  rw [this]; exact Set.countable_empty

/-- **Uniform `< ω^n` bound (`n ≥ 1`)**: every nontrivial `Fact zs l` starting `< ω^n`
satisfies `zs.getLast ≤ zs[0] + 2 * (n - 1)`. -/
theorem nontrivial_fact_lt_omega_pow_bound {n : ℕ} (hn : 1 ≤ n)
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) < (ω : O) ^ (n : O)) :
    zs.getLast (by intro h; simp [h] at hlen) ≤ zs[0]'(by omega) + ((2 * (n - 1) : ℕ) : O) := by
  cases n with
  | zero => omega
  | succ m =>
    have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
    have hpos : (0 : O) < zs[0]'(by omega) :=
      Ordinal.omega0_pos.trans_le (omega0_le_of_isSuccLimit hlim)
    have h0' : zs[0]'(by omega) < (0 : O) + (ω : O) ^ ((m + 1 : ℕ) : O) := by simpa using h0
    simpa using (blockSpec_all m).interior boundedAt_zero zs l hf hlen hpos h0'

/-- `NoCrossing (ω ^ n)` holds unconditionally in ZFC for every `n ≥ 1`. -/
theorem noCrossing_omega_pow {n : ℕ} (hn : 1 ≤ n) : NoCrossing ((ω : O) ^ (n : O)) := by
  cases n with
  | zero => omega
  | succ m =>
    have h := noCrossing_of_boundedAt_interior boundedAt_zero ((blockSpec_all m).interior boundedAt_zero)
    simpa using h

/-- **Uniform sufficiency at `ω^n` (`n ≥ 1`, `k < n`)**: every strictly increasing `ys` of length
`r + 2` (`r > 0`) with `ys[0] = ω^n`, `ys[r] = ω^n + (2*k + 1)`, `ys.getLast = ω^n + (2*k + 2)`
is a `SubtleOmega.Fact ys r`. -/
theorem fact_omega_pow_valid {n k r : ℕ} (hk : k < n) {ys : List O}
    (hpw : ys.Pairwise (· < ·)) (hr : 0 < r) (hlen : ys.length = r + 2)
    (h0 : ys[0]'(by omega) = (ω : O) ^ (n : O))
    (hpin : ys[r]'(by omega) = (ω : O) ^ (n : O) + ((2 * k + 1 : ℕ) : O))
    (hlast : ys.getLast (by intro h; simp [h] at hlen) = (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O)) :
    SubtleOmega.Fact ys r := by
  cases n with
  | zero => omega
  | succ m =>
    exact (blockSpec_all m).valid_fact boundedAt_zero (Nat.lt_succ_iff.mp hk) hpw hr hlen
      (by simpa using h0) (by simpa using hpin) (by simpa using hlast)

/-- **Uniform odd-offset triples at `ω^n` (`n ≥ 1`, `k < n`):**
`Fact [ω^n, ω^n + (2*k + 1), ω^n + (2*k + 2)] 1` holds. -/
theorem fact_omega_pow_triple_odd {n k : ℕ} (hk : k < n) :
    SubtleOmega.Fact
      [(ω : O) ^ (n : O), (ω : O) ^ (n : O) + ((2 * k + 1 : ℕ) : O),
       (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O)] 1 := by
  have h1 : (ω : O) ^ (n : O) < (ω : O) ^ (n : O) + ((2 * k + 1 : ℕ) : O) :=
    add_nat_pos_lt _ (by omega)
  have h2 : (ω : O) ^ (n : O) + ((2 * k + 1 : ℕ) : O) <
      (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O) :=
    add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
  exact fact_omega_pow_valid hk (pairwise_triple_lt h1 h2) Nat.zero_lt_one rfl rfl rfl rfl

/-- **Uniform boundary upper bound at `ω^n` (`n ≥ 1`):**
every nontrivial `Fact zs l` with `zs[0] = ω^n` satisfies `zs.getLast ≤ ω^n + 2*n`. -/
theorem fact_omega_pow_head_le {n : ℕ} (hn : 1 ≤ n)
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = (ω : O) ^ (n : O)) :
    zs.getLast (by intro h; simp [h] at hlen) ≤ (ω : O) ^ (n : O) + ((2 * n : ℕ) : O) := by
  cases n with
  | zero => omega
  | succ m =>
    simpa using (blockSpec_all m).head_bound boundedAt_zero zs l hf hlen (by simpa using h0)

/-- **Complete exact classification of all nontrivial `Fact`s starting at `ω^n` (`n ≥ 1`):**
every nontrivial `Fact zs l` with `zs[0] = ω^n` has `∃ k < n, zs.length = l + 2 ∧
zs[l] = ω^n + (2*k + 1) ∧ zs.getLast = ω^n + (2*k + 2)`. -/
theorem fact_omega_pow_head_classify {n : ℕ} (hn : 1 ≤ n)
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = (ω : O) ^ (n : O)) :
    ∃ k : ℕ, k < n ∧ zs.length = l + 2 ∧
      zs[l]'(by omega) = (ω : O) ^ (n : O) + ((2 * k + 1 : ℕ) : O) ∧
      zs.getLast (by intro h; simp [h] at hlen) = (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O) := by
  have hle := fact_omega_pow_head_le hn hf hlen h0
  have hlt : zs.getLast (by intro h; simp [h] at hlen) < (ω : O) ^ (n : O) + ((2 * n + 2 : ℕ) : O) :=
    hle.trans_lt (add_lt_add_right (Nat.cast_lt.mpr (by omega)) _)
  exact classify_at_head_lt (noCrossing_omega_pow hn)
    (fun j hj => fact_omega_pow_triple_odd hj) hf hlen h0 hlt

/-- **Uniform even-offset exclusion at `ω^n` (`n ≥ 1`, all `k : ℕ`):**
`¬ Fact [ω^n, ω^n + (2*k + 2), ω^n + (2*k + 3)] 1`. -/
theorem not_fact_omega_pow_triple_even {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ¬ SubtleOmega.Fact
      [(ω : O) ^ (n : O), (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O),
       (ω : O) ^ (n : O) + ((2 * k + 3 : ℕ) : O)] 1 := by
  intro hf
  obtain ⟨j, _, _, hpin, _⟩ := fact_omega_pow_head_classify hn hf (by simp) rfl
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpin
  have hnat : ((2 * k + 2 : ℕ) : O) = ((2 * j + 1 : ℕ) : O) :=
    (add_right_inj ((ω : O) ^ (n : O))).mp hpin
  have hnat' : 2 * k + 2 = 2 * j + 1 := Nat.cast_injective hnat
  omega

/-- `NoCrossing (ω^n + (2*n + 1))` holds unconditionally in ZFC for every `n ≥ 1`. -/
theorem noCrossing_omega_pow_add {n : ℕ} (hn : 1 ≤ n) :
    NoCrossing ((ω : O) ^ (n : O) + ((2 * n + 1 : ℕ) : O)) := by
  intro zs l hf hlen h0 z hz
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  have hz0_le : zs[0]'(by omega) ≤ (ω : O) ^ (n : O) := by
    by_contra hgt
    have hlt_om : zs[0]'(by omega) < (ω : O) ^ (n : O) + ω :=
      h0.trans (add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * n + 1)) _)
    exact no_isSuccLimit_between_add_omega ((ω : O) ^ (n : O)) (not_le.mp hgt) hlt_om hlim
  have hlast_lt : zs.getLast hne < (ω : O) ^ (n : O) + ((2 * n + 1 : ℕ) : O) := by
    rcases hz0_le.eq_or_lt with heq | hlt
    · exact (fact_omega_pow_head_le hn hf hlen heq).trans_lt
        (add_lt_add_right (Nat.cast_lt.mpr (by omega)) _)
    · exact (noCrossing_getLast (noCrossing_omega_pow hn) hf hlen hlt).trans
        (add_nat_pos_lt _ (by omega))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hle : zs[i] ≤ zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hsh.1 i (zs.length - 1) hi (by omega) hlt).le
  exact hle.trans_lt hlast_lt

/-- **General Finite-Block Pinning Gluing Theorem** (reproduced cleanly so this module is self-contained):
if `α ≤ S_I`, `NoCrossing α`, and a finite witness `P` pins `[α, ∞)` under `Copy 0`,
then `Covers α S_I`. -/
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
  · intro p _ hpα; simp [h, hpα]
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
              rw [List.length_map] at hlen_map ⊢; omega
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
              · exact not_lt_of_ge (hxge.trans ((List.pairwise_cons.mp hsh.1).1 z hmem).le)
            have hmap : (x :: xs).map h = (x :: xs).map g :=
              List.map_congr_left fun z hz => by simp [h, hall z hz]
            rw [hmap]; exact hcg.mp hf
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
            have hmap : (x :: xs).map h = (x :: xs).map g :=
              List.map_congr_left fun z hz => by simp [h, hall z hz]
            rw [hmap] at hf; exact hcg.mpr hf
  · intro p hp
    by_cases hpα : p < α
    · simp only [h, hpα, ↓reduceIte]; exact hpα.trans_le hα
    · simp only [h, hpα, ↓reduceIte]; exact hglt p (Finset.mem_union_left P hp)

/-- The `(2*n + 1)`-element pinning block `{ω^n, ω^n + 1, …, ω^n + 2*n}`. -/
noncomputable def omegaPowBlock (n : ℕ) : Finset O :=
  (Finset.range (2 * n + 1)).image (fun j : ℕ => (ω : O) ^ (n : O) + (j : O))

private lemma mem_omegaPowBlock {n j : ℕ} (hj : j < 2 * n + 1) :
    (ω : O) ^ (n : O) + (j : O) ∈ omegaPowBlock n :=
  Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

/-- Any `Copy 0` of a finite set containing `omegaPowBlock n` (`n ≥ 1`) satisfies
`ω^n ≤ g (ω^n)` and `ω^n + 2*n ≤ g (ω^n + 2*n)`. -/
theorem omega_pow_le_copy_zero {n : ℕ} (hn : 1 ≤ n) {F : Finset O} {g : O → O}
    (hsub : omegaPowBlock n ⊆ F) (cg : ImageCore.Copy (0 : O) F g) :
    (ω : O) ^ (n : O) ≤ g ((ω : O) ^ (n : O)) ∧
    (ω : O) ^ (n : O) + ((2 * n : ℕ) : O) ≤ g ((ω : O) ^ (n : O) + ((2 * n : ℕ) : O)) := by
  have hmem : ∀ j : ℕ, j < 2 * n + 1 → (ω : O) ^ (n : O) + (j : O) ∈ F := fun j hj =>
    hsub (mem_omegaPowBlock hj)
  have hge2n : g ((ω : O) ^ (n : O)) + ((2 * n : ℕ) : O) ≤
      g ((ω : O) ^ (n : O) + ((2 * n : ℕ) : O)) :=
    add_nat_le_of_strictMono_chain (2 * n) fun i j hij hj =>
      cg.1 _ (hmem i (by omega)) _ (hmem j (by omega)) (add_lt_add_right (Nat.cast_lt.mpr hij) _)
  have h0 : (ω : O) ^ (n : O) ≤ g ((ω : O) ^ (n : O)) := by
    by_contra hlt
    have hlt' : g ((ω : O) ^ (n : O)) < (ω : O) ^ (n : O) := not_le.mp hlt
    have htr : SubtleOmega.Fact
        [(ω : O) ^ (n : O),
         (ω : O) ^ (n : O) + ((2 * (n - 1) + 1 : ℕ) : O),
         (ω : O) ^ (n : O) + ((2 * (n - 1) + 2 : ℕ) : O)] 1 :=
      fact_omega_pow_triple_odd (by omega)
    have himg : SubtleOmega.Fact
        ([(ω : O) ^ (n : O),
          (ω : O) ^ (n : O) + ((2 * (n - 1) + 1 : ℕ) : O),
          (ω : O) ^ (n : O) + ((2 * (n - 1) + 2 : ℕ) : O)].map g) 1 :=
      (cg.2.2 _ 1 (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · simpa using hmem 0 (by omega)
        · exact hmem (2 * (n - 1) + 1) (by omega)
        · exact hmem (2 * (n - 1) + 2) (by omega))).mp htr
    have hle := nontrivial_fact_lt_omega_pow_bound hn himg (by simp) (by simpa using hlt')
    simp only [List.map_cons, List.map_nil, List.getLast_cons_cons, List.getLast_singleton,
      List.getElem_cons_zero] at hle
    have heq2n : 2 * (n - 1) + 2 = 2 * n := by omega
    rw [heq2n] at hle
    have hcontra : g ((ω : O) ^ (n : O)) + ((2 * n : ℕ) : O) ≤
        g ((ω : O) ^ (n : O)) + ((2 * (n - 1) : ℕ) : O) := hge2n.trans hle
    have hnat : 2 * n ≤ 2 * (n - 1) :=
      Nat.cast_le.mp ((add_le_add_iff_left (g ((ω : O) ^ (n : O)))).mp hcontra)
    omega
  exact ⟨h0, (add_le_add_left h0 ((2 * n : ℕ) : O)).trans hge2n⟩

/-- Unconditional ZFC lower bound for every `n ≥ 1`: `ω^n + 2*n < S_I`. -/
theorem omega_pow_add_lt_stageOneI {n : ℕ} (hn : 1 ≤ n) :
    (ω : O) ^ (n : O) + ((2 * n : ℕ) : O) < stageOneI := by
  have hcov0 : ImageCore.Covers (0 : O) stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.1
  obtain ⟨g, cg, hglt⟩ := hcov0 (omegaPowBlock n)
  have h2n := (omega_pow_le_copy_zero hn (Finset.Subset.refl _) cg).2
  exact h2n.trans_lt (hglt _ (mem_omegaPowBlock (j := 2 * n) (by omega)))

/-- Unconditional ZFC lower bound `ω^n + (2*n + 1) ≤ S_I` for every `n ≥ 1`. -/
theorem omega_pow_add_succ_le_stageOneI {n : ℕ} (hn : 1 ≤ n) :
    (ω : O) ^ (n : O) + ((2 * n + 1 : ℕ) : O) ≤ stageOneI := by
  have h := Order.succ_le_of_lt (omega_pow_add_lt_stageOneI hn)
  rwa [Order.succ_eq_add_one, add_assoc, ← Nat.cast_one, ← Nat.cast_add] at h

/-- **Uniform Stage-1 Coverage for every `n ≥ 1`:** `Covers (ω^n + (2*n + 1)) S_I`. -/
theorem covers_omega_pow_add_stageOneI {n : ℕ} (hn : 1 ≤ n) :
    ImageCore.Covers ((ω : O) ^ (n : O) + ((2 * n + 1 : ℕ) : O)) stageOneI := by
  apply covers_stageOneI_of_noCrossing_pinnedBlock
    (omega_pow_add_succ_le_stageOneI hn) (noCrossing_omega_pow_add hn) (omegaPowBlock n)
  intro F g hsub cg q hq hqge
  have h2n := (omega_pow_le_copy_zero hn hsub cg).2
  have hlt : (ω : O) ^ (n : O) + ((2 * n : ℕ) : O) < q :=
    (add_lt_add_right (Nat.cast_lt.mpr (by omega)) _).trans_le hqge
  have hglt : g ((ω : O) ^ (n : O) + ((2 * n : ℕ) : O)) < g q :=
    cg.1 _ (hsub (mem_omegaPowBlock (j := 2 * n) (by omega))) q hq hlt
  have hsucc := Order.succ_le_of_lt (h2n.trans_lt hglt)
  rwa [Order.succ_eq_add_one, add_assoc, ← Nat.cast_one, ← Nat.cast_add] at hsucc

private theorem exists_pow_above_lt_omega_pow_omega {x : O} (hx : x < (ω : O) ^ (ω : O)) :
    ∃ n : ℕ, 1 ≤ n ∧ x < (ω : O) ^ (n : O) := by
  obtain ⟨a, ha_lt, hx_lt⟩ :=
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hx
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha_lt
  refine ⟨max n 1, le_max_right n 1, hx_lt.trans_le ?_⟩
  exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (Nat.cast_le.mpr (le_max_left n 1))

private theorem exists_pow_above_finset_lt_omega_pow_omega (F : Finset O) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x ∈ F, x < (ω : O) ^ (ω : O) → x < (ω : O) ^ (N : O) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨N, hN1, hN⟩ := ih
    by_cases ha : a < (ω : O) ^ (ω : O)
    · obtain ⟨m, hm1, hm⟩ := exists_pow_above_lt_omega_pow_omega ha
      refine ⟨max N m, le_trans hN1 (le_max_left N m), fun x hx hlt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hm.trans_le ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
          (Nat.cast_le.mpr (le_max_right N m)))
      · exact (hN x hx' hlt).trans_le ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
          (Nat.cast_le.mpr (le_max_left N m)))
    · refine ⟨N, hN1, fun x hx hlt => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact absurd hlt ha
      · exact hN x hx' hlt

/-- `NoCrossing (ω ^ ω)` holds unconditionally in ZFC. -/
theorem noCrossing_omega_pow_omega : NoCrossing ((ω : O) ^ (ω : O)) := by
  intro zs l hf hlen h0 z hz
  obtain ⟨n, hn1, hlt⟩ := exists_pow_above_lt_omega_pow_omega h0
  have hz_lt := noCrossing_omega_pow hn1 zs l hf hlen hlt z hz
  exact hz_lt.trans ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 n))

/-- **Unconditional ZFC lower bound on `S_I`:** `ω ^ ω ≤ S_I`. -/
theorem omega_pow_omega_le_stageOneI : (ω : O) ^ (ω : O) ≤ stageOneI := by
  by_contra hlt
  obtain ⟨n, hn1, hn⟩ := exists_pow_above_lt_omega_pow_omega (not_le.mp hlt)
  exact not_lt_of_ge (le_self_add.trans (omega_pow_add_lt_stageOneI hn1).le) hn

/-- **Main Limit Theorem:** `Covers (ω ^ ω) S_I` holds unconditionally in ZFC. -/
theorem covers_omega_pow_omega_stageOneI :
    ImageCore.Covers ((ω : O) ^ (ω : O)) stageOneI := by
  intro F
  obtain ⟨N, hN1, hN⟩ := exists_pow_above_finset_lt_omega_pow_omega F
  have hcovN : ImageCore.Covers ((ω : O) ^ (N : O)) stageOneI :=
    ImageCore.Covers.mono_left (covers_omega_pow_add_stageOneI hN1) le_self_add
  obtain ⟨h, ch, hlt⟩ := hcovN F
  exact ⟨h, ⟨ch.1, fun p hp hp_lt => ch.2.1 p hp (hN p hp hp_lt), ch.2.2⟩, hlt⟩

/-- **Stage-1 Constancy up to `ω ^ ω`:** `ImageCore.next p = S_I` for all `p ≤ ω ^ ω`. -/
theorem next_eq_stageOneI_of_le_omega_pow_omega {p : O} (hp : p ≤ (ω : O) ^ (ω : O)) :
    ImageCore.next p = stageOneI := by
  have hle_p : p ≤ stageOneI := hp.trans omega_pow_omega_le_stageOneI
  have hcp : (Set.Iio p).Countable :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.2.1.mono fun y hy =>
      lt_of_lt_of_le (Set.mem_Iio.mp hy) hle_p
  have h1 : ImageCore.next p ≤ stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal hcp).2.2.2 stageOneI hle_p
      (ImageCore.Covers.mono_left covers_omega_pow_omega_stageOneI hp)
  have h2 : stageOneI ≤ ImageCore.next p :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.2.2 (ImageCore.next p)
      zero_le (ImageCore.Covers.mono_left (ImageCore.next_spec ImageCore.reg_ordinal hcp).2.1 zero_le)
  exact le_antisymm h1 h2

/-- **Sharpened Least Failing Successor-Threshold on `I`:** if `S_I < C_I` (i.e. `¬ Covers S_I S_I`),
then there is a threshold `q` with `ω ^ ω ≤ q < S_I`, `Covers q S_I`, and `¬ Covers (q + 1) S_I`. -/
theorem exists_omega_pow_omega_le_failing_threshold_of_not_covers_stageOneI
    (hfail : ¬ ImageCore.Covers stageOneI stageOneI) :
    ∃ q : O, (ω : O) ^ (ω : O) ≤ q ∧ q < stageOneI ∧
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
        exact ⟨Order.succ m, hlim.succ_lt hm, fun p hp hlt =>
          (Finset.le_max' Flo p (Finset.mem_filter.mpr ⟨hp, hlt⟩)).trans_lt (Order.lt_succ m)⟩
    obtain ⟨a, hap, haF⟩ := hex
    obtain ⟨h, ch, hlt⟩ := hbelow_good a hap F
    exact ⟨h, ⟨ch.1, fun p hp hlt' => ch.2.1 p hp (haF p hp hlt'), ch.2.2⟩, hlt⟩
  have hgt : (ω : O) ^ (ω : O) < pstar := by
    by_contra hle'
    exact hpstar_bad (ImageCore.Covers.mono_left covers_omega_pow_omega_stageOneI (not_lt.mp hle'))
  have hpos : (0 : O) < pstar :=
    (Ordinal.opow_pos (ω : O) Ordinal.omega0_pos).trans hgt
  have hpred : ∃ q, Order.succ q = pstar := by
    have hnotmin : ¬ IsMin pstar := fun hm => (not_lt_of_ge (hm zero_le)) hpos
    by_contra hnopred
    exact hnot_lim ⟨hnotmin, fun b hb => hnopred ⟨b, hb.succ_eq⟩⟩
  obtain ⟨q, hq_succ⟩ := hpred
  have hq : q + 1 = pstar := by rwa [Order.succ_eq_add_one] at hq_succ
  have hq_lt_pstar : q < pstar := hq ▸ lt_add_one q
  refine ⟨q, ?_, hq_lt_pstar.trans_le hpstar_le, hbelow_good q hq_lt_pstar, hq.symm ▸ hpstar_bad⟩
  have hsucc_le : Order.succ ((ω : O) ^ (ω : O)) ≤ Order.succ q :=
    hq_succ.symm ▸ Order.succ_le_of_lt hgt
  exact Order.succ_le_succ_iff.mp hsucc_le

end OmegaPowCovers

/-! ### 4. The Infinite 2-Spaced Parity Ladder at `ω^ω` -/

section OmegaPowOmegaBoundary

/-- **Infinite parity ladder at `ω^ω` (general width `r > 0`, ALL `k : ℕ`):**
for every `k : ℕ`, every `r > 0`, and every strictly increasing `ys` of length `r + 2` with
`ys[0] = ω^ω`, `ys[r] = ω^ω + (2*k + 1)`, and `ys.getLast = ω^ω + (2*k + 2)`,
`SubtleOmega.Fact ys r` holds. -/
theorem fact_omega_pow_omega_valid :
    ∀ (k : ℕ) {r : ℕ} {ys : List O},
      ys.Pairwise (· < ·) → 0 < r → (hlen : ys.length = r + 2) →
      ys[0]'(by omega) = (ω : O) ^ (ω : O) →
      ys[r]'(by omega) = (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) →
      ys.getLast (by intro h; simp [h] at hlen) = (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O) →
      SubtleOmega.Fact ys r := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro r ys hpw hr hlen h0 hpin_eq hlast_eq
    let a : O := (ω : O) ^ (ω : O)
    have h0a : ys[0]'(by omega) = a := h0
    have hpin_a : ys[r]'(by omega) = a + ((2 * k + 1 : ℕ) : O) := hpin_eq
    have hnc : NoCrossing a := noCrossing_omega_pow_omega
    have hne : ys ≠ [] := by intro h; simp [h] at hlen
    have hc : ys.getLast? = some (a + ((2 * k + 2 : ℕ) : O)) := by
      rw [List.getLast?_eq_some_getLast hne, hlast_eq]
    refine fact_of_basic hc ⟨⟨hpw, hr, by omega⟩, ?_, ?_⟩ ?_
    · intro F hlow
      obtain ⟨M, hM1, hM⟩ := exists_pow_above_finset_lt_omega_pow_omega F
      let N : ℕ := max M (k + 1)
      have hN_ge_M : M ≤ N := le_max_left M (k + 1)
      have hN_gt_k : k < N := Nat.lt_of_succ_le (le_max_right M (k + 1))
      have hN1 : 1 ≤ N := le_trans hM1 hN_ge_M
      let wN : O := (ω : O) ^ (N : O)
      have hwN_gt_F : ∀ x ∈ F, x < a → x < wN := fun x hx hlt =>
        (hM x hx hlt).trans_le ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
          (Nat.cast_le.mpr hN_ge_M))
      have hwN_add_lt : wN + ((2 * k + 1 : ℕ) : O) < a := by
        have hlt1 : wN < a :=
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 N)
        have ha_lim : Order.IsSuccLimit a :=
          Ordinal.isSuccLimit_opow Ordinal.one_lt_omega0 Ordinal.isSuccLimit_omega0
        exact add_nat_lt_of_isSuccLimit ha_lim hlt1 (2 * k + 1)
      let h : O → O := fun x =>
        if x < a then x
        else if x < a + ((2 * k + 1 : ℕ) : O) then wN + (x - a)
        else a
      have hF_top : ∀ x ∈ F, a + ((2 * k + 1 : ℕ) : O) ≤ x → x = a + ((2 * k + 1 : ℕ) : O) := by
        intro x hx hge
        have hsucc : x < Order.succ (a + ((2 * k + 1 : ℕ) : O)) := by
          rw [Order.succ_eq_add_one, add_assoc,
            show ((2 * k + 1 : ℕ) : O) + 1 = ((2 * k + 2 : ℕ) : O) by
              exact_mod_cast (show 2 * k + 1 + 1 = 2 * k + 2 by omega)]
          exact hlow x hx
        exact le_antisymm (Order.lt_succ_iff.mp hsucc) hge
      have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
        intro x hx y hy hxy
        by_cases hx1 : x < a
        · by_cases hy1 : y < a
          · simp only [h, if_pos hx1, if_pos hy1]; exact hxy
          · by_cases hy2 : y < a + ((2 * k + 1 : ℕ) : O)
            · simp only [h, if_pos hx1, if_neg hy1, if_pos hy2]
              exact (hwN_gt_F x hx hx1).trans_le le_self_add
            · simp only [h, if_pos hx1, if_neg hy1, if_neg hy2]; exact hx1
        · have hy1 : ¬ y < a := fun hlt => hx1 (hxy.trans hlt)
          by_cases hx2 : x < a + ((2 * k + 1 : ℕ) : O)
          · by_cases hy2 : y < a + ((2 * k + 1 : ℕ) : O)
            · simp only [h, if_neg hx1, if_pos hx2, if_neg hy1, if_pos hy2]
              have hsub_lt : x - a < y - a := by
                by_contra hle
                have h1 : y = a + (y - a) := (Ordinal.add_sub_cancel_of_le (not_lt.mp hy1)).symm
                have h2 : x = a + (x - a) := (Ordinal.add_sub_cancel_of_le (not_lt.mp hx1)).symm
                exact not_lt_of_ge (by rw [h1, h2]; exact add_le_add_right (not_lt.mp hle) a) hxy
              exact add_lt_add_right hsub_lt wN
            · simp only [h, if_neg hx1, if_pos hx2, if_neg hy1, if_neg hy2]
              have hsub_lt : x - a < ((2 * k + 1 : ℕ) : O) := by
                have hadd := Ordinal.add_sub_cancel_of_le (not_lt.mp hx1)
                rw [← hadd] at hx2
                exact (add_lt_add_iff_left a).mp hx2
              exact (add_lt_add_right hsub_lt wN).trans hwN_add_lt
          · have hy2 : ¬ y < a + ((2 * k + 1 : ℕ) : O) := fun hlt => hx2 (hxy.trans hlt)
            exact absurd (hF_top x hx (not_lt.mp hx2) ▸ hF_top y hy (not_lt.mp hy2) ▸ hxy) (lt_irrefl _)
      refine ⟨h, hmono, ?_, ?_, ?_⟩
      · intro x _ hlt_all
        have hxa : x < a := hlt_all a (by
          rw [← h0a]
          exact List.mem_of_getElem? (i := 0) (by
            rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]))
        simp only [h, if_pos hxa]
      · intro i u v hu hv _
        have hvi := (List.getElem?_eq_some_iff.mp hv).1
        rw [List.length_dropLast, hlen] at hvi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [Nat.zero_add] at hu hv
        rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0a] at hu
        rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hpin_a] at hv
        cases hu; cases hv
        simp only [h, if_neg (not_lt_of_ge le_self_add), if_neg (lt_irrefl _)]
      · intro ts m ⟨htf, htlast⟩ hsub
        have htsh := fact_shape htf
        have htne : ts ≠ [] := by intro he; have := htsh.2.2; simp [he] at this
        have hlt_c : ∀ y ∈ ts, h y < a + ((2 * k + 2 : ℕ) : O) := by
          intro y hy
          have ha_lt_c : a < a + ((2 * k + 2 : ℕ) : O) := add_nat_pos_lt a (by omega)
          by_cases hy1 : y < a
          · simp only [h, if_pos hy1]; exact hy1.trans ha_lt_c
          · by_cases hy2 : y < a + ((2 * k + 1 : ℕ) : O)
            · simp only [h, if_neg hy1, if_pos hy2]
              have hsub_lt : y - a < ((2 * k + 1 : ℕ) : O) := by
                have hadd := Ordinal.add_sub_cancel_of_le (not_lt.mp hy1)
                rw [← hadd] at hy2
                exact (add_lt_add_iff_left a).mp hy2
              exact ((add_lt_add_right hsub_lt wN).trans hwN_add_lt).trans ha_lt_c
            · simp only [h, if_neg hy1, if_neg hy2]; exact ha_lt_c
        by_cases htlen : ts.length = m + 1
        · refine ⟨fact_of_len_eq_succ ?_ htsh.2.1 (by simp [htlen]), ?_⟩
          · exact List.pairwise_map.mpr
              (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
          · intro d hd
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
            exact hlt_c y hy
        · have htlen2 : m + 2 ≤ ts.length := by have := htsh.2.2; omega
          by_cases ht0_lt : ts[0]'(by omega) < a
          · have hall_lt : ∀ y ∈ ts, y < a := hnc ts m htf htlen2 ht0_lt
            have hmap_eq : ts.map h = ts := by
              conv_rhs => rw [← List.map_id ts]
              exact List.map_congr_left fun y hy => by simp only [h, if_pos (hall_lt y hy), id]
            rw [hmap_eq]; exact ⟨htf, htlast⟩
          · rcases (not_lt.mp ht0_lt).eq_or_lt with ht0_eq | ht0_gt
            · have htriples : ∀ j : ℕ, j < k →
                  SubtleOmega.Fact [a, a + ((2 * j + 1 : ℕ) : O), a + ((2 * j + 2 : ℕ) : O)] 1 := by
                intro j hjk
                have h1 : a < a + ((2 * j + 1 : ℕ) : O) := add_nat_pos_lt a (by omega)
                have h2 : a + ((2 * j + 1 : ℕ) : O) < a + ((2 * j + 2 : ℕ) : O) :=
                  add_lt_add_right (Nat.cast_lt.mpr (by omega)) a
                exact ihk j hjk (pairwise_triple_lt h1 h2) Nat.zero_lt_one rfl rfl rfl rfl
              have hts_last_lt : ts.getLast htne < a + ((2 * k + 2 : ℕ) : O) :=
                htlast _ (List.getLast?_eq_some_getLast htne)
              obtain ⟨j, hjk, hts_len, hts_pin, hts_last⟩ :=
                classify_at_head_lt hnc htriples htf htlen2 ht0_eq.symm hts_last_lt
              have hmap_val : ∀ y ∈ ts, h y = wN + (y - a) := by
                intro y hy
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
                have hy_ge : a ≤ ts[idx] := by
                  rcases Nat.eq_zero_or_pos idx with rfl | hpos
                  · exact ht0_eq.le
                  · exact ht0_eq.le.trans
                      (List.pairwise_iff_getElem.mp htsh.1 0 idx (by omega) hidx hpos).le
                have hy_le_last : ts[idx] ≤ a + ((2 * j + 2 : ℕ) : O) := by
                  rw [← hts_last, List.getLast_eq_getElem htne]
                  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt'
                  · simp [heq]
                  · exact (List.pairwise_iff_getElem.mp htsh.1 idx (ts.length - 1) hidx (by omega) hlt').le
                have hy_lt_mid : ts[idx] < a + ((2 * k + 1 : ℕ) : O) :=
                  hy_le_last.trans_lt (add_lt_add_right (Nat.cast_lt.mpr (by omega)) a)
                simp only [h, if_neg (not_lt_of_ge hy_ge), if_pos hy_lt_mid]
              have hpw_img : (ts.map h).Pairwise (· < ·) :=
                List.pairwise_map.mpr
                  (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
              have h0_img : (ts.map h)[0]'(by simp; omega) = wN := by
                rw [List.getElem_map, hmap_val _ (List.getElem_mem _), ← ht0_eq, Ordinal.sub_self, add_zero]
              have hpin_img : (ts.map h)[m]'(by simp; omega) = wN + ((2 * j + 1 : ℕ) : O) := by
                rw [List.getElem_map, hmap_val _ (List.getElem_mem _), hts_pin, Ordinal.add_sub_cancel]
              have hlast_img : (ts.map h).getLast (by simp [htne]) = wN + ((2 * j + 2 : ℕ) : O) := by
                rw [List.getLast_map, hmap_val _ (List.getLast_mem htne), hts_last, Ordinal.add_sub_cancel]
              refine ⟨fact_omega_pow_valid (lt_trans hjk hN_gt_k) hpw_img htsh.2.1
                (by simp [hts_len]) h0_img hpin_img hlast_img, ?_⟩
              intro d hd
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
              exact hlt_c y hy
            · have hlim := fact_head_isSuccLimit_of_nontrivial htf htlen2
              have hts0_lt : ts[0]'(by omega) < a + ω :=
                (hlow _ (hsub _ (List.getElem_mem _))).trans
                  (add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * k + 2)) a)
              exact absurd hlim (no_isSuccLimit_between_add_omega a ht0_gt hts0_lt)
    · intro h3 h6; omega
    · rintro ⟨h1, h2⟩; omega

/-- **Infinite odd-offset triple ladder at `ω^ω`:** for EVERY `k : ℕ`,
`Fact [ω^ω, ω^ω + (2*k + 1), ω^ω + (2*k + 2)] 1` holds. -/
theorem fact_omega_pow_omega_triple_odd (k : ℕ) :
    SubtleOmega.Fact
      [(ω : O) ^ (ω : O), (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O),
       (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O)] 1 := by
  have h1 : (ω : O) ^ (ω : O) < (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) :=
    add_nat_pos_lt _ (by omega)
  have h2 : (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) <
      (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O) :=
    add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
  exact fact_omega_pow_omega_valid k (pairwise_triple_lt h1 h2) Nat.zero_lt_one rfl rfl rfl rfl

/-- **Complete classification of finite-offset nontrivial `Fact`s at `ω^ω`:**
every nontrivial `Fact zs l` with `zs[0] = ω^ω` and `zs.getLast < ω^ω + ω` has
`∃ k : ℕ, zs.length = l + 2 ∧ zs[l] = ω^ω + (2*k + 1) ∧ zs.getLast = ω^ω + (2*k + 2)`. -/
theorem fact_omega_pow_omega_lt_add_omega_classify
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = (ω : O) ^ (ω : O))
    (hlast_lt : zs.getLast (by intro h; simp [h] at hlen) < (ω : O) ^ (ω : O) + ω) :
    ∃ k : ℕ, zs.length = l + 2 ∧
      zs[l]'(by omega) = (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) ∧
      zs.getLast (by intro h; simp [h] at hlen) = (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O) := by
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have ha_le : (ω : O) ^ (ω : O) ≤ zs.getLast hne := by
    rw [← h0, List.getLast_eq_getElem hne]
    exact (List.pairwise_iff_getElem.mp hsh.1 0 (zs.length - 1) (by omega) (by omega) (by omega)).le
  have hsub_lt : zs.getLast hne - (ω : O) ^ (ω : O) < ω := by
    have hadd := Ordinal.add_sub_cancel_of_le ha_le
    rw [← hadd] at hlast_lt
    exact (add_lt_add_iff_left _).mp hlast_lt
  obtain ⟨d, hd⟩ := Ordinal.lt_omega0.mp hsub_lt
  have hlt_k : zs.getLast hne < (ω : O) ^ (ω : O) + ((2 * d + 2 : ℕ) : O) := by
    rw [← Ordinal.add_sub_cancel_of_le ha_le, hd]
    exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
  obtain ⟨k, _, h1, h2, h3⟩ :=
    classify_at_head_lt noCrossing_omega_pow_omega (fun j _ => fact_omega_pow_omega_triple_odd j)
      hf hlen h0 hlt_k
  exact ⟨k, h1, h2, h3⟩

/-- **Infinite even-offset exclusion at `ω^ω`:** for EVERY `k : ℕ`,
`¬ Fact [ω^ω, ω^ω + (2*k + 2), ω^ω + (2*k + 3)] 1`. -/
theorem not_fact_omega_pow_omega_triple_even (k : ℕ) :
    ¬ SubtleOmega.Fact
      [(ω : O) ^ (ω : O), (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O),
       (ω : O) ^ (ω : O) + ((2 * k + 3 : ℕ) : O)] 1 := by
  intro hf
  have hlt : ([(ω : O) ^ (ω : O), (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O),
      (ω : O) ^ (ω : O) + ((2 * k + 3 : ℕ) : O)] : List O).getLast (by simp) < (ω : O) ^ (ω : O) + ω := by
    simp only [List.getLast_cons_cons, List.getLast_singleton]
    exact add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * k + 3)) _
  obtain ⟨j, _, hpin, _⟩ := fact_omega_pow_omega_lt_add_omega_classify hf (by simp) rfl hlt
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpin
  have hnat : ((2 * k + 2 : ℕ) : O) = ((2 * j + 1 : ℕ) : O) :=
    (add_right_inj ((ω : O) ^ (ω : O))).mp hpin
  have hnat' : 2 * k + 2 = 2 * j + 1 := Nat.cast_injective hnat
  omega

end OmegaPowOmegaBoundary

/-! ### 5. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oFive : ONote := ONote.oadd ONote.zero 5 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 (ONote.oadd ONote.zero 2 ONote.zero)
private def oOmega4 : ONote := ONote.oadd oFour 1 ONote.zero
private def oOmega4Add4 : ONote := ONote.oadd oFour 1 oFour
private def oOmega4Add5 : ONote := ONote.oadd oFour 1 oFive
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaAddOmega : ONote := ONote.oadd oOmega 1 oOmega
private def oOmegaPowOmegaAddOmegaAdd1 : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaAddOmegaAdd2 : ONote := ONote.oadd oOmega 1 oOmegaAdd2

/-- Kernel-verified `R1Calculator` checks at `ω⁴` and `ω^ω`:
- pure `R₁` has `endpoint (ω⁴) = ω⁴ + 4` (`intervalCheck` true at `+4`, false at `+5`),
  whereas `SubtleOmega.Fact` reaches `ω⁴ + 8` via odd triples `+1, +3, +5, +7`;
- pure `R₁` has `endpoint (ω^ω) = ω^ω + ω + 1` (`intervalCheck` true at `+ω+1`, false at `+ω+2`),
  whereas `SubtleOmega.Fact` has an infinite 2-spaced odd ladder across `ω^ω + k` (`k < ω`). -/
theorem r1check_omega4_and_omegaPowOmega :
    endpoint oOmega4 = oOmega4Add4 ∧
    intervalCheck ⟨oOmega4, by decide⟩ ⟨oOmega4Add4, by decide⟩ = true ∧
    intervalCheck ⟨oOmega4, by decide⟩ ⟨oOmega4Add5, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaAddOmegaAdd1 ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmega, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd2, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers

#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.blockSpec_all
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.nontrivial_fact_lt_omega_pow_bound
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.noCrossing_omega_pow
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.fact_omega_pow_valid
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.fact_omega_pow_triple_odd
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.fact_omega_pow_head_le
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.fact_omega_pow_head_classify
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.not_fact_omega_pow_triple_even
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.noCrossing_omega_pow_add
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.omega_pow_le_copy_zero
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.omega_pow_add_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.covers_omega_pow_add_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.noCrossing_omega_pow_omega
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.omega_pow_omega_le_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.covers_omega_pow_omega_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.next_eq_stageOneI_of_le_omega_pow_omega
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.exists_omega_pow_omega_le_failing_threshold_of_not_covers_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.fact_omega_pow_omega_valid
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.fact_omega_pow_omega_triple_odd
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.fact_omega_pow_omega_lt_add_omega_classify
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.not_fact_omega_pow_omega_triple_even
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers.r1check_omega4_and_omegaPowOmega

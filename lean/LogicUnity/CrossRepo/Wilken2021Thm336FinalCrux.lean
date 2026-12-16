import LogicUnity.CrossRepo.Wilken2021Thm336FinalLexMax
/-!
# W20 — The rejection at `γ₂,…,γ_m` from a four-point µ-statement (`MuCrux`)

The hint's second route. Fix consecutive entries `c = γ_{i-1}`, `y = γᵢ`, `w = γ_{i+1}` of
`mts_γ(β₁)` (with `w = β₁` if `i = m`), and suppose `head ts^{y}(β₁) ≤ µ_c`.

* The tail `(γ_{i+1},…,γ_m,β₁)` of `mts` is a `MaxCandidate` above `y` (`muWalk_rebase`,
  `walk_in_loc`, W15 `MuWalk.toMax`). By W15 `maxCandidate_sublist` it lies inside
  `ts^y(β₁)`. Therefore `ts^y(w)` is a prefix of `ts^y(β₁)` with the same first entry
  (Lemma 3.21(2)).
* `MuCrux τ` says: for `c < y` in `E ∩ (τ, τ^∞)` with `y ≤ µ_c`, and `w ∈ P ∩ (y, µ_y]`, if the
  first entry of `ts^y(w)` is `≤ µ_c`, then `w ≤ µ_c`. This is a pure statement about `µ` and
  `ts`. It covers the configuration `γ_{i-1} < γᵢ < β₁^i ≤ µ_{γ_{i-1}} < γ_{i+1} ≤ µ_{γᵢ}`.
  The case `β₁^i = γ_{i+1}` is trivial.
* `w ≤ µ_c` contradicts the least-index choice of `γᵢ` in `mts_γ(γ_{i+1})`
  (`mts_prefix`, `mts_last_iff`, W16 `muEdgeLoc_holds`).

So **`MuCruxAll → MtsRejectAll`**. `MuCrux` follows from the µ-laminarity
`c < y < u ≤ µ_c, u ∈ E, y ∈ loc(u) ⇒ µ_y ≤ µ_c` that the W20 brief proposes, whenever `y`
localizes the first entry `u` of `ts^y(w)`. That laminarity is not proved here.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- **The four-point µ-statement**: inside `µ_c`, the `y`-tracking sequence of `w ≤ µ_y`
cannot start below `µ_c` unless `w ≤ µ_c`. -/
def MuCrux (T : TSOrd) : Prop :=
  ∀ c y w, IsEps c → IsEps y → T < c → c < y → y < w → w < infOp T → IsAddPrincipal w →
    y ≤ muBase T c → w ≤ muBase T y → (tsBase y w).headD 0 ≤ muBase T c → w ≤ muBase T c

def MuCruxAll : Prop := ∀ T, IsE1 T → MuCrux T

/-! ### `mts` is prefix-closed -/

theorem mts_self (t a : TSOrd) : mts t a a = [a] := by
  rw [mts.eq_def, dif_neg]
  rintro ⟨i, h⟩
  have hl : locLen (baseΩ a) a = 0 := locLen_Omega0
  exact Nat.not_lt_zero i (hl ▸ h.1)

theorem mts_prefix (t a : TSOrd) :
    ∀ b P x R, mts t a b = P ++ x :: R → mts t a x = P ++ [x] := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro P x R h
    by_cases ex : ∃ i, MtsEdge t a b i
    · have e : mts t a b = mts t a (loc (baseΩ a) b (Nat.find ex)) ++ [b] := by
        rw [mts.eq_def, dif_pos ex]
      rcases List.eq_nil_or_concat R with hR | ⟨R', b', hR⟩
      · subst hR
        have k : mts t a (loc (baseΩ a) b (Nat.find ex)) ++ [b] = P ++ [x] := by rw [← e, h]
        obtain ⟨_, rfl⟩ := List.append_singleton_inj.mp k
        exact h
      · rw [List.concat_eq_append] at hR
        subst hR
        rw [e] at h
        have k : mts t a (loc (baseΩ a) b (Nat.find ex)) ++ [b] = (P ++ x :: R') ++ [b'] := by
          rw [h]; simp
        obtain ⟨k1, -⟩ := List.append_singleton_inj.mp k
        exact ih _ (Nat.find_spec ex).2.1 P x R' k1
    · have e : mts t a b = [a] := by rw [mts.eq_def, dif_neg ex]
      rw [e] at h
      cases P with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [mts_self]
      | cons p P => simp at h

/-! ### µ-walks -/

theorem muWalk_last {t a : TSOrd} : ∀ {b s}, MuWalk t a b s → s.getLast? = some b := by
  intro b s w
  cases w with
  | start => rfl
  | step => simp

theorem muWalk_pair {t a : TSOrd} : ∀ {b s}, MuWalk t a b s →
    ∀ P x z R, s = P ++ x :: z :: R → x < z ∧ z ≤ muBase t x := by
  intro b s w
  induction w with
  | start =>
    intro P x z R h
    have k := congrArg List.length h
    simp at k
    omega
  | @step x0 b s p h m ih =>
    intro P x z R e
    rcases List.eq_nil_or_concat R with hR | ⟨R', b', hR⟩
    · subst hR
      have e' : s ++ [b] = (P ++ [x]) ++ [z] := by rw [e]; simp
      obtain ⟨e1, rfl⟩ := List.append_singleton_inj.mp e'
      have k := muWalk_last p
      rw [e1, List.getLast?_concat] at k
      obtain rfl := Option.some.inj k
      exact ⟨h, m⟩
    · rw [List.concat_eq_append] at hR
      subst hR
      have e' : s ++ [b] = (P ++ x :: z :: R') ++ [b'] := by rw [e]; simp
      exact ih P x z R' (List.append_singleton_inj.mp e').1

theorem muWalk_suffix {t a : TSOrd} : ∀ {b s}, MuWalk t a b s →
    ∀ P x R, s = P ++ x :: R → MuWalk t x b (x :: R) := by
  intro b s w
  induction w with
  | start =>
    intro P x R h
    cases P with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .start
    | cons p P => simp at h
  | @step x0 b s p h m ih =>
    intro P x R e
    rcases List.eq_nil_or_concat R with hR | ⟨R', b', hR⟩
    · subst hR
      have e' : s ++ [b] = P ++ [x] := by rw [e]
      obtain ⟨_, rfl⟩ := List.append_singleton_inj.mp e'
      exact .start
    · rw [List.concat_eq_append] at hR
      subst hR
      have e' : s ++ [b] = (P ++ x :: R') ++ [b'] := by rw [e]; simp
      obtain ⟨e1, rfl⟩ := List.append_singleton_inj.mp e'
      have k := MuWalk.step (ih P x R' e1) h m
      simpa using k

/-- Move a µ-walk to a higher base `y` (W16 `muBase_between`). -/
theorem muWalk_rebase {T y : TSOrd} (ht : IsE1 T) (ey : IsEps y) (Ty : T < y) :
    ∀ {a b s}, MuWalk T a b s → (∀ z ∈ s.dropLast, IsEps z ∧ y < z ∧ z < infOp T) →
      MuWalk y a b s := by
  intro a b s w
  induction w with
  | start => intro _; exact .start
  | @step x0 b s p h m ih =>
    intro H
    rw [List.dropLast_concat] at H
    have hs : ∀ z ∈ s.dropLast, IsEps z ∧ y < z ∧ z < infOp T :=
      fun z hz => H z (List.dropLast_subset _ hz)
    have hx := H x0 (List.mem_of_getLast? (muWalk_last p))
    refine .step (ih hs) h ?_
    rw [← muBase_between ht ey hx.1 Ty hx.2.1 hx.2.2]
    exact m

/-- A µ-walk in base `y` that ends inside the `y`-localization of `B` lies in it. -/
theorem walk_in_loc {y B : TSOrd} (hy : IsE1 y) (hB : IsTheta0 (baseΩ y) B) :
    ∀ {a z s}, MuWalk y a z s → z ∈ locList y B → z < infOp y → IsAddPrincipal z →
      (∀ x ∈ s.dropLast, IsEps x ∧ y < x) → s ⊆ locList y B := by
  intro a z s w
  induction w with
  | start => intro zm _ _ _ x hx; rw [List.mem_singleton.mp hx]; exact zm
  | @step x0 z s p h m ih =>
    intro zm zu pz H
    rw [List.dropLast_concat] at H
    have xs := List.mem_of_getLast? (muWalk_last p)
    obtain ⟨ex, yx⟩ := H x0 xs
    have xm : x0 ∈ locList y z := muEdgeLoc_holds hy x0 z yx ex h pz zu m
    have xB := locList_sub hy hB zm xm
    have hs : ∀ x ∈ s.dropLast, IsEps x ∧ y < x := fun x hx => H x (List.dropLast_subset _ hx)
    have sub := ih xB (h.trans zu) (epsP₁₉ ex) hs
    intro v hv
    rcases List.mem_append.mp hv with k | k
    · exact sub k
    · rw [List.mem_singleton.mp k]; exact zm

theorem muWalk_mem_ge {t a : TSOrd} : ∀ {b s}, MuWalk t a b s → ∀ x ∈ s, a ≤ x := by
  intro b s w
  induction w with
  | start => intro x hx; rw [List.mem_singleton.mp hx]
  | @step x0 b s p h _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with k | k
    · exact ih x k
    · rw [List.mem_singleton.mp k]; exact (muWalk_ge p).trans h.le

/-! ### The reduction -/

/-- **The rejection at `γ₂,…,γ_m` from `MuCrux`.** -/
theorem reject_of_crux {T g b : TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g) (gb : g < b)
    (pb : IsAddPrincipal b) (mb : IsMultPrincipal b) (bu : b < infOp T)
    (hc : CovPath T g b (mts T g b)) (H : MuCrux T) : MtsReject T g b := by
  intro P c y Q hm hQ
  by_contra hle
  rw [not_lt] at hle
  have hg : IsE1 g := .inr eg
  have gu : g < infOp T := gb.trans bu
  have bu' : b < infOp g := by rw [infOp_of_between ht eg Tg gu]; exact bu
  have hb : IsTheta0 (baseΩ g) b := evalTheta hg pb gb.le bu'
  obtain ⟨M, yM, eM, _, hyM, yMb, bmM, _, _, _, Mb, hR⟩ := mts_split ht eg Tg gb pb bu hc
  have RM : RefEnd T M yM := by simpa using hR [] (by simpa using RefEnd.first Tg eg gu)
  have WM : MuWalk T g b (mts T g b) := ((covPath_iff hg hb).mp hc).2
  obtain ⟨w, Q'', rfl⟩ := List.exists_cons_of_ne_nil hQ
  -- the edges `c → y → w`
  obtain ⟨cy, ymu⟩ := muWalk_pair WM P c y (w :: Q'') hm
  obtain ⟨yw, wmu⟩ := muWalk_pair WM (P ++ [c]) y w Q'' (by rw [hm]; simp)
  -- the body `M = P ++ c :: y :: Q3`, where `w :: Q'' = Q3 ++ [β₁]`
  obtain ⟨Q3, hQ3, hM3⟩ : ∃ Q3, w :: Q'' = Q3 ++ [b] ∧ M = P ++ c :: y :: Q3 := by
    rcases List.eq_nil_or_concat (w :: Q'') with h | ⟨Q3, b0, h⟩
    · simp at h
    · rw [List.concat_eq_append] at h
      have k : M ++ [b] = (P ++ c :: y :: Q3) ++ [b0] := by rw [← eM, hm, h]; simp
      obtain ⟨k1, rfl⟩ := List.append_singleton_inj.mp k
      exact ⟨Q3, h, k1⟩
  have Ec := RefEnd.all_eps RM
  have Fc := RM.facts.2.2.2.2
  have cM : c ∈ M := by rw [hM3]; simp
  have yM' : y ∈ M := by rw [hM3]; simp
  have ec := Ec c cM
  have ey := Ec y yM'
  have Tc := (Fc c cM).1
  have yu := (Fc y yM').2
  have tailM : ∀ z ∈ (w :: Q'').dropLast, z ∈ M := by
    intro z hz
    rw [hQ3, List.dropLast_concat] at hz
    rw [hM3]; simp [hz]
  have wb : w ≤ b := covPath_le hg hc hb w (by rw [hm]; simp)
  have wu : w < infOp T := wb.trans_lt bu
  have pw : IsAddPrincipal w ∧ IsMultPrincipal w := by
    cases Q3 with
    | nil =>
      have k : w = b := by simp at hQ3; exact hQ3.1
      rw [k]; exact ⟨pb, mb⟩
    | cons q Q4 =>
      simp only [List.cons_append, List.cons.injEq] at hQ3
      have ew := Ec w (by rw [hM3, hQ3.1]; simp)
      exact ⟨epsP₁₉ ew, epsMult₁₉ ew⟩
  -- the tail is a `MaxCandidate` above `y`, hence inside `ts^y(β₁)`
  have hy : IsE1 y := .inr ey
  have yb : y < b := yw.trans_le wb
  have byu : b < infOp y := by rw [infOp_of_between ht ey (Tc.trans cy) yu]; exact bu
  have hby : IsTheta0 (baseΩ y) b := evalTheta hy pb yb.le byu
  have Wtail : MuWalk T w b (w :: Q'') :=
    muWalk_suffix WM (P ++ [c, y]) w Q'' (by rw [hm]; simp)
  have tailFacts : ∀ z ∈ (w :: Q'').dropLast, IsEps z ∧ y < z ∧ z < infOp T := by
    intro z hz
    have zM := tailM z hz
    refine ⟨Ec z zM, ?_, (Fc z zM).2⟩
    exact yw.trans_le (muWalk_mem_ge Wtail z (List.dropLast_subset _ hz))
  have Wy : MuWalk y w b (w :: Q'') := muWalk_rebase ht ey (Tc.trans cy) Wtail tailFacts
  have bmem : b ∈ locList y b :=
    List.mem_map.mpr ⟨locLen (baseΩ y) b, List.mem_range.mpr (Nat.lt_succ_self _),
      loc_locLen (baseLadder hy) hby⟩
  have sub := walk_in_loc hy hby Wy bmem byu pb (fun z hz => ⟨(tailFacts z hz).1, (tailFacts z hz).2.1⟩)
  have MC := MuWalk.toMax hy hby yw Wy sub
  have SL := maxCandidate_sublist hy hby MC
  have wts : w ∈ tsBase y b := by
    rw [tsBase_mult hy mb yb byu]; exact SL.subset (by simp)
  obtain ⟨r, R, hrR⟩ := List.append_of_mem wts
  have pre := ((lemma_3_21_full hy pb yb.le byu).2.1 mb).2 r w ⟨R, by rw [hrR]; simp⟩
  have hd : (tsBase y w).headD 0 ≤ muBase T c := by
    rw [pre]
    have k : (r ++ [w]).headD 0 = (tsBase y b).headD 0 := by
      rw [hrR]; cases r <;> simp
    rw [k, tsBase_mult hy mb yb byu]
    exact hle
  have wc := H c y w ec ey Tc cy yw wu pw.1 ymu wmu hd
  -- `w ≤ µ_c` contradicts the least-index choice of `y` in `mts_γ(w)`
  have Pw : mts T g w = P ++ [c, y, w] := by
    have k := mts_prefix T g b (P ++ [c, y]) w Q'' (by rw [hm]; simp)
    simpa using k
  have gc : g ≤ c := muWalk_mem_ge WM c (by rw [hm]; simp)
  have wg : g < w := (gc.trans_lt cy).trans yw
  have hwT : IsTheta0 (baseΩ g) w :=
    evalTheta hg pw.1 wg.le (by rw [infOp_of_between ht eg Tg gu]; exact wu)
  by_cases ex : ∃ i, MtsEdge T g w i
  · have ew : mts T g w = mts T g (loc (baseΩ g) w (Nat.find ex)) ++ [w] := by
      rw [mts.eq_def, dif_pos ex]
    rw [Pw] at ew
    have ez : mts T g (loc (baseΩ g) w (Nat.find ex)) = P ++ [c, y] := by
      have k : (P ++ [c, y]) ++ [w] = mts T g (loc (baseΩ g) w (Nat.find ex)) ++ [w] := by
        rw [← ew]; simp
      exact (List.append_singleton_inj.mp k).1.symm
    have zy : loc (baseΩ g) w (Nat.find ex) = y := by
      by_contra hzy
      have hl : (mts T g (loc (baseΩ g) w (Nat.find ex))).getLast? = some y := by rw [ez]; simp
      by_cases q : loc (baseΩ g) w (Nat.find ex) = g ∨
          ∃ i, MtsEdge T g (loc (baseΩ g) w (Nat.find ex)) i
      · have k := mts_last_iff.mpr q
        rw [hl] at k
        exact hzy (Option.some.inj k).symm
      · have e0 : mts T g (loc (baseΩ g) w (Nat.find ex)) = [g] := by
          rw [mts.eq_def, dif_neg (fun h => q (.inr h))]
        rw [ez] at e0
        have k := congrArg List.length e0
        simp at k
    -- `c` is a `γ`-localization point of `w` below its parent
    have Lg := baseLadder hg
    obtain ⟨j, hj, cj⟩ : ∃ j, j ≤ locLen (baseΩ g) w ∧ loc (baseΩ g) w j = c := by
      rcases gc.lt_or_eq with gc' | gc'
      · have mem := muEdgeLoc_holds hg c w gc' ec (cy.trans yw) pw.1
          (by rw [infOp_of_between ht eg Tg gu]; exact wu)
          (by rw [← muBase_between ht eg ec Tg gc' (cy.trans (yw.trans wu))]; exact wc)
        obtain ⟨j, hj, e⟩ := List.mem_map.mp mem
        exact ⟨j, Nat.le_of_lt_succ (List.mem_range.mp hj), e⟩
      · exact ⟨0, Nat.zero_le _, by rw [loc_zero, baseΩ_zero, gc']⟩
    have jl : j < locLen (baseΩ g) w := by
      refine hj.lt_of_ne fun e => ?_
      rw [e, loc_locLen Lg hwT] at cj
      exact absurd (cy.trans yw) (by rw [cj]; exact lt_irrefl _)
    have edge : MtsEdge T g w j := ⟨jl, by rw [cj]; exact cy.trans yw, by rw [cj]; exact wc⟩
    have fj := Nat.find_min' ex edge
    have le : loc (baseΩ g) w (Nat.find ex) ≤ loc (baseΩ g) w j := by
      rcases fj.lt_or_eq with h | h
      · exact (loc_strictMono Lg hwT h hj).le
      · rw [h]
    rw [zy, cj] at le
    exact absurd cy (not_lt.mpr le)
  · have e0 : mts T g w = [g] := by rw [mts.eq_def, dif_neg ex]
    rw [Pw] at e0
    have k := congrArg List.length e0
    simp at k

/-- `MuCruxAll` gives the rejection hypothesis of `core_rest42_of_reject`. -/
theorem rejectAll_of_crux (H : MuCruxAll) : MtsRejectAll :=
  fun T _ _ ht eg Tg gb mb pb bu hc => reject_of_crux ht eg Tg gb pb mb bu hc (H T ht)

#print axioms mts_self
#print axioms mts_prefix
#print axioms muWalk_last
#print axioms muWalk_pair
#print axioms muWalk_suffix
#print axioms muWalk_rebase
#print axioms walk_in_loc
#print axioms muWalk_mem_ge
#print axioms reject_of_crux
#print axioms rejectAll_of_crux
end LogicUnity.CrossRepo.Wilken2021

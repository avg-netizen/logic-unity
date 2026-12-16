import LogicUnity.CrossRepo.Wilken2021Thm336FinalCase
/-!
# W20 — The rejection at `γ₂,…,γ_m` from Lemma 3.29(3) (lex-maximality of `mts`)

[59] Thm. 3.20 case 4.2 argues: if `β₁^i := head ts^{γᵢ}(β₁) ≤ µ_{γ_{i-1}}`, then
`γ↾_{i-1}⌢ts^{γᵢ}(β₁)` is a µ-covering from `γ` to `β₁` that is lexicographically above
`mts_γ(β₁)`, contradicting Lemma 3.7(3) of [59] (= Lemma 3.29(3) of [Wilken 2021]).

This module formalizes that argument:

* `MtsLexMax t γ β`: every µ-covering (`CovPath`) from `γ` to `β` is `≤lex mts_γ(β)`. This is
  the "lexicographically maximal" clause of Lemma 3.29(3).
* `maxCand_extend`: a `MaxCandidate` above `γᵢ` (a `γᵢ`-localization chain, e.g.
  `ts^{γᵢ}(β₁)`) lies in the `γ`-localization of `β₁`, via W16 `muEdgeLoc_holds` and `loc_loc`.
  It extends every µ-walk from `γ` that enters it by a µ-edge (`muBase_between`).
* **`reject_of_lexMax`**: `MtsLexMax` gives `MtsReject`, so `MtsLexMaxAll` gives `MtsRejectAll`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- **Lemma 3.29(3), lex-maximality** ([59] Lemma 3.7(3)): `mts_γ(β)` is the lexicographically
maximal µ-covering from `γ` to `β`. -/
def MtsLexMax (t g b : TSOrd) : Prop :=
  ∀ s, CovPath t g b s → s = mts t g b ∨ SeqLexLT s (mts t g b)

/-- `MtsLexMax` wherever `mts_γ(β)` reaches `β ∈ M`. -/
def MtsLexMaxAll : Prop :=
  ∀ T g b, IsE1 T → IsEps g → T < g → g < b → IsMultPrincipal b → IsAddPrincipal b →
    b < infOp T → CovPath T g b (mts T g b) → MtsLexMax T g b

/-- The localization of a localization point is an initial segment. -/
theorem locList_sub {g B z : TSOrd} (hg : IsE1 g) (hB : IsTheta0 (baseΩ g) B)
    (hz : z ∈ locList g B) : locList g z ⊆ locList g B := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
  obtain ⟨len, eq⟩ := loc_loc (baseLadder hg) hB hi'
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
  rw [len] at hj
  have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), (eq j hj').symm⟩

/-- A reference chain starting at `g` is a µ-walk from `g`. -/
theorem refEnd_muWalk' {T : TSOrd} : ∀ {s a}, RefEnd T s a → ∀ g, s.head? = some g →
    MuWalk T g a s := by
  intro s a R
  induction R with
  | @first a _ _ _ =>
    intro g hg
    simp only [List.head?_cons, Option.some.injEq] at hg
    subst hg
    exact .start
  | @step s a b R ab _ _ bm ih =>
    intro g hg
    obtain ⟨z, w, rfl⟩ := List.exists_cons_of_ne_nil R.ne_nil
    exact .step (ih g (by simpa using hg)) ab bm

theorem maxCandidate_head {t : TSOrd} :
    ∀ {b s}, MaxCandidate t b s → s ≠ [] ∧ ∀ h ∈ s.head?, t < h := by
  intro b s p
  induction p with
  | single h =>
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact h
  | step _ _ _ ih =>
    obtain ⟨ne, hh⟩ := ih
    obtain ⟨z, w, rfl⟩ := List.exists_cons_of_ne_nil ne
    exact ⟨by simp, fun x hx => hh x (by simpa using hx)⟩

theorem muWalk_ge {T a : TSOrd} : ∀ {b s}, MuWalk T a b s → a ≤ b := by
  intro b s w
  induction w with
  | start => exact le_rfl
  | step _ h _ ih => exact ih.trans h.le

theorem head_append_cons (P : List TSOrd) (c : TSOrd) (w : List TSOrd) :
    (P ++ c :: w).head? = (P ++ [c]).head? := by
  cases P <;> simp

/-- **A `γᵢ`-localization chain inside the `γ`-localization of `B`**, extending µ-walks from `γ`. -/
theorem maxCand_extend {T g y B : TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g)
    (ey : IsEps y) (gy : g < y) (hB : IsTheta0 (baseΩ g) B) (Bu : B < infOp T) :
    ∀ {z s}, MaxCandidate y z s → IsTheta0 (baseΩ y) z → z ∈ locList g B → z ≤ B →
      (∀ w ∈ s, w ∈ locList g B) ∧
      ∀ pre z0, MuWalk T g z0 pre → (∀ h ∈ s.head?, z0 < h ∧ h ≤ muBase T z0) →
        MuWalk T g z (pre ++ s) := by
  have hg : IsE1 g := .inr eg
  have hy : IsE1 y := .inr ey
  have Ty : T < y := Tg.trans gy
  intro z s p
  induction p with
  | @single z yz =>
    intro _ zm _
    refine ⟨fun w hw => by rw [List.mem_singleton.mp hw]; exact zm, fun pre z0 W h => ?_⟩
    obtain ⟨h1, h2⟩ := h z (by simp)
    exact .step W h1 h2
  | @step z i s hi hm p ih =>
    intro hz zm zB
    have Ly := baseLadder hy
    have i1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · exfalso
        subst h0
        rw [loc_zero, baseΩ_zero] at p
        cases p with
        | single h => exact lt_irrefl _ h
        | step h =>
          have hl : locLen (baseΩ y) y = 0 := locLen_Omega0
          rw [hl] at h
          exact Nat.not_lt_zero _ h
      · exact h0
    obtain ⟨ex, yx⟩ := loc_pos_eps hy hz i1 hi
    have xz := loc_lt_of_lt_locLen Ly hz hi
    have zu : z < infOp T := zB.trans_lt Bu
    have xu : loc (baseΩ y) z i < infOp T := xz.trans zu
    have muT : muBase T (loc (baseΩ y) z i) = muBase y (loc (baseΩ y) z i) :=
      muBase_between ht ey ex Ty yx xu
    have muG : muBase T (loc (baseΩ y) z i) = muBase g (loc (baseΩ y) z i) :=
      muBase_between ht eg ex Tg (gy.trans yx) xu
    have pz : IsAddPrincipal z := ⟨hz.2.1, ne_of_gt ((zero_lt_one.trans (one_lt_of_eps ey)).trans_le
      (by have k := hz.2.2.1; rwa [baseΩ_zero] at k))⟩
    have zug : z < infOp g := by rw [infOp_of_between ht eg Tg (gy.trans_le
      (by have k := hz.2.2.1; rwa [baseΩ_zero] at k) |>.trans zu)]; exact zu
    have xmem : loc (baseΩ y) z i ∈ locList g z :=
      muEdgeLoc_holds hg _ z (gy.trans yx) ex xz pz zug (by rw [← muG, muT]; exact hm)
    have xmB := locList_sub hg hB zm xmem
    obtain ⟨IH1, IH2⟩ := ih (loc_isTheta0 Ly hz i1) xmB (xz.le.trans zB)
    refine ⟨fun w hw => ?_, fun pre z0 W h => ?_⟩
    · rcases List.mem_append.mp hw with k | k
      · exact IH1 w k
      · rw [List.mem_singleton.mp k]; exact zm
    · have ne : s ≠ [] := (maxCandidate_head p).1
      have h' : ∀ h ∈ s.head?, z0 < h ∧ h ≤ muBase T z0 := by
        intro x hx; apply h
        obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil ne
        simpa using hx
      have W' := IH2 pre z0 W h'
      have k := MuWalk.step W' xz (by rw [muT]; exact hm)
      simpa using k

/-- **The rejection at `γ₂,…,γ_m` from lex-maximality** ([59] Thm. 3.20 case 4.2, "Firstly"). -/
theorem reject_of_lexMax {T g b : TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g) (gb : g < b)
    (pb : IsAddPrincipal b) (bu : b < infOp T) (hc : CovPath T g b (mts T g b))
    (H : MtsLexMax T g b) : MtsReject T g b := by
  intro P c y Q hm hQ
  by_contra hle
  rw [not_lt] at hle
  have hg : IsE1 g := .inr eg
  have gu : g < infOp T := gb.trans bu
  have bu' : b < infOp g := by rw [infOp_of_between ht eg Tg gu]; exact bu
  have hb : IsTheta0 (baseΩ g) b := evalTheta hg pb gb.le bu'
  obtain ⟨M, yM, eM, hM, _, _, _, _, _, _, Mb, hR⟩ := mts_split ht eg Tg gb pb bu hc
  -- `y` is an interior entry: `M = P ++ c :: y :: Q'`
  obtain ⟨Q', bb, hQ'⟩ : ∃ Q' bb, Q = Q' ++ [bb] := by
    rcases List.eq_nil_or_concat Q with h | ⟨Q', bb, h⟩
    · exact absurd h hQ
    · exact ⟨Q', bb, by rw [h, List.concat_eq_append]⟩
  have hMe : M = P ++ c :: y :: Q' := by
    rw [eM, hQ'] at hm
    have k : M ++ [b] = (P ++ c :: y :: Q') ++ [bb] := by rw [hm]; simp
    exact (List.append_singleton_inj.mp k).1
  have RM : RefEnd T M yM := by simpa using hR [] (by simpa using RefEnd.first Tg eg gu)
  rw [hMe] at RM
  obtain ⟨e1, R1⟩ := RM.prefix (P ++ [c, y]) Q' (by simp) (by simp)
  have R1' : RefEnd T ((P ++ [c]) ++ [y]) e1 := by simpa using R1
  have ye1 : y = e1 := by
    have k := R1'.facts.1
    rw [List.getLast?_concat] at k
    exact Option.some.inj k
  subst ye1
  obtain ⟨_, ty, ey, yu, _⟩ := R1'.facts
  obtain ⟨e2, Rc, cy, _, _, _⟩ := R1'.snoc_inv (by simp)
  have ce2 : c = e2 := by
    have k := Rc.facts.1
    rw [List.getLast?_concat] at k
    exact Option.some.inj k
  subst ce2
  have yb : y < b := Mb y (by rw [hMe]; simp)
  have hPc : (P ++ [c]).head? = some g := by
    rw [← head_append_cons P c (y :: Q'), ← hMe]; exact hM
  have Wc : MuWalk T g c (P ++ [c]) := refEnd_muWalk' Rc g hPc
  have gy : g < y := (muWalk_ge Wc).trans_lt cy
  have hy1 : IsE1 y := .inr ey
  have byu : b < infOp y := by rw [infOp_of_between ht ey ty yu]; exact bu
  have hby : IsTheta0 (baseΩ y) b := evalTheta hy1 pb yb.le byu
  have MC := (tsMult_maxCov hy1 hby yb).1
  obtain ⟨u0, u', hu⟩ : ∃ u0 u', tsMult y b = u0 :: u' := by
    cases h : tsMult y b with
    | nil => exact absurd h (tsMult_ne_nil y b)
    | cons u0 u' => exact ⟨u0, u', rfl⟩
  have yu0 : y < u0 := (maxCandidate_head MC).2 u0 (by rw [hu]; simp)
  rw [hu] at hle MC
  simp only [List.headD_cons] at hle
  have bmem : b ∈ locList g b :=
    List.mem_map.mpr ⟨locLen (baseΩ g) b, List.mem_range.mpr (Nat.lt_succ_self _),
      loc_locLen (baseLadder hg) hb⟩
  obtain ⟨mem, ext⟩ := maxCand_extend ht eg Tg ey gy hb bu MC hby bmem le_rfl
  have W := ext (P ++ [c]) c Wc (by
    intro h hh
    obtain rfl : u0 = h := by simpa using hh
    exact ⟨cy.trans yu0, hle⟩)
  have sub : P ++ [c] ++ u0 :: u' ⊆ locList g b := by
    intro w hw
    rcases List.mem_append.mp hw with k | k
    · have k' : w ∈ mts T g b := by
        rw [hm]
        rcases List.mem_append.mp k with k | k
        · exact List.mem_append_left _ k
        · rw [List.mem_singleton.mp k]; simp
      exact (hc.sublist hg hb).subset k'
    · exact mem w k
  have C := W.toCov hg hb sub
  have lt : SeqLexLT (mts T g b) (P ++ [c] ++ u0 :: u') := by
    rw [hm]
    have k := SeqLexLT.mid (P ++ [c]) yu0 Q u'
    simpa using k
  rcases H _ C with e | e
  · rw [e] at lt; exact SeqLexLT.irrefl _ lt
  · exact SeqLexLT.irrefl _ (SeqLexLT.trans e lt)

/-- `MtsLexMaxAll` gives the rejection hypothesis of `core_rest42_of_reject`. -/
theorem rejectAll_of_lexMaxAll (H : MtsLexMaxAll) : MtsRejectAll :=
  fun T g b ht eg Tg gb mb pb bu hc =>
    reject_of_lexMax ht eg Tg gb pb bu hc (H T g b ht eg Tg gb mb pb bu hc)

#print axioms locList_sub
#print axioms refEnd_muWalk'
#print axioms maxCandidate_head
#print axioms muWalk_ge
#print axioms head_append_cons
#print axioms maxCand_extend
#print axioms reject_of_lexMax
#print axioms rejectAll_of_lexMaxAll
end LogicUnity.CrossRepo.Wilken2021

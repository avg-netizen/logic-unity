import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevRec

/-!
# Truth in the constructible levels as a recursion on ordinals

Names for the elements of the levels are ordinals below a closed D: the number of (γ, (e, p)) names the set of the elements c
of level γ that satisfy the code e with the tuple p. `Rl γ e w`: the code e is true in level γ at the tuple w. A tuple
(a₀, …, aₘ) is ((…(p, a₀), …), aₘ).

A code e is the number of ((e₁, e₂), k). The number k says what e does. 1, 2: membership between the last two entries, in the
two directions; 3: equality of the last two entries; 4: the predicate for the last entry; 5: implication; 6: all; 7: forget
the last entry; 8: forget the last entry but one.

`step`: truth for the pair (β, e) from truth for the pairs before. `step_def`: its definability over the levels of T.
`truth_num`: all values have numbers.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section Clauses
variable (N : Set (Set Ordinal.{u})) (D eo : Ordinal.{u}) (Rl : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop)

/-- c, of a level below that of a, is an element of a. -/
def In1 (a c : Ordinal.{u}) : Prop := Rl (pi1 a) (pi1 (pi2 a)) (pr (pi2 (pi2 a)) c)

/-- c is an element of a, for names c below level m and a up to level m. -/
def MemC (m c a : Ordinal.{u}) : Prop :=
  (pi1 a = m ∧ In1 Rl a c) ∨ (pi1 a < m ∧ Rl m (pr 0 1) (pr (pr 0 c) a))

/-- a and b name the same set. -/
def EqN (a b : Ordinal.{u}) : Prop := ∀ c, c < D → pi1 c < max (pi1 a) (pi1 b) →
  (MemC Rl (max (pi1 a) (pi1 b)) c a ↔ MemC Rl (max (pi1 a) (pi1 b)) c b)

/-- The set with the name a is an element of the set with the name b. -/
def MemN (a b : Ordinal.{u}) : Prop := ∃ c, c < D ∧ pi1 c < pi1 b ∧ In1 Rl b c ∧ EqN D Rl a c

/-- The name of an ordinal; eo is the code for "is an ordinal". -/
noncomputable def nm (o : Ordinal.{u}) : Ordinal.{u} := pr o (pr eo 0)

/-- The ordinals in the set with the name a. -/
def OrdN (a : Ordinal.{u}) : Set Ordinal.{u} := {o | o < D ∧ o < pi1 a ∧ In1 Rl a (nm eo o)}

/-- All elements of the set with the name a are ordinals. -/
def OnlyN (a : Ordinal.{u}) : Prop := ∀ c, c < D → pi1 c < pi1 a → In1 Rl a c →
  ∃ o, o < pi1 a ∧ EqN D Rl c (nm eo o)

/-- Truth of the code e over the names below level b. -/
def Clause (b e w : Ordinal.{u}) : Prop :=
  (pi2 e = 1 ∧ pi1 (pi2 (pi1 w)) < b ∧ pi1 (pi2 w) < b ∧ MemN D Rl (pi2 (pi1 w)) (pi2 w)) ∨
  (pi2 e = 2 ∧ pi1 (pi2 (pi1 w)) < b ∧ pi1 (pi2 w) < b ∧ MemN D Rl (pi2 w) (pi2 (pi1 w))) ∨
  (pi2 e = 3 ∧ pi1 (pi2 (pi1 w)) < b ∧ pi1 (pi2 w) < b ∧ EqN D Rl (pi2 (pi1 w)) (pi2 w)) ∨
  (pi2 e = 4 ∧ pi1 (pi2 w) < b ∧ OrdN D eo Rl (pi2 w) ∈ N ∧ OnlyN D eo Rl (pi2 w)) ∨
  (pi2 e = 5 ∧ (Rl b (pi1 (pi1 e)) w → Rl b (pi2 (pi1 e)) w)) ∨
  (pi2 e = 6 ∧ ∀ a, a < D → pi1 a < b → Rl b (pi1 (pi1 e)) (pr w a)) ∨
  (pi2 e = 7 ∧ Rl b (pi1 (pi1 e)) (pi1 w)) ∨
  (pi2 e = 8 ∧ Rl b (pi1 (pi1 e)) (pr (pi1 (pi1 w)) (pi2 w)))

end Clauses

/-- A set of ordinals as a relation of three arguments. -/
def tri (A : Set Ordinal.{u}) (m e w : Ordinal.{u}) : Prop := pr (pr m e) w ∈ A

/-- **The step.** -/
def step (N : Set (Set Ordinal.{u})) (D eo x : Ordinal.{u}) (A : Set Ordinal.{u}) : Set Ordinal.{u} :=
  {w | Clause N D eo (tri A) (pi1 x) (pi2 x) w}

section Definable
variable {N : Set (Set Ordinal.{u})} {D eo d : Ordinal.{u}}

/-- **The step is definable** over a closed limit of closed ordinals above D. -/
theorem step_def (he : eo < D) (hDd : D < d) (hd : Closed d) (lim : ∀ x < d, ∃ c, x < c ∧ c < d ∧ Closed c) :
    Dt N d 3 fun v => (v 2).1 ∈ step N D eo (v 0).1 (T N (v 1).1) := by
  have h0 : (0 : Ordinal.{u}) < d := hd.zero
  have hk (k : ℕ) : (k : Ordinal.{u}) < d := by simpa using hd.nat hd.zero k
  have h1 : (1 : Ordinal.{u}) < d := by simpa using hk 1
  have h2 : (2 : Ordinal.{u}) < d := by simpa using hk 2
  have h3 : (3 : Ordinal.{u}) < d := by simpa using hk 3
  have h4 : (4 : Ordinal.{u}) < d := by simpa using hk 4
  have h5 : (5 : Ordinal.{u}) < d := by simpa using hk 5
  have h6 : (6 : Ordinal.{u}) < d := by simpa using hk 6
  have h7 : (7 : Ordinal.{u}) < d := by simpa using hk 7
  have h8 : (8 : Ordinal.{u}) < d := by simpa using hk 8
  have hed : eo < d := he.trans hDd
  have ords : Dt N d 2 fun v => OrdN D eo (tri (T N (v 0).1)) (v 1).1 ∈ N := by
    have : Dt N d 2 fun v => ∃ b, b < d ∧ T N b ∈ N ∧ ∀ o, o < d → (o ∈ T N b ↔
        o < D ∧ o < pi1 (v 1).1 ∧ In1 (tri (T N (v 0).1)) (v 1).1 (nm eo o)) := by
      unfold In1 tri nm
      dfn hd
    refine this.congr fun v => ?_
    obtain ⟨c, c1, c2, c3⟩ := lim _ (max_lt (max_lt hDd (v 0).2) (v 1).2)
    obtain ⟨c', c4, c5, c6⟩ := lim _ c2
    have m1 : D < c := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt c1
    have m2 : (v 0).1 < c := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt c1
    have m3 : (v 1).1 < c := (le_max_right _ _).trans_lt c1
    have m4 : (0 : Ordinal.{u}) < c := c3.zero
    have m5 : eo < c := he.trans m1
    have Q : Dt N c 1 fun w => (w 0).1 < D ∧ (w 0).1 < pi1 (v 1).1 ∧
        In1 (tri (T N (v 0).1)) (v 1).1 (nm eo (w 0).1) := by
      unfold In1 tri nm
      dfn c3
    obtain ⟨b, b1, b2⟩ := Dt.num c3 c6 c4 (Q := fun o => o < D ∧ o < pi1 (v 1).1 ∧
        In1 (tri (T N (v 0).1)) (v 1).1 (nm eo o)) Q
    have b3 : T N b = OrdN D eo (tri (T N (v 0).1)) (v 1).1 := by
      rw [b2]; ext o
      exact ⟨fun k => k.2, fun k => ⟨k.1.trans m1, k⟩⟩
    constructor
    · intro k
      exact ⟨b, b1.trans c5, by rw [b3]; exact k, fun o _ => by rw [b3]; exact Iff.rfl⟩
    · rintro ⟨b', hb', k1, k2⟩
      have : T N b' = OrdN D eo (tri (T N (v 0).1)) (v 1).1 := T_ext (b1.trans c5) hb' b3.symm fun q hq => k2 q hq
      rwa [this] at k1
  have ords' {n : ℕ} {f g : (Fin n → Iio d) → Ordinal.{u}} (hf : Fnc N d n f) (hg : Fnc N d n g) :
      Dt N d n fun v => OrdN D eo (tri (T N (f v))) (g v) ∈ N :=
    Dt.sub2 (R := fun x y => OrdN D eo (tri (T N x)) y ∈ N) ords hf hg
  have main : Dt N d 3 fun v => Clause N D eo (tri (T N (v 1).1)) (pi1 (v 0).1) (pi2 (v 0).1) (v 2).1 := by
    unfold Clause OnlyN MemN EqN MemC In1 tri nm
    dfn hd
    exact ords' (.proj _ fun _ => rfl) (Fnc.pi2 hd (.proj _ fun _ => rfl))
  exact main

end Definable

/-! ### The recursion -/

section Truth
variable (N : Set (Set Ordinal.{u})) (D eo : Ordinal.{u})

/-- **Truth of codes.** -/
def Tru (b e w : Ordinal.{u}) : Prop := w ∈ Val D (step N D eo) (pr b e)

variable {N D eo}

theorem truth_num (hc : Closed D) (he : eo < D) {E : Ordinal.{u}} {s : Ordinal.{u} → Ordinal.{u}} (R : Room D E s)
    {x : Ordinal.{u}} (hx : x < D) : ∃ b < s (rk D x + 1), T N b = Upto D (step N D eo) x :=
  upto_num hc R (fun _ h1 h2 => step_def he h1 h2.1 h2.2) x hx

theorem bef_pr {a b c d : Ordinal.{u}} : Bef (pr a b) (pr c d) ↔ a < c ∨ a = c ∧ b < d := by
  simp only [Bef, pi1_pr, pi2_pr]

theorem tri_upto (hc : Closed D) {m e w b e' : Ordinal.{u}} (hm : m < D) (he : e < D) (h : m < b ∨ m = b ∧ e < e') :
    tri (Upto D (step N D eo) (pr b e')) m e w ↔ Tru N D eo m e w := by
  rw [tri, mem_upto, bef_pr]
  exact ⟨fun k => k.2.2, fun k => ⟨hc.pr hm he, h, k⟩⟩

theorem tru_lt {b e w : Ordinal.{u}} (h : Tru N D eo b e w) : w < D := by
  rw [Tru, Val_eq] at h; exact h.1

theorem pi1_bd {a : Ordinal.{u}} (h : a < D) : pi1 a < D := (pi1_le a).trans_lt h
theorem pi2_bd {a : Ordinal.{u}} (h : a < D) : pi2 a < D := (pi2_le a).trans_lt h

theorem one_bd (hc : Closed D) : (1 : Ordinal.{u}) < D := by simpa using hc.nat hc.zero 1

theorem in1_congr (hc : Closed D) {a c b e : Ordinal.{u}} (ha : a < D) (h : pi1 a < b) :
    In1 (tri (Upto D (step N D eo) (pr b e))) a c ↔ In1 (Tru N D eo) a c :=
  tri_upto hc (pi1_bd ha) (pi1_bd (pi2_bd ha)) (.inl h)

theorem eqN_congr (hc : Closed D) {a a' b e : Ordinal.{u}} (ha : a < D) (ha' : a' < D) (h : pi1 a < b) (h' : pi1 a' < b) :
    EqN D (tri (Upto D (step N D eo) (pr b e))) a a' ↔ EqN D (Tru N D eo) a a' := by
  have key (x : Ordinal.{u}) (hx : x < D) (hb : pi1 x < b) (m c) (hm : m < b) (hmD : m < D) :
      MemC (tri (Upto D (step N D eo) (pr b e))) m c x ↔ MemC (Tru N D eo) m c x := by
    unfold MemC
    rw [in1_congr hc hx hb, tri_upto hc hmD (hc.pr hc.zero (one_bd hc)) (.inl hm)]
  have m1 := max_lt h h'
  have m2 := max_lt (pi1_bd ha) (pi1_bd ha')
  refine forall_congr' fun c => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [key a ha h _ _ m1 m2, key a' ha' h' _ _ m1 m2]

theorem memN_congr (hc : Closed D) {a a' b e : Ordinal.{u}} (ha : a < D) (ha' : a' < D) (h : pi1 a < b)
    (h' : pi1 a' < b) : MemN D (tri (Upto D (step N D eo) (pr b e))) a a' ↔ MemN D (Tru N D eo) a a' := by
  refine exists_congr fun c => and_congr_right fun hcD => and_congr_right fun l => ?_
  rw [in1_congr hc ha' h', eqN_congr hc ha hcD h (l.trans h')]

/-- The code with the number k and the parts e₁, e₂. -/
noncomputable def cd (k : ℕ) (e1 e2 : Ordinal.{u}) : Ordinal.{u} := pr (pr e1 e2) k

theorem cd_lt (hc : Closed D) (k : ℕ) {e1 e2 : Ordinal.{u}} (h1 : e1 < D) (h2 : e2 < D) : cd k e1 e2 < D :=
  hc.pr (hc.pr h1 h2) (by simpa using hc.nat hc.zero k)

/-- **What truth is.** e is any ordinal below D that is the number of a pair. -/
theorem tru_iff (hc : Closed D) (ho : eo < D) {b e w : Ordinal.{u}} (hb : b < D) (he : e < D) (hl : Lim e) (hw : w < D) :
    Tru N D eo b e w ↔ Clause N D eo (Tru N D eo) b e w := by
  have w1 := pi1_bd hw
  have w2 := pi2_bd hw
  have w3 := pi2_bd w1
  have w4 := pi1_bd w1
  have e1 := pi1_lt hl
  have e2 : pi1 (pi1 e) < e := (pi1_le _).trans_lt e1
  have e3 : pi2 (pi1 e) < e := (pi2_le _).trans_lt e1
  have p1 (w) := tri_upto (N := N) (eo := eo) (w := w) hc hb (e2.trans he) (.inr ⟨rfl, e2⟩ : b < b ∨ b = b ∧ _)
  have p2 (w) := tri_upto (N := N) (eo := eo) (w := w) hc hb (e3.trans he) (.inr ⟨rfl, e3⟩ : b < b ∨ b = b ∧ _)
  rw [Tru, Val_eq, mem_setOf_eq, step, mem_setOf_eq, pi1_pr, pi2_pr]
  rw [and_iff_right hw]
  unfold Clause
  simp only [p1, p2]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ Iff.rfl)))
  · refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => memN_congr hc w3 w2 h1 h2
  · refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => memN_congr hc w2 w3 h2 h1
  · refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => eqN_congr hc w3 w2 h1 h2
  · refine and_congr_right fun _ => and_congr_right fun h1 => ?_
    refine and_congr (iff_of_eq (congrArg (· ∈ N) ?_)) ?_
    · ext o
      exact and_congr_right fun _ => and_congr_right fun _ => in1_congr hc w2 h1
    · refine forall_congr' fun c => imp_congr_right fun hcD => imp_congr_right fun l => ?_
      rw [in1_congr hc w2 h1]
      refine imp_congr_right fun _ => exists_congr fun o => and_congr_right fun lo => ?_
      exact eqN_congr hc hcD (hc.pr (lo.trans (pi1_bd w2)) (hc.pr ho hc.zero)) (l.trans h1)
        (by rw [nm, pi1_pr]; exact lo.trans h1)

end Truth
end LogicUnity.CrossRepo.MainCoitPart

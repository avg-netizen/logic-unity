import LogicUnity.CrossRepo.RoadFoothillBaseRestCode
import LogicUnity.CrossRepo.RoadFoothillBaseEq
import LogicUnity.CrossRepo.RoadFoothillBaseSize

/-!
# Rule N: the least `α ≤₁ ∞` is the rank of the word 0 3

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.
Rule N, over the ordinals themselves, without marks: `p (x, y) = y + lN x` for powers `y = ω ^ a`, `a ≥ 1`, and `x < y`, where
`lN x = x - ω ^ (log x) * 2` is the rest of `x` behind twice its leading power.

* `Cd`, `name_cd`: costs of ways have codes in a collapse with one constructor, as in `RoadFoothillBaseValue`.
* `count`: from a cost for each power `ω ^ c`, `c ≥ ε₀`, below `α`, that grows as far as it has to, `α` is at most the length of the collapse of F
  nested once more.
* `place_rest`: **the least `α > 0` with `α ≤₁ β` for all `β ≥ α` is the rank of the word 0 3 in lane B's copying system.**
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.RoadFoothillBase.Rest

open Ordinal
open LogicUnity.FoothillSystems
open Jump (Cp ResP Gr)
open Region (refl le trans)
open Free
open Lower.Cov (T2 T2_eq T2_fst T2_snd at_T2 T2_lt par_T2 Pts cG cE cO cM cN h01' h12' h2' hg' cN_arg cN_fst cN_snd cN_lt par_cN par_cN' cE_cO dvd_step)
open RoadFoothillsRule (O pow_mono pow_lt)

abbrev Gε : Type 1 := Set.Iio (ε₀ : O)

noncomputable instance : OrderBot Gε := { bot := ⟨0, epsilon_pos 0⟩, bot_le := fun x => (zero_le : (0 : O) ≤ x.1) }

variable {Λ ζ : O} {X E : Type} [LinearOrder X] [LinearOrder E] (C : Col First.D X E) (P : Pts Gε ζ X)

variable (Λ) in
/-- Codes of costs (`true`) and of exponents (`false`). -/
inductive Cd : Bool → O → E → Prop
  | zero : Cd true 0 (cO C P)
  | step {a ε : O} {y x : E} : ω ^ ε ∣ a → Cd true a y → Cd false ε x → Cd true (a + ω ^ ε) (cN C P x y)
  | lb {r : O} : r < ζ → r < Λ → Cd false r (C.at' (P.lb r))
  | g (d : Gε) : Cd false (Λ + d.1) (cG C P d)
  | str {ρ : O} {u : E} : Cd true ρ u → ρ < ω ^ (Λ + ε₀ + ρ) → Cd false (Λ + ε₀ + ρ) u

variable {C P}

theorem Cd.inv {ν q} (h : Cd Λ C P true ν q) : (ν = 0 ∧ q = cO C P) ∨ ∃ a ε y x, ν = a + ω ^ ε ∧ ω ^ ε ∣ a ∧ Cd Λ C P true a y ∧ Cd Λ C P false ε x ∧
    q = cN C P x y := by
  cases h with
  | zero => exact .inl ⟨rfl, rfl⟩
  | step h1 h2 h3 => exact .inr ⟨_, _, _, _, rfl, h1, h2, h3, rfl⟩

theorem Cd.inv' {ε x} (h : Cd Λ C P false ε x) : (ε < ζ ∧ ε < Λ ∧ x = C.at' (P.lb ε)) ∨ (∃ d : Gε, ε = Λ + d.1 ∧ x = cG C P d) ∨
    ∃ ρ, ε = Λ + ε₀ + ρ ∧ Cd Λ C P true ρ x ∧ ρ < ω ^ ε := by
  cases h with
  | lb h1 h2 => exact .inl ⟨h1, h2, rfl⟩
  | g d => exact .inr (.inl ⟨d, rfl, rfl⟩)
  | str h1 h2 => exact .inr (.inr ⟨_, rfl, h1, h2⟩)

theorem Cd.big {b ν q} (h : Cd Λ C P b ν q) : C.at' P.top < q ∧ (b = true → cE C P < q) := by
  have a0 : C.at' P.a0 < C.at' P.top := h01'.trans (h12'.trans h2')
  induction h with
  | zero => exact ⟨at_T2 C _ h2' |>.trans_le' le_rfl, fun _ => cE_cO⟩
  | step _ _ _ i1 i2 => exact ⟨i2.1.trans (cN_fst (a0.trans i2.1)), fun _ => (i1.2 rfl).trans (cN_snd (a0.trans i2.1))⟩
  | lb h _ => exact ⟨C.at_lt (P.tl _ h), nofun⟩
  | g d => exact ⟨at_T2 C _ (hg' d), nofun⟩
  | str _ _ i => exact ⟨i.1, nofun⟩

theorem Cd.big0 {b ν q} (h : Cd Λ C P b ν q) : C.at' P.a0 < q := (h01'.trans (h12'.trans h2')).trans h.big.1

/-- Exponents. -/
theorem ex_cmp {ε ε' x x'} (h : Cd Λ C P false ε x) (h' : Cd Λ C P false ε' x')
    (IH : ∀ ρ ρ' u u', Cd Λ C P true ρ u → Cd Λ C P true ρ' u' → ρ' < ω ^ ε' → (ρ < ρ' → u < u') ∧ (ρ = ρ' → u = u')) :
    (ε < ε' → x < x') ∧ (ε = ε' → x = x') := by
  have both : ε < ε' → x < x' → (ε < ε' → x < x') ∧ (ε = ε' → x = x') := fun l l' => ⟨fun _ => l', fun e => absurd e l.ne⟩
  have rev : ε' < ε → (ε < ε' → x < x') ∧ (ε = ε' → x = x') := fun l => ⟨fun q => absurd q l.asymm, fun e => absurd e l.ne'⟩
  have o1 : ∀ d, cG C P d < cE C P := fun d => T2_lt C (hg' d) h12' (.inl h01') (at_T2 C _ h12') (at_T2 C _ h12')
  have g1 : ∀ d : Gε, Λ ≤ Λ + d.1 := fun d => le_self_add
  have g2 : ∀ (d : Gε) (ρ : O), Λ + d.1 < Λ + ε₀ + ρ := fun d ρ => ((add_lt_add_iff_left Λ).2 d.2).trans_le le_self_add
  have g3 : ∀ ρ : O, Λ ≤ Λ + ε₀ + ρ := fun ρ => le_self_add.trans le_self_add
  rcases h.inv' with ⟨a1, a2, rfl⟩ | ⟨d, rfl, rfl⟩ | ⟨ρ, rfl, a1, a2⟩ <;>
    rcases h'.inv' with ⟨b1, b2, rfl⟩ | ⟨d', rfl, rfl⟩ | ⟨ρ', rfl, b1, b2⟩
  · exact ⟨fun l => C.at_lt (P.lm _ _ b1 l), fun e => by rw [e]⟩
  · exact both (a2.trans_le (g1 _)) (at_T2 C _ (hg' _))
  · exact both (a2.trans_le (g3 _)) ((at_T2 C _ h12').trans (b1.big.2 rfl))
  · exact rev (b2.trans_le (g1 _))
  · exact ⟨fun l => T2_lt C (hg' _) (hg' _) (.inr ⟨rfl, C.at_lt (P.gm (show d.1 < d'.1 from (add_lt_add_iff_left _).1 l))⟩) (at_T2 C _ (hg' _)) (at_T2 C _ (hg' _)),
      fun e => by rw [Subtype.ext (add_left_cancel e)]⟩
  · exact both (g2 _ _) ((o1 _).trans (b1.big.2 rfl))
  · exact rev (b2.trans_le (g3 _))
  · exact rev (g2 _ _)
  · have := IH ρ ρ' _ _ a1 b1 b2
    exact ⟨fun l => this.1 ((add_lt_add_iff_left _).1 l), fun e => this.2 (add_left_cancel e)⟩

/-- **Greater costs have greater codes**, and equal costs have equal codes. -/
theorem cd_cmp : ∀ ν' ν q q', Cd Λ C P true ν q → Cd Λ C P true ν' q' → (ν < ν' → q < q') ∧ (ν = ν' → q = q') := by
  intro ν'
  induction ν' using WellFoundedLT.induction with
  | ind ν' ih' =>
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro q q' h h'
  have pos : ∀ a ε : O, 0 < a + ω ^ ε := fun a ε => zero_le.trans_lt (lt_step a ε)
  rcases h'.inv with ⟨rfl, rfl⟩ | ⟨a', ε', y', x', rfl, b1, b2, b3, rfl⟩
  · refine ⟨fun l => absurd l not_lt_zero, fun e => ?_⟩
    rcases h.inv with ⟨-, rfl⟩ | ⟨a, ε, y, x, rfl, -⟩
    · rfl
    · exact absurd e (pos _ _).ne'
  have big := b3.big0
  -- a value `≤ a'`
  have low : ν ≤ a' → q < cN C P x' y' := fun l => by
    have := ih' a' (lt_step _ _) ν q y' h b2
    rcases l.lt_or_eq with l | l
    · exact (this.1 l).trans (cN_snd big)
    · rw [this.2 l]; exact cN_snd big
  rcases h.inv with ⟨rfl, rfl⟩ | ⟨a, ε, y, x, rfl, c1, c2, c3, rfl⟩
  · exact ⟨fun _ => low zero_le, fun e => absurd e.symm (pos _ _).ne'⟩
  have X := ex_cmp c3 b3 fun ρ ρ' u u' k k' l => ih' ρ' (l.trans_le le_add_self) ρ u u' k k'
  constructor
  · intro l
    rcases star l.le with k | k | k
    · exact low k
    · exact cN_lt c3.big0 (X.1 k) ((ih a (lt_step _ _) y _ c2 h').1 ((lt_step _ _).trans l))
    · exact absurd k.2 l.ne
  · intro e
    have ee : ε = ε' := by
      rcases star e.le with k | k | k
      · exact absurd (e ▸ k) (lt_step _ _).not_ge
      · rcases star e.ge with k' | k' | k'
        · exact absurd k' (not_le.2 ((lt_step a _).trans_eq e))
        · exact absurd k k'.asymm
        · exact k'.1.symm
      · exact k.1
    have aa : a = a' := by
      subst ee
      rcases lt_trichotomy a a' with k | k | k
      · exact absurd (dvd_step c1 b1 k) (not_le.2 ((lt_step a' _).trans_eq e.symm))
      · exact k
      · exact absurd (dvd_step b1 c1 k) (not_le.2 ((lt_step a _).trans_eq e))
    rw [X.2 ee, (ih' a' (lt_step _ _) a y y' c2 b2).2 aa]

/-- `top` occurs in each code of a cost. -/
theorem Cd.par_top {b ν q} (h : Cd Λ C P b ν q) : b = true → C.Par P.top q := by
  induction h with
  | zero => exact fun _ => (par_T2 C h2').2 (.inr .pt)
  | step _ _ h3 i1 _ => exact fun _ => par_cN' h3.big0 (i1 rfl)
  | _ => exact nofun

/-- Points below `top`, or for labels below `c`. -/
def Ps (C : Col First.D X E) (P : Pts Gε ζ X) (c : O) (q : E) : Prop := ∀ z, C.Par z q → z ≤ P.top ∨ ∃ r < c, z = P.lb r

theorem Ps.N {c x y} (h : C.at' P.a0 < x) (h1 : Ps C P c x) (h2 : Ps C P c y) : Ps C P c (cN C P x y) := fun z k => by
  rcases par_cN h k with q | q | rfl
  · exact h1 z q
  · exact h2 z q
  · exact .inl (P.h01.trans (P.h12.trans P.h2)).le

/-- Normal form for one more term. -/
theorem Cd.norm {c : O} (ε : O) : ∀ ν q, Cd Λ C P true ν q → Ps C P c q →
    ∃ a y, ω ^ ε ∣ a ∧ ν + ω ^ ε = a + ω ^ ε ∧ Cd Λ C P true a y ∧ Ps C P c y := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro q h hq
  rcases h.inv with ⟨rfl, rfl⟩ | ⟨a, ε₁, y, x, rfl, b1, b2, b3, rfl⟩
  · exact ⟨0, _, dvd_zero _, rfl, h, hq⟩
  · rcases le_or_gt ε ε₁ with l | l
    · have d : (ω : O) ^ ε ∣ ω ^ ε₁ := opow_dvd_opow _ l
      exact ⟨_, _, dvd_add (d.trans b1) d, rfl, h, hq⟩
    · obtain ⟨a', y', c1, c2, c3, c4⟩ := ih a (lt_step _ _) y b2 fun z k => hq z (par_cN' b3.big0 k)
      refine ⟨a', y', c1, ?_, c3, c4⟩
      rw [add_assoc, add_omega0_opow ((opow_lt_opow_iff_right one_lt_omega0).2 l), c2]

/-- A cost lies below the next power. -/
theorem V_lt : ∀ t : Nm, Wf Λ t → V Λ t < ω ^ (Λ + ε₀ + V Λ t)
  | .o, _ => opow_pos _ omega0_pos
  | .pos t π, h => by
    refine isPrincipal_add_omega0_opow _ ((V_lt t h.1).trans_le (opow_le_opow_right omega0_pos ?_)) ((opow_lt_opow_iff_right one_lt_omega0).2 (ex_lt h.2.2.2 _))
    exact add_le_add_right (lt_step _ _).le _
  | .ext t r, h => by
    refine isPrincipal_add_omega0_opow _ ((V_lt t h.1).trans_le (opow_le_opow_right omega0_pos ?_)) ((opow_lt_opow_iff_right one_lt_omega0).2 ?_)
    · exact add_le_add_right (lt_step _ _).le _
    · exact (add_lt_add_iff_left _).2 ((V_lt r h.2).trans_le le_add_self)

/-- **Costs have codes.** -/
theorem name_cd (hζ : ζ ≤ Λ) {c : O} (hc : ω ^ c ≤ ζ) : ∀ t : Nm, Wf Λ t → Lab t c → ∃ q, Cd Λ C P true (V Λ t) q ∧ Ps C P (ω ^ c) q := by
  have key : ∀ {ν ε q x}, Cd Λ C P true ν q → Ps C P (ω ^ c) q → Cd Λ C P false ε x → Ps C P (ω ^ c) x → ∃ q, Cd Λ C P true (ν + ω ^ ε) q ∧ Ps C P (ω ^ c) q := by
    intro ν ε q x h1 h2 h3 h4
    obtain ⟨a, y, c1, c2, c3, c4⟩ := h1.norm ε _ _ h2
    exact ⟨_, c2 ▸ .step c1 c3 h3, h4.N h3.big0 c4⟩
  have pt : ∀ {x y : X}, C.at' x < C.at' y → y ≤ P.top → Ps C P (ω ^ c) (T2 C (C.at' x) (C.at' y)) := fun {x y} l h z k => by
    rcases (par_T2 C l).1 k with q | q <;> rw [C.par_at.1 q]
    · exact .inl ((C.at_lt.lt_iff_lt.1 l).le.trans h)
    · exact .inl h
  intro t
  induction t with
  | o => exact fun _ _ => ⟨_, .zero, pt h2' le_rfl⟩
  | pos t π ih =>
    intro hw hl
    obtain ⟨q, h1, h2⟩ := ih hw.1 hl.1
    have : ∃ x, Cd Λ C P false (ex Λ (some π)) x ∧ Ps C P (ω ^ c) x := by
      rcases π with x | d
      · have xc : x < ω ^ c := hl.2 x rfl
        exact ⟨_, .lb (xc.trans_le hc) ((xc.trans_le hc).trans_le hζ), fun z k => .inr ⟨x, xc, C.par_at.1 k⟩⟩
      · have dε : d < ε₀ := hw.2.2.2.2.1
        exact ⟨_, .g ⟨d, dε⟩, pt (hg' _) (P.gt _).le⟩
    obtain ⟨x, h3, h4⟩ := this
    exact key h1 h2 h3 h4
  | ext t r ih1 ih2 =>
    intro hw hl
    obtain ⟨q, h1, h2⟩ := ih1 hw.1 hl.1
    obtain ⟨x, h3, h4⟩ := ih2 hw.2 hl.2
    exact key h1 h2 (.str h3 (V_lt r hw.2)) h4

/-! ### The count -/

variable (C P) in
/-- Codes for the points that are no powers `ω ^ c`, `c ≥ ε₀`. -/
noncomputable def cL (e : O) : E := T2 C (C.at' P.top) (C.at' (P.lb e))

theorem tl' {e : O} (he : e < ζ) : C.at' P.top < C.at' (P.lb e) := C.at_lt (P.tl e he)

theorem cL_lt {e e' : O} (he' : e' < ζ) (l : e < e') : cL C P e < cL C P e' :=
  T2_lt C (tl' (l.trans he')) (tl' he') (.inr ⟨rfl, C.at_lt (P.lm _ _ he' l)⟩) (at_T2 C _ (tl' he')) (at_T2 C _ (tl' he'))

theorem cL_cd {e ν : O} {q : E} (he : e < ζ) (h : Cd Λ C P true ν q) (ν0 : ν ≠ 0) : cL C P e < q := by
  rcases h.inv with ⟨rfl, -⟩ | ⟨a, ε, y, x, -, -, -, h3, rfl⟩
  · exact absurd rfl ν0
  · have := cN_arg (P := P) (y := y) h3.big0
    exact T2_lt C (tl' he) this (.inl h3.big.1) (at_T2 C _ this) (at_T2 C _ this)

/-- A last term is at most each rest. -/
theorem last_low {a r b e : O} (q : a + r = b + ω ^ e) (r0 : 0 < r) : ω ^ e ≤ r := by
  by_contra k
  have k := not_le.1 k
  rcases le_or_gt a b with w | w
  · obtain ⟨w', rfl⟩ := exists_add_of_le w
    rw [add_assoc] at q
    exact absurd (le_add_self.trans (add_left_cancel q).ge) (not_le.2 k)
  · obtain ⟨w', rfl⟩ := exists_add_of_le w.le
    rw [add_assoc] at q
    have q := add_left_cancel q
    have w1 : w' < ω ^ e := lt_of_lt_of_eq (lt_add_of_pos_right _ r0) q
    exact absurd q (RoadFoothillsRule.add_pow w1 k).ne

/-- **From costs to the length.** -/
theorem count {α : O} (αΛ : α ≤ Λ) (t : O → Nm) (p : O → O)
    (H : ∀ c, ε₀ ≤ c → ω ^ c < α → Wf Λ (t c) ∧ Lab (t c) c ∧ V Λ (t c) ≠ 0 ∧ p c < c ∧ ∀ c', ε₀ ≤ c' → p c < c' → c' < c → V Λ (t c') < V Λ (t c))
    {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn 1).D (Fin 2) E) : α ≤ Ordinal.type (α := E) (· < ·) := by
  classical
  obtain ⟨e₀, he₀⟩ := Lower.Cov.eps_below K
  let Z := α.ToType
  let X := Set.Iic e₀ ⊕ₗ Z
  haveI : WellFoundedLT X := wf_sum
  obtain ⟨U, _, ⟨C⟩⟩ := exists_col First.D RoadFootRankNest.first_wf X
  haveI : WellFoundedLT U := C.wf RoadFootRankNest.first_wf
  have eω : ∀ {a b : O}, a < ε₀ → b < ε₀ → a + b < ε₀ := fun {a b} ha hb => by
    have e : ω ^ (ε₀ : O) = ε₀ := omega0_opow_epsilon 0
    rw [← e] at ha hb ⊢; exact isPrincipal_add_omega0_opow _ ha hb
  have e3 : ((3 : ℕ) : O) < ε₀ := natCast_lt_epsilon 3 0
  -- points below `e₀`
  have sur : ∀ o : O, ∃ e : E, o < ε₀ → RoadFootRankLow.rk e = o ∧ e < e₀ := fun o => by
    by_cases ho : o < ε₀
    · obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) ((ho.trans_le he₀).trans (typein_lt_type _ _))
      have he : RoadFootRankLow.rk e = o := he
      exact ⟨e, fun _ => ⟨he, RoadFootRankLow.rk_lt.1 (by rw [he]; exact ho.trans_le he₀)⟩⟩
    · exact ⟨e₀, fun q => absurd q ho⟩
  choose pt hpt using sur
  let a : O → X := fun o => toLex (.inl ⟨min (pt o) e₀, min_le_right _ _⟩)
  have a_lt : ∀ {o o'}, o < o' → o' < ε₀ → a o < a o' := fun {o o'} l l' => Sum.Lex.inl_lt_inl_iff.2 (show min _ _ < min _ _ by
    have h1 := hpt o (l.trans l'); have h2 := hpt o' l'
    rw [min_eq_left h1.2.le, min_eq_left h2.2.le]
    exact RoadFootRankLow.rk_lt.1 (by rw [h1.1, h2.1]; exact l))
  let tp : X := toLex (.inl ⟨e₀, le_rfl⟩)
  have a_tp : ∀ {o}, o < ε₀ → a o < tp := fun {o} l => Sum.Lex.inl_lt_inl_iff.2 (show min _ _ < e₀ from (min_le_left _ _).trans_lt (hpt o l).2)
  let nb : Set.Iio α → Z := fun r => enum (α := Z) (· < ·) ⟨r.1, by rw [Set.mem_Iio, type_toType]; exact r.2⟩
  have nb_lt : ∀ r s, r < s → nb r < nb s := fun r s l => (enum_lt_enum (α := Z) (r := (· < ·))).2 l
  let lb : O → X := fun r => if hr : r < α then toLex (.inr (nb ⟨r, hr⟩)) else tp
  have lb_eq : ∀ r (hr : r < α), lb r = toLex (.inr (nb ⟨r, hr⟩)) := fun r hr => dif_pos hr
  have cst : ∀ {m n : ℕ}, m < n → n ≤ 3 → a m < a n := fun l l' => a_lt (by exact_mod_cast l) (lt_of_le_of_lt (by exact_mod_cast l') e3)
  have i3 : ∀ d : Gε, ((3 : ℕ) : O) + d.1 < ε₀ := fun d => eω e3 d.2
  let P : Pts Gε α X :=
    { a0 := a (0 : ℕ), a1 := a (1 : ℕ), a2 := a (2 : ℕ), top := tp, g := fun d => a ((3 : ℕ) + d.1), lb := lb
      h01 := cst (by norm_num) (by norm_num), h12 := cst (by norm_num) (by norm_num)
      h2 := a_tp (lt_of_le_of_lt (by exact_mod_cast (by norm_num : 2 ≤ 3)) e3)
      gm := fun d d' l => a_lt ((add_lt_add_iff_left _).2 l) (i3 d')
      g1 := fun d => a_lt (lt_of_lt_of_le (by exact_mod_cast (by norm_num : 1 < 3)) le_self_add) (i3 d)
      gt := fun d => a_tp (i3 d)
      tl := fun r hr => by rw [lb_eq r hr]; exact Sum.Lex.inl_lt_inr _ _
      lm := fun r s hs l => by rw [lb_eq r (l.trans hs), lb_eq s hs]; exact Sum.Lex.inr_lt_inr_iff.2 (nb_lt _ _ l) }
  -- a code and a parameter for each point
  have T : ∀ β, ∃ (τ : U) (π : O), β < α → 0 < β → Ps C P β τ ∧ C.Par P.top τ ∧ (∀ x, C.at' x < τ) ∧ π < β ∧
      ((∃ c, ε₀ ≤ c ∧ β = ω ^ c ∧ π = ω ^ p c ∧ Cd Λ C P true (V Λ (t c)) τ) ∨
        (¬ ∃ c, ε₀ ≤ c ∧ β = ω ^ c) ∧ ∃ e < β, β = π + ω ^ e ∧ (π = 0 ∨ ω ^ e ≤ π) ∧ τ = cL C P e) := fun β => by
    by_cases q : β < α ∧ 0 < β
    swap
    · exact ⟨cO C P, 0, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
    obtain ⟨ha, h0⟩ := q
    by_cases s : ∃ c, ε₀ ≤ c ∧ β = ω ^ c
    · obtain ⟨c, hc, rfl⟩ := s
      obtain ⟨h1, h2, h3, h4, -⟩ := H c hc ha
      obtain ⟨τ, k1, k2⟩ := name_cd (C := C) (P := P) αΛ ha.le (t c) h1 h2
      exact ⟨τ, ω ^ p c, fun _ _ => ⟨k2, k1.par_top rfl, fun x => (at_T2 C _ h12').trans (k1.big.2 rfl), pow_lt h4, .inl ⟨c, hc, rfl, rfl, k1⟩⟩⟩
    · obtain ⟨θ, e, he⟩ := RoadFoothillsRule.last_exists β h0.ne'
      -- the last exponent, over the normal form
      have eb : e < β := by
        have l1 : e ≤ ω ^ e := right_le_opow _ one_lt_omega0
        have l2 : ω ^ e ≤ β := le_add_self.trans he.ge
        rcases (l1.trans l2).lt_or_eq with q | q
        · exact q
        · exfalso
          have q1 : β = ω ^ β := le_antisymm (right_le_opow _ one_lt_omega0) (q ▸ l2)
          exact s ⟨β, by
            have := (epsilon_zero_le_of_omega0_opow_le q1.ge); exact this, q1⟩
      have pq : ∀ x, C.Par x (cL C P e) → x = P.top ∨ x = P.lb e := fun x k => by
        rcases (par_T2 C (tl' (eb.trans ha))).1 k with q | q
        exacts [.inl (C.par_at.1 q), .inr (C.par_at.1 q)]
      obtain ⟨π, e1, e2⟩ : ∃ π, β = π + ω ^ e ∧ (π = 0 ∨ ω ^ e ≤ π) := by
        rcases lt_or_ge θ (ω ^ e) with q | q
        · exact ⟨0, by rw [he, zero_add]; exact Ordinal.add_of_omega0_opow_le q le_rfl, .inl rfl⟩
        · exact ⟨θ, he, .inr q⟩
      refine ⟨cL C P e, π, fun _ _ => ⟨fun x k => ?_, (par_T2 C (tl' (eb.trans ha))).2 (.inl .pt), fun x => at_T2 C _ (tl' (eb.trans ha)), ?_, .inr ⟨s, e, eb, e1, e2, rfl⟩⟩⟩
      · rcases pq x k with rfl | rfl
        exacts [.inl le_rfl, .inr ⟨e, eb, rfl⟩]
      · conv_rhs => rw [e1]
        exact lt_step _ _
  choose τ π hτ using T
  have inc : ∀ β, β < α → 0 < β → ∀ β', π β < β' → β' < β → τ β' < τ β := fun β hβ β0 β' l l' => by
    have h' := hτ β' (l'.trans hβ) (zero_le.trans_lt l)
    have h1 := hτ β hβ β0
    rcases h1.2.2.2.2 with ⟨c, hc, rfl, e2, k⟩ | ⟨s, e, eb, e1, e2, e3⟩
    · obtain ⟨-, -, v0, -, inc⟩ := H c hc hβ
      rcases h'.2.2.2.2 with ⟨c', hc', rfl, -, k'⟩ | ⟨-, e', eb', -, -, e3'⟩
      · rw [e2] at l
        exact (cd_cmp _ _ _ _ k' k).1 (inc c' hc' ((opow_lt_opow_iff_right one_lt_omega0).1 l) ((opow_lt_opow_iff_right one_lt_omega0).1 l'))
      · rw [e3']; exact cL_cd (eb'.trans (l'.trans hβ)) k v0
    · obtain ⟨r, hr⟩ := exists_add_of_le l.le
      have re : r < ω ^ e := (add_lt_add_iff_left (π β)).1 (lt_of_eq_of_lt hr.symm (lt_of_lt_of_eq l' e1))
      have r0 : 0 < r := by rw [hr] at l; exact (lt_add_iff_pos_right _).1 l
      rcases h'.2.2.2.2 with ⟨c', hc', q, -, -⟩ | ⟨-, e', eb', q, q2, e3'⟩
      · exfalso
        rcases e2 with z | z
        · -- both are powers
          rw [z, zero_add] at hr e1
          have : ω ^ c' < ω ^ e := by rw [← q, hr]; exact re
          exact s ⟨e, hc'.trans ((opow_lt_opow_iff_right one_lt_omega0).1 this).le, e1⟩
        · have l1 : π β < ω ^ c' := by rw [← q]; exact l
          have : π β + r < ω ^ c' := RoadFoothillsRule.add_pow l1 (re.trans_le (z.trans l1.le))
          rw [← hr, q] at this; exact lt_irrefl _ this
      · rw [e3, e3']
        refine cL_lt (eb.trans hβ) ?_
        by_contra c
        have c := not_lt.1 c
        have le' : ω ^ e ≤ ω ^ e' := pow_mono c
        have d1 : ω ^ e' ≤ r := last_low (hr.symm.trans q) r0
        exact (re.trans_le le').not_ge d1
  let q : O → U := fun c => if c = 0 then cO C P else T2 C (τ c) (T2 C (C.at' (lb (π c))) (τ c))
  have q0 : q 0 = cO C P := if_pos rfl
  have qc : ∀ c, 0 < c → q c = T2 C (τ c) (T2 C (C.at' (lb (π c))) (τ c)) := fun c hc => if_neg hc.ne'
  have m1 : ∀ c, c < α → 0 < c → C.at' (lb (π c)) < τ c := fun c h1 h2 => (hτ c h1 h2).2.2.1 _
  have m2 : ∀ c, c < α → 0 < c → τ c < T2 C (C.at' (lb (π c))) (τ c) := fun c h1 h2 => T2_snd C (m1 c h1 h2)
  have pq : ∀ c, c < α → 0 < c → ∀ x, C.Par x (q c) ↔ C.Par x (τ c) ∨ x = lb (π c) := fun c h1 h2 x => by
    rw [qc c h2, par_T2 C (m2 c h1 h2), par_T2 C (m1 c h1 h2), C.par_at]; tauto
  have tinr : ∀ z : Z, tp < toLex (.inr z) := fun z => Sum.Lex.inl_lt_inr _ _
  let num : Z → O := fun z => typein (α := Z) (· < ·) z
  have num_lt : ∀ z, num z < α := fun z => (typein_lt_type _ z).trans_eq (type_toType α)
  have nn : ∀ z, nb ⟨num z, num_lt z⟩ = z := fun z => enum_typein (α := Z) (· < ·) z
  have lbn : ∀ z, lb (num z) = toLex (.inr z) := fun z => by rw [lb_eq _ (num_lt z), nn]
  have numm : ∀ {z z'}, z < z' → num z < num z' := fun l => (typein_lt_typein (α := Z) (· < ·)).2 l
  have pO : ∀ x, C.Par x (cO C P) → x ≤ tp := fun x k => by
    rcases (par_T2 C h2').1 k with k | k <;> rw [C.par_at.1 k]
    · exact P.h2.le
  have main := type_le_vals (G := Fn 0) (Z := Z) K e₀ (show Col (Fn 0).D X U from C) (fun z => q (num z)) (fun z x k => ?_) (fun z => ?_) (fun z z' l => ?_)
  · rwa [type_toType] at main
  · rcases eq_or_ne (num z) 0 with e | e
    · rw [e, q0] at k; exact (pO x k).trans_lt (tinr z)
    · have e := pos_iff_ne_zero.2 e
      have lbl : ∀ r < num z, lb r < toLex (.inr z) := fun r hr => lbn z ▸ P.lm r _ (num_lt z) hr
      rcases (pq _ (num_lt z) e x).1 k with k | rfl
      · rcases (hτ _ (num_lt z) e).1 x k with k | ⟨r, hr, rfl⟩
        · exact lt_of_le_of_lt k (tinr z)
        · exact lbl r hr
      · exact lbl _ (hτ _ (num_lt z) e).2.2.2.1
  · rcases eq_or_ne (num z) 0 with e | e
    · show C.Par _ (q (num z))
      rw [e, q0]; exact (par_T2 C h2').2 (.inr .pt)
    · have e := pos_iff_ne_zero.2 e
      exact (pq _ (num_lt z) e _).2 (.inl (hτ _ (num_lt z) e).2.1)
  · have l := numm l
    have z0' : 0 < num z' := zero_le.trans_lt l
    rcases le_or_gt (num z) (π (num z')) with k | k
    · refine .inr ⟨lb (π (num z')), (pq _ (num_lt z') z0' _).2 (.inr rfl), ?_⟩
      rw [← lbn z]
      rcases k.lt_or_eq with k | k
      · exact (P.lm _ _ ((hτ _ (num_lt z') z0').2.2.2.1.trans (num_lt z')) k).le
      · rw [k]
    · left
      have z0 : 0 < num z := zero_le.trans_lt k
      have lt := inc _ (num_lt z') z0' _ k l
      have m2' := m2 _ (num_lt z') z0'
      have lt' : τ (num z) < T2 C (τ (num z')) (T2 C (C.at' (lb (π (num z')))) (τ (num z'))) := lt.trans (T2_fst C m2')
      show q (num z) < q (num z')
      rw [qc _ z0, qc _ z0']
      exact T2_lt C (m2 _ (num_lt z) z0) m2' (.inl lt) lt'
        (T2_lt C (m1 _ (num_lt z) z0) m2' (.inl ((hτ _ (num_lt z') z0').2.2.1 _)) (at_T2 C _ m2') lt')

/-! ### The place -/

variable {R : O → O → Prop}

/-- Labels are bounded. -/
theorem Lab.bd {c : O} (c0 : 0 < c) : ∀ t : Nm, Lab t c → ∃ p < c, ∀ c', p < c' → Lab t c'
  | .o, _ => ⟨0, c0, fun _ _ => trivial⟩
  | .pos t π, h => by
    obtain ⟨p, h1, h2⟩ := Lab.bd c0 t h.1
    rcases π with x | d
    · have lx : log ω x < c := by
        rcases eq_or_ne x 0 with rfl | x0
        · rw [log_zero_right]; exact c0
        · exact (lt_opow_iff_log_lt one_lt_omega0 x0).1 (h.2 x rfl)
      exact ⟨max p (log ω x), max_lt h1 lx, fun c' hc => ⟨h2 c' ((le_max_left _ _).trans_lt hc), fun y e => by
        cases e; exact (lt_next x).trans_le (pow_mono (Order.add_one_le_of_lt ((le_max_right _ _).trans_lt hc)))⟩⟩
    · exact ⟨p, h1, fun c' hc => ⟨h2 c' hc, fun y e => by cases e⟩⟩
  | .ext t r, h => by
    obtain ⟨p, h1, h2⟩ := Lab.bd c0 t h.1
    obtain ⟨p', h1', h2'⟩ := Lab.bd c0 r h.2
    exact ⟨max p p', max_lt h1 h1', fun c' hc => ⟨h2 c' ((le_max_left _ _).trans_lt hc), h2' c' ((le_max_right _ _).trans_lt hc)⟩⟩

/-- **At most.** -/
theorem place_le (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {α : O} (least : ∀ ξ < α, 0 < ξ → ∃ y, ξ ≤ y ∧ ¬ R ξ y)
    {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn 1).D (Fin 2) E) : α ≤ Ordinal.type (α := E) (· < ·) := by
  classical
  let Λ : O := max α ε₀
  have Λε : (ε₀ : O) ≤ Λ := le_max_right _ _
  -- the least cost that is missing
  have T : ∀ c, ∃ t : Nm, ε₀ < c → ω ^ c < α → Wf Λ t ∧ Lab t c ∧ ¬ Real Λ c t ∧ ∀ s, Wf Λ s → Lab s c → ¬ Real Λ c s → V Λ t ≤ V Λ s := fun c => by
    by_cases q : ε₀ < c ∧ ω ^ c < α
    · have : ∃ t : Nm, Wf Λ t ∧ Lab t c ∧ ¬ Real Λ c t := by
        by_contra k
        push Not at k
        obtain ⟨y, h1, h2⟩ := least _ q.2 (opow_pos _ omega0_pos)
        exact h2 (full_of_real h q.1 (q.2.le.trans (le_max_left _ _)) k y h1)
      obtain ⟨t, ht, tm⟩ := (InvImage.wf (fun t : Nm => V Λ t) wellFounded_lt).has_min {t | Wf Λ t ∧ Lab t c ∧ ¬ Real Λ c t} this
      exact ⟨t, fun _ _ => ⟨ht.1, ht.2.1, ht.2.2, fun s s1 s2 s3 => not_lt.1 (tm s ⟨s1, s2, s3⟩)⟩⟩
    · exact ⟨.o, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose t ht using T
  have Pp : ∀ c, ∃ p, ε₀ < c → ω ^ c < α → ε₀ ≤ p ∧ p < c ∧ ∀ c', p < c' → c' < c → V Λ (t c') < V Λ (t c) := fun c => by
    by_cases q : ε₀ < c ∧ ω ^ c < α
    · obtain ⟨h1, h2, h3, -⟩ := ht c q.1 q.2
      have : ∃ s, Wf Λ s ∧ Lab s c ∧ V Λ s < V Λ (t c) ∧ ∃ p < c, ∀ c', p < c' → c' < c → Lab s c' → ¬ Real Λ c' s := by
        by_contra k
        push Not at k
        exact h3 (.intro fun s a1 a2 a3 p a4 => k s a1 a2 a3 p a4)
      obtain ⟨s, a1, a2, a3, p, a4, a5⟩ := this
      obtain ⟨p', b1, b2⟩ := Lab.bd (zero_le.trans_lt q.1) s a2
      refine ⟨max (max p p') ε₀, fun _ _ => ⟨le_max_right _ _, max_lt (max_lt a4 b1) q.1, fun c' l l' => lt_of_le_of_lt ?_ a3⟩⟩
      have l1 := (le_max_left _ _).trans_lt l
      have l2 := b2 c' ((le_max_right _ _).trans_lt l1)
      exact (ht c' ((le_max_right _ _).trans_lt l) ((pow_lt l').trans q.2)).2.2.2 s a1 l2 (a5 c' ((le_max_left _ _).trans_lt l1) l' l2)
    · exact ⟨0, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose p hp using Pp
  have ε1 : (1 : O) < ε₀ := one_lt_omega0.trans (omega0_lt_epsilon 0)
  refine count (Λ := Λ) (le_max_left _ _) (fun c => if c = ε₀ then .pos .o (.lb 1) else t c) (fun c => if c = ε₀ then 0 else p c) (fun c hc hα => ?_) K
  rcases hc.eq_or_lt with rfl | hc
  · simp only [if_true]
    refine ⟨⟨trivial, trivial, zero_lt_one, one_ne_zero, ε1.trans_le Λε⟩, ⟨trivial, fun x e => ?_⟩, (zero_le.trans_lt (lt_step _ _)).ne', epsilon_pos 0,
      fun c' h1 _ h3 => absurd h3 (not_lt.2 h1)⟩
    cases e
    simpa using pow_lt (epsilon_pos 0)
  · simp only [if_neg hc.ne']
    obtain ⟨h1, h2, h3, -⟩ := ht c hc hα
    obtain ⟨k1, k2, k3⟩ := hp c hc hα
    refine ⟨h1, h2, fun e => h3 (.intro fun s _ _ l => absurd l (by rw [e]; exact not_lt_zero)), k2, fun c' _ l l' => ?_⟩
    rw [if_neg (k1.trans_lt l).ne']; exact k3 c' l l'

/-- **At least.** -/
theorem le_place (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {α : O} (hα : ∀ β, α ≤ β → R α β) :
    (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank ≤ α := by
  have c0 : cod 0 = 2 := by simp [cod]
  have l0 : lN (cod 0) = 0 := by rw [c0]; have := lN_cod 0; rwa [c0] at this
  refine Label.rank_label lN cod lN_le (fun v w _ _ _ l => by rwa [lN_cod, lN_cod]) (fun v _ => le_add_self) (fun v κ _ hκ k l => ?_) h (fun m => ?_) hα ?_
  · obtain ⟨⟨a, -, rfl⟩, -⟩ := hκ
    rcases eq_or_ne v 0 with rfl | v0
    exacts [k, cod_lt v0 l]
  · obtain ⟨b, b1, b2⟩ := exists_big h (max m 1)
    exact ⟨ω ^ b, ((le_max_left _ _).trans_lt b1).trans_le (right_le_opow _ one_lt_omega0), pow_mem ((le_max_right _ _).trans b1.le), b2⟩
  · obtain ⟨b, hb, rfl⟩ := Label.top_pow h hα
    rw [c0]
    have : (ω : O) ≤ ω ^ b := by simpa using pow_mono hb
    exact (by exact_mod_cast natCast_lt_omega0 2 : (2 : O) < ω).trans_le this

/-- **Rule N, over the ordinals: the least `α > 0` with `α ≤₁ β` for all `β ≥ α` is the rank of the word 0 3.** -/
theorem place_rest (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {α : O} (hα : ∀ β, α ≤ β → R α β)
    (least : ∀ ξ < α, 0 < ξ → ∃ y, ξ ≤ y ∧ ¬ R ξ y) : α = (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank := by
  obtain ⟨E, _, _, ⟨K⟩⟩ := ex_fn 1 (Fin 2)
  refine le_antisymm ?_ (le_place h hα)
  rw [RoadFootRankAll.start_eq 1 K]
  exact place_le h least K

/-- The relation of rule N exists, and this rank is the least `α > 0` with `α ≤₁ β` for all `β ≥ α`. -/
theorem exists_rest : ∃ R : O → O → Prop, ResP (Gr Label.Pow fun x y => y + lN x) R ∧
    IsLeast {α | 0 < α ∧ ∀ β, α ≤ β → R α β} (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank := by
  obtain ⟨R, h⟩ := RoadFoothillsMinimal.exists_resP (M := O) (P := Gr Label.Pow fun x y => y + lN x)
  obtain ⟨b, -, hb⟩ := exists_big h 0
  obtain ⟨α, ⟨a0, ha⟩, am⟩ := (wellFounded_lt (α := O)).has_min {α | 0 < α ∧ ∀ β, α ≤ β → R α β} ⟨ω ^ b, opow_pos _ omega0_pos, hb⟩
  have e := place_rest h ha fun ξ l ξ0 => by
    by_contra c; push Not at c
    exact am ξ ⟨ξ0, c⟩ l
  exact ⟨R, h, e ▸ ⟨⟨a0, ha⟩, fun x hx => not_lt.1 (am x hx)⟩⟩

end LogicUnity.CrossRepo.RoadFoothillBase.Rest

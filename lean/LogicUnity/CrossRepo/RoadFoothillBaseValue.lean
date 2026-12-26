import LogicUnity.CrossRepo.RoadFoothillBaseUpper

/-!
# Costs as elements of a collapse

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`F` is the system with one constructor of two arguments that compares the smaller one first (lane D). In a collapse of F over an order `X`
with enough points, `Cd true ν q` says that `q` is the code of the ordinal `ν`, a cost (`RoadFoothillBaseCost`).
* `cd_lt`: greater costs have greater codes.
* `name_cd`: each way with labels below `c` has a cost with a code, and only points for these labels, or below a fixed point `top`, occur in it.
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

open LogicUnity.FoothillSystems Ordinal

section two
variable {X E : Type} [LinearOrder X] [LinearOrder E] (C : Col First.D X E)

open Classical in
/-- The constructor of F, with a value for all pairs. -/
noncomputable def T2 (x z : E) : E := if h : x < z then C.th ⟨(), ![x, z], RoadFootRankAll.sm2 h⟩ else x

theorem T2_eq {x z : E} (h : x < z) : T2 C x z = C.th ⟨(), ![x, z], RoadFootRankAll.sm2 h⟩ := dif_pos h
theorem T2_fst {x z : E} (h : x < z) : x < T2 C x z := by rw [T2_eq C h]; exact C.arg ⟨(), ![x, z], _⟩ (0 : Fin 2)
theorem T2_snd {x z : E} (h : x < z) : z < T2 C x z := by rw [T2_eq C h]; exact C.arg ⟨(), ![x, z], _⟩ (1 : Fin 2)
theorem at_T2 (a : X) {x z : E} (h : x < z) : C.at' a < T2 C x z := by rw [T2_eq C h]; exact C.at_th _ _
theorem T2_lt {x z y w : E} (h : x < z) (g : y < w) (l : x < y ∨ x = y ∧ z < w) (h1 : x < T2 C y w) (h2 : z < T2 C y w) : T2 C x z < T2 C y w := by
  rw [T2_eq C g] at h1 h2 ⊢; rw [T2_eq C h]
  refine C.th_lt _ _ l fun i => ?_
  revert i
  show ∀ i : Fin 2, (![x, z] : Fin 2 → E) i < _
  intro i; fin_cases i
  · exact h1
  · exact h2
theorem par_T2 {a : X} {x z : E} (h : x < z) : C.Par a (T2 C x z) ↔ C.Par a x ∨ C.Par a z := by
  rw [T2_eq C h, C.par_th]
  constructor
  · rintro ⟨i, hi⟩
    revert i
    show ∀ i : Fin 2, C.Par a ((![x, z] : Fin 2 → E) i) → _
    intro i; fin_cases i
    · exact .inl
    · exact .inr
  · rintro (q | q)
    · exact ⟨(0 : Fin 2), q⟩
    · exact ⟨(1 : Fin 2), q⟩
end two

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}
  {Λ ζ : Ordinal.{0}} {rk : G → Ordinal.{0}} {X E : Type} [LinearOrder X] [LinearOrder E]

/-- The points that are used. -/
structure Pts (G : Type 1) [LinearOrder G] (ζ : Ordinal.{0}) (X : Type) [LinearOrder X] where
  a0 : X
  a1 : X
  a2 : X
  top : X
  g : G → X
  lb : Ordinal.{0} → X
  h01 : a0 < a1
  h12 : a1 < a2
  h2 : a2 < top
  gm : StrictMono g
  g1 : ∀ d, a1 < g d
  gt : ∀ d, g d < top
  tl : ∀ r < ζ, top < lb r
  lm : ∀ r, ∀ s < ζ, r < s → lb r < lb s

variable (C : Col First.D X E) (P : Pts G ζ X)

noncomputable def cW : E := T2 C (C.at' P.a0) (C.at' P.a1)
noncomputable def cG (d : G) : E := T2 C (C.at' P.a0) (C.at' (P.g d))
noncomputable def cE : E := T2 C (C.at' P.a1) (C.at' P.a2)
noncomputable def cO : E := T2 C (C.at' P.a2) (C.at' P.top)
open Classical in
/-- Above both. -/
noncomputable def cM (x y : E) : E := if x = y then T2 C (C.at' P.a0) x else T2 C (min x y) (max x y)
/-- One term more. -/
noncomputable def cN (x y : E) : E := T2 C x (cM C P x y)

variable {C P}

theorem h01' : C.at' P.a0 < C.at' P.a1 := C.at_lt P.h01
theorem h12' : C.at' P.a1 < C.at' P.a2 := C.at_lt P.h12
theorem h2' : C.at' P.a2 < C.at' P.top := C.at_lt P.h2
theorem hg' (d : G) : C.at' P.a0 < C.at' (P.g d) := C.at_lt (P.h01.trans (P.g1 d))

theorem cM_big {x y : E} (h : C.at' P.a0 < x) : x < cM C P x y ∧ y < cM C P x y := by
  unfold cM; split_ifs with e
  · subst e; exact ⟨T2_snd C h, T2_snd C h⟩
  · have l : min x y < max x y := min_lt_max.2 e
    have := T2_snd C l
    exact ⟨(le_max_left _ _).trans_lt this, (le_max_right _ _).trans_lt this⟩
theorem cN_arg {x y : E} (h : C.at' P.a0 < x) : x < cM C P x y := (cM_big h).1
theorem cN_fst {x y : E} (h : C.at' P.a0 < x) : x < cN C P x y := T2_fst C (cN_arg h)
theorem cN_snd {x y : E} (h : C.at' P.a0 < x) : y < cN C P x y := (cM_big h).2.trans (T2_snd C (cN_arg h))
theorem cN_lt {x y x' y' : E} (h : C.at' P.a0 < x) (l : x < x') (l' : y < cN C P x' y') : cN C P x y < cN C P x' y' := by
  have h' := h.trans l
  have k : x < cN C P x' y' := l.trans (cN_fst h')
  refine T2_lt C (cN_arg h) (cN_arg h') (.inl l) k ?_
  have key : ∀ w, x' < w → x < T2 C x' w → y < T2 C x' w → cM C P x y < T2 C x' w := fun w hw k l' => by
    unfold cM; split_ifs with e
    · exact T2_lt C h hw (.inl h') (h'.trans (T2_fst C hw)) k
    · exact T2_lt C (min_lt_max.2 e) hw (.inl ((min_le_left _ _).trans_lt l)) ((min_le_left _ _).trans_lt k) (max_lt k l')
  exact key _ (cN_arg h') k l'
theorem par_cM {a : X} {x y : E} (h : C.at' P.a0 < x) : (C.Par a (cM C P x y) → C.Par a x ∨ C.Par a y ∨ a = P.a0) ∧ (C.Par a y → C.Par a (cM C P x y)) := by
  unfold cM; split_ifs with e
  · subst e
    rw [par_T2 C h, C.par_at]; tauto
  · rw [par_T2 C (min_lt_max.2 e)]
    rcases le_total x y with l | l
    · rw [min_eq_left l, max_eq_right l]; tauto
    · rw [min_eq_right l, max_eq_left l]; tauto
theorem par_cN {a : X} {x y : E} (h : C.at' P.a0 < x) (k : C.Par a (cN C P x y)) : C.Par a x ∨ C.Par a y ∨ a = P.a0 := by
  rcases (par_T2 C (cN_arg h)).1 k with q | q
  · exact .inl q
  · exact (par_cM h).1 q
theorem par_cN' {a : X} {x y : E} (h : C.at' P.a0 < x) (k : C.Par a y) : C.Par a (cN C P x y) :=
  (par_T2 C (cN_arg h)).2 (.inr ((par_cM h).2 k))

variable (C P Λ rk)

/-- Codes of costs (`true`) and of exponents (`false`). -/
inductive Cd : Bool → Ordinal.{0} → E → Prop
  | zero : Cd true 0 (cO C P)
  | step {a ε y x} : ω ^ ε ∣ a → Cd true a y → Cd false ε x → Cd true (a + ω ^ ε) (cN C P x y)
  | lb {r} : r < ζ → r < Λ → Cd false r (C.at' (P.lb r))
  | w : Cd false Λ (cW C P)
  | g (d) : Cd false (Λ + 1 + rk d) (cG C P d)
  | e : Cd false (Λ + Λ) (cE C P)
  | str {ρ u} : Cd true ρ u → ρ < ω ^ (Λ + Λ + 1 + ρ) → Cd false (Λ + Λ + 1 + ρ) u

variable {C P Λ rk}

theorem Cd.inv {ν q} (h : Cd Λ rk C P true ν q) : (ν = 0 ∧ q = cO C P) ∨ ∃ a ε y x, ν = a + ω ^ ε ∧ ω ^ ε ∣ a ∧ Cd Λ rk C P true a y ∧ Cd Λ rk C P false ε x ∧
    q = cN C P x y := by
  cases h with
  | zero => exact .inl ⟨rfl, rfl⟩
  | step h1 h2 h3 => exact .inr ⟨_, _, _, _, rfl, h1, h2, h3, rfl⟩

theorem Cd.inv' {ε x} (h : Cd Λ rk C P false ε x) : (ε < ζ ∧ ε < Λ ∧ x = C.at' (P.lb ε)) ∨ (ε = Λ ∧ x = cW C P) ∨ (∃ d, ε = Λ + 1 + rk d ∧ x = cG C P d) ∨
    (ε = Λ + Λ ∧ x = cE C P) ∨ ∃ ρ, ε = Λ + Λ + 1 + ρ ∧ Cd Λ rk C P true ρ x ∧ ρ < ω ^ ε := by
  cases h with
  | lb h1 h2 => exact .inl ⟨h1, h2, rfl⟩
  | w => exact .inr (.inl ⟨rfl, rfl⟩)
  | g d => exact .inr (.inr (.inl ⟨d, rfl, rfl⟩))
  | e => exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  | str h1 h2 => exact .inr (.inr (.inr (.inr ⟨_, rfl, h1, h2⟩)))

theorem cE_cO : cE C P < cO C P :=
  T2_lt C h12' h2' (.inl h12') (at_T2 C _ h2') (at_T2 C _ h2')

theorem Cd.big {b ν q} (h : Cd Λ rk C P b ν q) : C.at' P.a0 < q ∧ (b = true → cE C P < q) := by
  induction h with
  | zero => exact ⟨at_T2 C _ h2', fun _ => cE_cO⟩
  | step _ _ _ i1 i2 => exact ⟨i2.1.trans (cN_fst i2.1), fun _ => (i1.2 rfl).trans (cN_snd i2.1)⟩
  | lb h _ => exact ⟨C.at_lt ((P.h01.trans (P.h12.trans P.h2)).trans (P.tl _ h)), nofun⟩
  | w => exact ⟨at_T2 C _ h01', nofun⟩
  | g d => exact ⟨at_T2 C _ (hg' d), nofun⟩
  | e => exact ⟨at_T2 C _ h12', nofun⟩
  | str _ _ i => exact ⟨i.1, nofun⟩

/-- Exponents. -/
theorem ex_cmp (N : Num Λ rk) {ε ε' x x'} (h : Cd Λ rk C P false ε x) (h' : Cd Λ rk C P false ε' x')
    (IH : ∀ ρ ρ' u u', Cd Λ rk C P true ρ u → Cd Λ rk C P true ρ' u' → ρ' < ω ^ ε' → (ρ < ρ' → u < u') ∧ (ρ = ρ' → u = u')) :
    (ε < ε' → x < x') ∧ (ε = ε' → x = x') := by
  have both : ε < ε' → x < x' → (ε < ε' → x < x') ∧ (ε = ε' → x = x') := fun l l' => ⟨fun _ => l', fun e => absurd e l.ne⟩
  have rev : ε' < ε → (ε < ε' → x < x') ∧ (ε = ε' → x = x') := fun l => ⟨fun q => absurd q l.asymm, fun e => absurd e l.ne'⟩
  have s4 : ∀ ρ : Ordinal.{0}, Λ + Λ < Λ + Λ + 1 + ρ := fun ρ => (lt_add_one _).trans_le le_self_add
  have o1 : ∀ d, cG C P d < cE C P := fun d => T2_lt C (hg' d) h12' (.inl h01') (at_T2 C _ h12') (at_T2 C _ h12')
  have o2 : cW C P < cE C P := T2_lt C h01' h12' (.inl h01') (at_T2 C _ h12') (at_T2 C _ h12')
  rcases h.inv' with ⟨a1, a2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ρ, rfl, a1, a2⟩ <;>
    rcases h'.inv' with ⟨b1, b2, rfl⟩ | ⟨b0, rfl⟩ | ⟨d', rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ρ', rfl, b1, b2⟩
  · exact ⟨fun l => C.at_lt (P.lm _ _ b1 l), fun e => by rw [e]⟩
  · subst b0; exact both a2 (at_T2 C _ h01')
  · exact both (a2.trans (N.g1 _)) (at_T2 C _ (hg' _))
  · exact both (a2.trans N.g3) (at_T2 C _ h12')
  · exact both ((a2.trans N.g3).trans (s4 _)) ((at_T2 C _ h12').trans (b1.big.2 rfl))
  · exact rev b2
  · exact ⟨fun l => absurd b0 l.ne', fun _ => rfl⟩
  · exact both (N.g1 _) (T2_lt C h01' (hg' _) (.inr ⟨rfl, C.at_lt (P.g1 _)⟩) (at_T2 C _ (hg' _)) (at_T2 C _ (hg' _)))
  · exact both N.g3 o2
  · exact both (N.g3.trans (s4 _)) (o2.trans (b1.big.2 rfl))
  · exact rev (b2.trans (N.g1 _))
  · subst b0; exact rev (N.g1 _)
  · exact ⟨fun l => T2_lt C (hg' _) (hg' _) (.inr ⟨rfl, C.at_lt (P.gm (N.mono.lt_iff_lt.1 ((add_lt_add_iff_left _).1 l)))⟩) (at_T2 C _ (hg' _)) (at_T2 C _ (hg' _)),
      fun e => by rw [N.mono.injective (add_left_cancel e)]⟩
  · exact both (N.g2 _) (o1 _)
  · exact both ((N.g2 _).trans (s4 _)) ((o1 _).trans (b1.big.2 rfl))
  · exact rev (b2.trans N.g3)
  · subst b0; exact rev N.g3
  · exact rev (N.g2 _)
  · exact ⟨fun l => absurd l (lt_irrefl _), fun _ => rfl⟩
  · exact both (s4 _) (b1.big.2 rfl)
  · exact rev ((b2.trans N.g3).trans (s4 _))
  · subst b0; exact rev (N.g3.trans (s4 _))
  · exact rev ((N.g2 _).trans (s4 _))
  · exact rev (s4 _)
  · have := IH ρ ρ' _ _ a1 b1 b2
    exact ⟨fun l => this.1 ((add_lt_add_iff_left _).1 l), fun e => this.2 (add_left_cancel e)⟩

theorem dvd_step {a b ε : Ordinal.{0}} (ha : ω ^ ε ∣ a) (hb : ω ^ ε ∣ b) (l : a < b) : a + ω ^ ε ≤ b := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
  have : x < y := lt_of_mul_lt_mul_left l zero_le
  rw [← mul_add_one]; exact mul_le_mul_right (Order.add_one_le_of_lt this) _

/-- **Greater costs have greater codes**, and equal costs have equal codes. -/
theorem cd_cmp (N : Num Λ rk) : ∀ ν' ν q q', Cd Λ rk C P true ν q → Cd Λ rk C P true ν' q' → (ν < ν' → q < q') ∧ (ν = ν' → q = q') := by
  intro ν'
  induction ν' using WellFoundedLT.induction with
  | ind ν' ih' =>
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro q q' h h'
  have pos : ∀ a ε : Ordinal.{0}, 0 < a + ω ^ ε := fun a ε => zero_le.trans_lt (lt_step a ε)
  rcases h'.inv with ⟨rfl, rfl⟩ | ⟨a', ε', y', x', rfl, b1, b2, b3, rfl⟩
  · refine ⟨fun l => absurd l not_lt_zero, fun e => ?_⟩
    rcases h.inv with ⟨-, rfl⟩ | ⟨a, ε, y, x, rfl, -⟩
    · rfl
    · exact absurd e (pos _ _).ne'
  have big := b3.big.1
  -- a value `≤ a'`
  have low : ν ≤ a' → q < cN C P x' y' := fun l => by
    have := ih' a' (lt_step _ _) ν q y' h b2
    rcases l.lt_or_eq with l | l
    · exact (this.1 l).trans (cN_snd big)
    · rw [this.2 l]; exact cN_snd big
  rcases h.inv with ⟨rfl, rfl⟩ | ⟨a, ε, y, x, rfl, c1, c2, c3, rfl⟩
  · exact ⟨fun _ => low zero_le, fun e => absurd e.symm (pos _ _).ne'⟩
  have X := ex_cmp N c3 b3 fun ρ ρ' u u' k k' l => ih' ρ' (l.trans_le le_add_self) ρ u u' k k'
  constructor
  · intro l
    rcases star l.le with k | k | k
    · exact low k
    · exact cN_lt c3.big.1 (X.1 k) ((ih a (lt_step _ _) y _ c2 h').1 ((lt_step _ _).trans l))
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

theorem cd_lt (N : Num Λ rk) {ν ν' q q'} (h : Cd Λ rk C P true ν q) (h' : Cd Λ rk C P true ν' q') (l : ν < ν') : q < q' := (cd_cmp N _ _ _ _ h h').1 l

/-- `top` occurs in each code of a cost. -/
theorem Cd.par_top {b ν q} (h : Cd Λ rk C P b ν q) : b = true → C.Par P.top q := by
  induction h with
  | zero => exact fun _ => (par_T2 C h2').2 (.inr .pt)
  | step _ _ h3 i1 _ => exact fun _ => par_cN' h3.big.1 (i1 rfl)
  | _ => exact nofun

/-- Points below `top`, or for labels below `c`. -/
def Ps (C : Col First.D X E) (P : Pts G ζ X) (c : Ordinal.{0}) (q : E) : Prop := ∀ z, C.Par z q → z ≤ P.top ∨ ∃ r < c, z = P.lb r

theorem Ps.N {c x y} (h : C.at' P.a0 < x) (h1 : Ps C P c x) (h2 : Ps C P c y) : Ps C P c (cN C P x y) := fun z k => by
  rcases par_cN h k with q | q | rfl
  · exact h1 z q
  · exact h2 z q
  · exact .inl (P.h01.trans (P.h12.trans P.h2)).le

/-- Normal form for one more term. -/
theorem Cd.norm {c : Ordinal.{0}} (ε : Ordinal.{0}) : ∀ ν q, Cd Λ rk C P true ν q → Ps C P c q →
    ∃ a y, ω ^ ε ∣ a ∧ ν + ω ^ ε = a + ω ^ ε ∧ Cd Λ rk C P true a y ∧ Ps C P c y := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro q h hq
  rcases h.inv with ⟨rfl, rfl⟩ | ⟨a, ε₁, y, x, rfl, b1, b2, b3, rfl⟩
  · exact ⟨0, _, dvd_zero _, rfl, h, hq⟩
  · rcases le_or_gt ε ε₁ with l | l
    · have d : (ω : Ordinal.{0}) ^ ε ∣ ω ^ ε₁ := opow_dvd_opow _ l
      exact ⟨_, _, dvd_add (d.trans b1) d, rfl, h, hq⟩
    · obtain ⟨a', y', c1, c2, c3, c4⟩ := ih a (lt_step _ _) y b2 fun z k => hq z (par_cN' b3.big.1 k)
      refine ⟨a', y', c1, ?_, c3, c4⟩
      rw [add_assoc, add_omega0_opow ((opow_lt_opow_iff_right one_lt_omega0).2 l), c2]

/-- A cost lies below the next power. -/
theorem V_lt (N : Num Λ rk) : ∀ t : Nm G, Wf S Λ rk t → V Λ rk t < ω ^ (Λ + Λ + 1 + V Λ rk t)
  | .o, _ => opow_pos _ omega0_pos
  | .pos t π, h => by
    refine isPrincipal_add_omega0_opow _ ((V_lt N t h.1).trans_le (opow_le_opow_right omega0_pos ?_)) ((opow_lt_opow_iff_right one_lt_omega0).2 (ex_lt N h.2.2.2 _))
    exact add_le_add_right (lt_step _ _).le _
  | .ext t r, h => by
    refine isPrincipal_add_omega0_opow _ ((V_lt N t h.1).trans_le (opow_le_opow_right omega0_pos ?_)) ((opow_lt_opow_iff_right one_lt_omega0).2 ?_)
    · exact add_le_add_right (lt_step _ _).le _
    · exact (add_lt_add_iff_left _).2 ((V_lt N r h.2).trans_le le_add_self)

/-- **Costs have codes.** -/
theorem name_cd (N : Num Λ rk) (hζ : ζ ≤ Λ) {c : Ordinal.{0}} (hc : c ≤ ζ) : ∀ t : Nm G, Wf S Λ rk t → Lab t c → ∃ q, Cd Λ rk C P true (V Λ rk t) q ∧ Ps C P c q := by
  have key : ∀ {ν ε q x}, Cd Λ rk C P true ν q → Ps C P c q → Cd Λ rk C P false ε x → Ps C P c x → ∃ q, Cd Λ rk C P true (ν + ω ^ ε) q ∧ Ps C P c q := by
    intro ν ε q x h1 h2 h3 h4
    obtain ⟨a, y, c1, c2, c3, c4⟩ := h1.norm ε _ _ h2
    exact ⟨_, c2 ▸ .step c1 c3 h3, h4.N h3.big.1 c4⟩
  have pt : ∀ {x y : X}, C.at' x < C.at' y → y ≤ P.top → Ps C P c (T2 C (C.at' x) (C.at' y)) := fun {x y} l h z k => by
    rcases (par_T2 C l).1 k with q | q <;> rw [C.par_at.1 q]
    · exact .inl ((C.at_lt.lt_iff_lt.1 l).le.trans h)
    · exact .inl h
  intro t
  induction t with
  | o => exact fun _ _ => ⟨_, .zero, pt h2' le_rfl⟩
  | pos t π ih =>
    intro hw hl
    obtain ⟨q, h1, h2⟩ := ih hw.1 hl.1
    have : ∃ x, Cd Λ rk C P false (ex Λ rk (some π)) x ∧ Ps C P c x := by
      rcases π with x | _ | d | _
      · have xc : x < c := hl.2 x rfl
        exact ⟨_, .lb (xc.trans_le hc) ((xc.trans_le hc).trans_le hζ), fun z k => .inr ⟨x, xc, C.par_at.1 k⟩⟩
      · exact ⟨_, .w, pt h01' (P.h12.trans P.h2).le⟩
      · exact ⟨_, .g d, pt (hg' d) (P.gt d).le⟩
      · exact ⟨_, .e, pt h12' P.h2.le⟩
    obtain ⟨x, h3, h4⟩ := this
    exact key h1 h2 h3 h4
  | ext t r ih1 ih2 =>
    intro hw hl
    obtain ⟨q, h1, h2⟩ := ih1 hw.1 hl.1
    obtain ⟨x, h3, h4⟩ := ih2 hw.2 hl.2
    exact key h1 h2 (.str h3 (V_lt N r hw.2)) h4

end LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

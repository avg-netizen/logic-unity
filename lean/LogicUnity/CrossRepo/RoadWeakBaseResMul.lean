import LogicUnity.CrossRepo.RoadWeakBaseResTyp
import LogicUnity.CrossRepo.RoadWeakBaseNamMul

/-!
# WEAK BASE: types of finite sets of points for the level with the map ω·ξ, over ω + Y, in every model of RCA₀

* `FD D`, `FL L`: the order ω + Y for Y = (D, L): the codes (0, n) for the numbers, then the codes (1, u) for u in D. `sum_lin`.
* `Sf j e f`: f = j + e for exponents of ω + Y, that is j is added to a finite exponent, and the exponents of Y stay. **`mul_map`**: x ↦ the name with 1 + e in place of each exponent e is the map ω·ξ on the names over ω + Y (`MulF`); it is a function of the model.
* `ClosedM D L y`: y is a closed tuple without S, and contains the preimages under ω·ξ of its members. `DatM D L P y`: P is the datum of y: the datum without S and the list of the true facts "y_q = ω·y_p" and "y_q is a value of ω·ξ".
* `HullM`, `TypM`: as `Hull`, `Typ`. `ownM_ex`: the hull consists of 0 and of the beginnings of the points with j subtracted from the finite exponents. `typM_ex`, `typM_uniq`.
* `typM_ren`: a relation between Y and Y′ that respects the orders keeps the type; the finite exponents are kept.
* **`fin_fix`**: places with the same facts have the same finite exponents. So `canM_uniq`: canonical tuples, with finite exponents and the first r elements of Y, are equal if they have the same type. `typM_inv` as `typ_inv`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Res
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The order ω + Y -/

/-- The exponents over ω + Y. -/
def FD (D : Set 𝔐.N) : Set 𝔐.N := {e | e = pair 0 (snd e) ∨ (e = pair 1 (snd e) ∧ snd e ∈ D)}
/-- Their order. -/
def FL (L : Set 𝔐.N) : Set 𝔐.N := relSet fun e f => (fst e = 0 ∧ fst f = 1) ∨ (fst e = 0 ∧ fst f = 0 ∧ snd e < snd f) ∨ (fst e = 1 ∧ fst f = 1 ∧ Less L (snd e) (snd f))

theorem ne01 : ¬ (0 : 𝔐.N) = 1 := zero_lt_one'.ne
theorem fl {L : Set 𝔐.N} {e f : 𝔐.N} : Less (FL L) e f ↔ (fst e = 0 ∧ fst f = 1) ∨ (fst e = 0 ∧ fst f = 0 ∧ snd e < snd f) ∨ (fst e = 1 ∧ fst f = 1 ∧ Less L (snd e) (snd f)) := mem_relSet
theorem fl00 {L : Set 𝔐.N} {a b : 𝔐.N} : Less (FL L) (pair 0 a) (pair 0 b) ↔ a < b := by
  rw [fl, fst_pair, fst_pair, snd_pair, snd_pair]
  exact ⟨fun h => by rcases h with h | h | h; exacts [absurd h.2 ne01, h.2.2, absurd h.1 ne01], fun h => .inr (.inl ⟨rfl, rfl, h⟩)⟩
theorem fl11 {L : Set 𝔐.N} {a b : 𝔐.N} : Less (FL L) (pair 1 a) (pair 1 b) ↔ Less L a b := by
  rw [fl, fst_pair, fst_pair, snd_pair, snd_pair]
  exact ⟨fun h => by rcases h with h | h | h; exacts [absurd h.1.symm ne01, absurd h.1.symm ne01, h.2.2], fun h => .inr (.inr ⟨rfl, rfl, h⟩)⟩
theorem fl01 {L : Set 𝔐.N} {a b : 𝔐.N} : Less (FL L) (pair 0 a) (pair 1 b) := by
  rw [fl, fst_pair, fst_pair]; exact .inl ⟨rfl, rfl⟩
theorem fl10 {L : Set 𝔐.N} {a b : 𝔐.N} : ¬ Less (FL L) (pair 1 a) (pair 0 b) := by
  rw [fl, fst_pair, fst_pair]
  intro h; rcases h with h | h | h
  exacts [ne01 h.1.symm, ne01 h.1.symm, ne01 h.2.1]
theorem fd0 {D : Set 𝔐.N} (n : 𝔐.N) : pair 0 n ∈ FD D := .inl (by rw [snd_pair])
theorem fd1 {D : Set 𝔐.N} {u : 𝔐.N} (h : u ∈ D) : pair 1 u ∈ FD D := .inr (by rw [snd_pair]; exact ⟨rfl, h⟩)
theorem fd_cases {D : Set 𝔐.N} {e : 𝔐.N} (h : e ∈ FD D) : (∃ n, e = pair 0 n) ∨ ∃ u, u ∈ D ∧ e = pair 1 u := h.imp (fun h => ⟨_, h⟩) fun h => ⟨_, h.2, h.1⟩
theorem ne_pair {a b : 𝔐.N} : ¬ pair 0 a = pair 1 b := fun h => ne01 (pair_inj h).1

/-- **ω + Y is a linear order.** -/
theorem sum_lin {D L : Set 𝔐.N} (l : Lin D L) : Lin (FD D) (FL L) where
  dom := by have := l.dom; exact set0 (by bdd [Fn0.memF this, Fn0.snd])
  graph := by have := l.graph; exact relSet_mem (by bdd [Fn0.less this, Fn0.fst, Fn0.snd])
  irr e h := by
    rcases fd_cases h with ⟨n, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [fl00]; exact RCA0.irrefl _
    · rw [fl11]; exact l.irr _ hu
  tr a b c ha hb hc h k := by
    rcases fd_cases ha with ⟨a, rfl⟩ | ⟨a, ha', rfl⟩ <;> rcases fd_cases hb with ⟨b, rfl⟩ | ⟨b, hb', rfl⟩ <;> rcases fd_cases hc with ⟨c, rfl⟩ | ⟨c, hc', rfl⟩
    · rw [fl00] at *; exact h.trans k
    · exact fl01
    · exact absurd k fl10
    · exact fl01
    · exact absurd h fl10
    · exact absurd h fl10
    · exact absurd k fl10
    · rw [fl11] at *; exact l.tr _ _ _ ha' hb' hc' h k
  tot a b ha hb := by
    rcases fd_cases ha with ⟨a, rfl⟩ | ⟨a, ha', rfl⟩ <;> rcases fd_cases hb with ⟨b, rfl⟩ | ⟨b, hb', rfl⟩
    · rw [fl00, fl00]; rcases lt_trichotomy a b with q | rfl | q
      exacts [.inl q, .inr (.inl rfl), .inr (.inr q)]
    · exact .inl fl01
    · exact .inr (.inr fl01)
    · rw [fl11, fl11]; rcases l.tot _ _ ha' hb' with q | rfl | q
      exacts [.inl q, .inr (.inl rfl), .inr (.inr q)]

/-! ### The map ω·ξ -/

/-- f = j + e. -/
def Sf (j e f : 𝔐.N) : Prop := (e = pair 0 (snd e) ∧ f = pair 0 (snd e + j)) ∨ (e = pair 1 (snd e) ∧ f = e)
theorem sf_sig : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Sf (v 0) (v 1) (v 2) := by unfold Sf; bdd [Fn0.snd]
theorem sf0 {j n f : 𝔐.N} : Sf j (pair 0 n) f ↔ f = pair 0 (n + j) := by
  rw [Sf, snd_pair]; exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 ne_pair, fun h => .inl ⟨rfl, h⟩⟩
theorem sf1 {j u f : 𝔐.N} : Sf j (pair 1 u) f ↔ f = pair 1 u := by
  rw [Sf, snd_pair]; exact ⟨fun h => h.elim (fun h => absurd h.1.symm ne_pair) fun h => h.2, fun h => .inr ⟨rfl, h⟩⟩
theorem Sf.cases {j e f : 𝔐.N} (h : Sf j e f) : (∃ n, e = pair 0 n ∧ f = pair 0 (n + j)) ∨ ∃ u, e = pair 1 u ∧ f = pair 1 u :=
  h.elim (fun h => .inl ⟨_, h⟩) fun h => .inr ⟨_, h.1, h.2.trans h.1⟩
theorem Sf.le {j e f : 𝔐.N} (h : Sf j e f) : e ≤ f := by
  rcases h.cases with ⟨n, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
  exacts [pair_mono le_rfl le_self_add, le_rfl]
theorem sf_ex {D : Set 𝔐.N} {e : 𝔐.N} (h : e ∈ FD D) (j : 𝔐.N) : ∃ f, Sf j e f ∧ f ∈ FD D := by
  rcases fd_cases h with ⟨n, rfl⟩ | ⟨u, hu, rfl⟩
  exacts [⟨_, sf0.mpr rfl, fd0 _⟩, ⟨_, sf1.mpr rfl, fd1 hu⟩]
theorem Sf.dom {D : Set 𝔐.N} {j e f : 𝔐.N} (h : Sf j e f) (k : f ∈ FD D) : e ∈ FD D := by
  rcases h.cases with ⟨n, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
  exacts [fd0 _, k]
theorem sf_zero {D : Set 𝔐.N} {e f : 𝔐.N} (h : e ∈ FD D) : Sf 0 e f ↔ f = e := by
  rcases fd_cases h with ⟨n, rfl⟩ | ⟨u, -, rfl⟩
  · rw [sf0, _root_.add_zero]
  · rw [sf1]
theorem Sf.comp {j e f g : 𝔐.N} (h : Sf 1 e f) : Sf j f g ↔ Sf (j + 1) e g := by
  rcases h.cases with ⟨n, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
  · rw [sf0, sf0, _root_.add_assoc, _root_.add_comm 1 j]
  · rw [sf1, sf1]
/-- Adding j respects the order of the exponents. -/
theorem sf_PI (L : Set 𝔐.N) (j : 𝔐.N) : PI (FL L) (FL L) (Sf j) := fun e f e' f' h h' => by
  rcases h.cases with ⟨n, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> rcases h'.cases with ⟨n', rfl, rfl⟩ | ⟨u', rfl, rfl⟩
  · rw [fl00, fl00, add_lt_add_iff_right]
    exact ⟨Iff.rfl, fun h => by rw [(pair_inj h).2], fun h => by rw [add_right_cancel (pair_inj h).2]⟩
  · exact ⟨iff_of_true fl01 fl01, iff_of_false ne_pair ne_pair⟩
  · exact ⟨iff_of_false fl10 fl10, iff_of_false (fun h => ne_pair h.symm) fun h => ne_pair h.symm⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩

/-- x = ω·z. -/
def ShR (z x : 𝔐.N) : Prop := SeqR (Sf 1) z x
theorem sh_sig {n : ℕ} {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => ShR (a v) (b v) :=
  Fn0.seqR (R := Sf 1) (by have := sf_sig (𝔐 := 𝔐); exact this.app3 (.const _) (.var 0) (.var 1)) ha hb

section
variable {D L : Set 𝔐.N} (l : Lin D L)

/-- A relation that respects the order brings names to names. -/
theorem PI.pw {D L D' L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (P : PI L L' R) {x y : 𝔐.N} (h : SeqR R x y) (hx : x ∈ Pw D L) (d : ∀ i, i < len y → ent y i ∈ D') : y ∈ Pw D' L' :=
  ⟨h.2.1, d, fun i hi j hj q => hx.2.2 i (h.2.2.1 ▸ hi) j hj ((P _ _ _ _ (h.2.2.2 j (h.2.2.1 ▸ hj.trans hi)) (h.2.2.2 i (h.2.2.1 ▸ hi))).1.mpr q)⟩

theorem sh_ex {z : 𝔐.N} (hz : z ∈ Pw (FD D) (FL L)) : ∃ x, x ∈ Pw (FD D) (FL L) ∧ ShR z x := by
  obtain ⟨x, h1, h2, h3⟩ := exists_seq (R := fun k f => Sf 1 (ent z k) f) (by have := sf_sig (𝔐 := 𝔐); bdd [this.app3, Fn0.ent]) (len z) fun k hk => by
    obtain ⟨f, hf, -⟩ := sf_ex (hz.2.1 k hk) 1; exact ⟨f, hf⟩
  have S : ShR z x := ⟨hz.1, h1, h2.symm, h3⟩
  refine ⟨x, PI.pw (sf_PI L 1) S hz fun k hk => ?_, S⟩
  obtain ⟨f, hf, d⟩ := sf_ex (hz.2.1 k (h2 ▸ hk)) 1
  exact ((sf_PI L 1) _ _ _ _ hf (h3 k (h2 ▸ hk))).2.mp rfl ▸ d

/-- **The values of ω·ξ are the names without the exponent 0.** -/
theorem val_no {x : 𝔐.N} (hx : x ∈ Pw (FD D) (FL L)) : (∃ z, z ∈ Pw (FD D) (FL L) ∧ ShR z x) ↔ ∀ k, k < len x → ¬ ent x k = pair 0 0 := by
  constructor
  · rintro ⟨z, -, S⟩ k hk e
    rcases (S.2.2.2 k (S.2.2.1 ▸ hk)).cases with ⟨n, -, h⟩ | ⟨u, -, h⟩
    · exact succ_ne_zero n (pair_inj (h.symm.trans e)).2
    · exact ne_pair (e.symm.trans h)
  · intro h
    obtain ⟨z, h1, h2, h3⟩ := exists_seq (R := fun k f => Sf 1 f (ent x k)) (by have := sf_sig (𝔐 := 𝔐); bdd [this.app3, Fn0.ent]) (len x) fun k hk => by
      rcases fd_cases (hx.2.1 k hk) with ⟨n, e⟩ | ⟨u, -, e⟩
      · rcases zero_or_succ n with rfl | ⟨n, rfl⟩
        · exact absurd e (h k hk)
        · exact ⟨pair 0 n, sf0.mpr e⟩
      · exact ⟨pair 1 u, sf1.mpr e⟩
    have S : ShR z x := ⟨h1, hx.1, h2, fun k hk => h3 k (h2 ▸ hk)⟩
    exact ⟨z, PI.pw (sf_PI L 1).symm S.symm hx fun k hk => (h3 k (h2 ▸ hk)).dom (hx.2.1 k (h2 ▸ hk)), S⟩

include l
/-- **The map ω·ξ on the names over ω + Y is a function of the model**, and it is this one. -/
theorem mul_map : ∃ F, ∃ f : IsFun F, MulF (FD D) (FL L) f.val ∧ ∀ z, z ∈ Pw (FD D) (FL L) → ShR z (f.val z) := by
  have hD := (pw_lin (sum_lin l)).dom
  have P := sf_PI L 1
  obtain ⟨f, h⟩ := fun1 (R := fun z x : 𝔐.N => (z ∈ Pw (FD D) (FL L) ∧ ShR z x) ∨ (¬ z ∈ Pw (FD D) (FL L) ∧ x = 0)) (Sig0.sig1 (by bdd [Fn0.memF hD, sh_sig])) (fun z => by
    by_cases hz : z ∈ Pw (FD D) (FL L)
    · obtain ⟨x, -, h⟩ := sh_ex hz; exact ⟨x, .inl ⟨hz, h⟩⟩
    · exact ⟨0, .inr ⟨hz, rfl⟩⟩) fun z x x' h h' => by
      rcases h with ⟨h, k⟩ | ⟨h, k⟩ <;> rcases h' with ⟨h', k'⟩ | ⟨h', k'⟩
      exacts [P.eq k k' rfl, absurd h h', absurd h' h, k.trans k'.symm]
  have s (z : 𝔐.N) (hz : z ∈ Pw (FD D) (FL L)) : ShR z (f.val z) := (h z).elim (fun h => h.2) fun h => absurd hz h.1
  have d (z : 𝔐.N) (hz : z ∈ Pw (FD D) (FL L)) : f.val z ∈ Pw (FD D) (FL L) := by obtain ⟨x, hx, k⟩ := sh_ex hz; exact P.eq k (s z hz) rfl ▸ hx
  refine ⟨_, f, ⟨d, fun a b c ha hb hc => (add_PI P (s a ha) (s b hb) (s c hc)).mp, fun a b ha hb => P.lex (s a ha) (s b hb), fun y hy => ?_⟩, s⟩
  have e : (∃ x, x ∈ Pw (FD D) (FL L) ∧ f.val x = y) ↔ ∃ z, z ∈ Pw (FD D) (FL L) ∧ ShR z y :=
    exists_congr fun z => and_congr_right fun hz => ⟨fun e => e ▸ s z hz, fun k => P.eq (s z hz) k rfl⟩
  rw [e, val_no hy]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rcases fd_cases (hy.2.1 i hi) with ⟨n, e⟩ | ⟨u, -, e⟩ <;> rw [e]
  · rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · refine iff_of_false (fun h => h rfl) ?_
      rintro ⟨v, hv, q⟩
      rcases fd_cases hv with ⟨n, rfl⟩ | ⟨u, -, rfl⟩
      · exact not_lt_zero _ (fl00.mp q)
      · exact fl10 q
    · exact iff_of_true (fun h => succ_ne_zero n (pair_inj h).2) ⟨pair 0 n, fd0 n, fl00.mpr (lt_succ_self n)⟩
  · exact iff_of_true (fun h => ne_pair h.symm) ⟨pair 0 0, fd0 0, fl01⟩
end

/-! ### Closed tuples, data and types -/

/-- **Closed tuples for the level with ω·ξ.** -/
def ClosedM (D L : Set 𝔐.N) (y : 𝔐.N) : Prop := ClosedB (FD D) (FL L) 0 y ∧ ∀ z, z ∈ Pw (FD D) (FL L) → ∀ q, q < len y → ShR z (ent y q) → ∃ r, r < len y ∧ ent y r = z
/-- f is the code of a true fact on ω·ξ about y: (0, (p, q)) for "y_q = ω·y_p", (1, q) for "y_q is a value of ω·ξ". -/
def FctS (D L : Set 𝔐.N) (y f : 𝔐.N) : Prop := (∃ p, p < len y ∧ ∃ q, q < len y ∧ (f = pair 0 (pair p q) ∧ ShR (ent y p) (ent y q))) ∨ ∃ q, q < len y ∧ (f = pair 1 q ∧ ∃ z, z ∈ Pw (FD D) (FL L) ∧ ShR z (ent y q))
/-- **P is the datum of y**: the datum without S, and the list of the facts on ω·ξ. -/
def DatM (D L : Set 𝔐.N) (P y : 𝔐.N) : Prop := P = pair (fst P) (snd P) ∧ DatB (FD D) (FL L) 0 (fst P) y ∧ Tup Set.univ (NLt 𝔐) (len (snd P)) (snd P) ∧ ∀ f, (∃ i, i < len (snd P) ∧ ent (snd P) i = f) ↔ FctS D L y f
/-- **y is the least closed superset of the points of s.** -/
def HullM (D L : Set 𝔐.N) (s y : 𝔐.N) : Prop := (ClosedM D L y ∧ Has y s) ∧ ∀ y', ClosedM D L y' → Has y' s → ∀ p, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p
/-- **t is the type of s.** -/
def TypM (D L : Set 𝔐.N) (s t : 𝔐.N) : Prop := ∃ y, HullM D L s y ∧ (t = pair (fst t) (snd t) ∧ DatM D L (fst t) y ∧ Plc y s (snd t))

/-- z is a beginning of x with j subtracted from the finite exponents. -/
def DnR (j z x : 𝔐.N) : Prop := len z ≤ len x ∧ ∀ k, k < len z → Sf j (ent z k) (ent x k)
theorem dn_sig : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => DnR (v 0) (v 1) (v 2) := by
  have := sf_sig (𝔐 := 𝔐)
  unfold DnR; bdd [this.app3, Fn0.len, Fn0.ent]
/-- The members of y are 0 and such beginnings of points. -/
def OwnM (s y : 𝔐.N) : Prop := ∀ p, p < len y → len (ent y p) = 0 ∨ ∃ i, i < len s ∧ ∃ j, j < s + 1 ∧ DnR j (ent y p) (ent s i)

section
variable {D L : Set 𝔐.N} (l : Lin D L)

theorem dn_mem {y x : 𝔐.N} (l : Lin D L) (hy : ClosedM D L y) (h : ∃ p, p < len y ∧ ent y p = x) : ∀ j, ∀ z, z ∈ Pw (FD D) (FL L) ∧ DnR j z x → ∃ p, p < len y ∧ ent y p = z := by
  have hD := (pw_lin (sum_lin l)).dom
  have dn := dn_sig (𝔐 := 𝔐)
  refine pi_induction (Pi1.mk (R := fun w z => z ∈ Pw (FD D) (FL L) ∧ DnR (w 0) z x → ∃ p, p < len y ∧ ent y p = z) (by bdd [Fn0.memF hD, dn.app3, Fn0.len, Fn0.ent])) (fun z ⟨hz, b1, b2⟩ => ?_) fun j ih z ⟨hz, b1, b2⟩ => ?_
  · exact closed_beg hy.1 h hz.1 ⟨b1, fun k hk => ((sf_zero (hz.2.1 k hk)).mp (b2 k hk)).symm⟩
  · obtain ⟨w, hw, S⟩ := sh_ex hz
    obtain ⟨q, hq, rfl⟩ := ih w ⟨hw, S.2.2.1 ▸ b1, fun k hk => (S.2.2.2 k (S.2.2.1 ▸ hk)).comp.mpr (b2 k (S.2.2.1 ▸ hk))⟩
    exact hy.2 z hz q hq S

include l
theorem own_hullM {s y : 𝔐.N} (hy : ClosedM D L y) (h : Has y s) (o : OwnM s y) : HullM D L s y := by
  refine ⟨⟨hy, h⟩, fun y' hy' h' p hp => ?_⟩
  rcases o p hp with e | ⟨i, hi, j, -, b⟩
  · obtain ⟨q, hq, e'⟩ := hy'.1.zero
    exact ⟨q, hq, (eq_nil (hy'.1.tup.dom q hq).1 e').trans (eq_nil (hy.1.tup.dom p hp).1 e).symm⟩
  · exact dn_mem l hy' (h' i hi) j _ ⟨hy.1.tup.dom p hp, b⟩

theorem ownM_ex {m s : 𝔐.N} (hs : Pts (FD D) (FL L) m s) : ∃ y, ClosedM D L y ∧ Has y s ∧ OwnM s y := by
  obtain ⟨h1, rfl, h3⟩ := hs
  have o := sum_lin l
  have hD := (pw_lin o).dom
  have dn := dn_sig (𝔐 := 𝔐)
  let S (z : 𝔐.N) : Prop := z ∈ Pw (FD D) (FL L) ∧ (len z = 0 ∨ ∃ i, i < len s ∧ ∃ j, j < s + 1 ∧ DnR j z (ent s i))
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0) := by simp only [S]; bdd [Fn0.memF hD, dn.app3, Fn0.len, Fn0.ent]
  obtain ⟨w, hw⟩ := cert_ex (s + 1) s
  have bd (z : 𝔐.N) (h : S z) : z < w + 1 := by
    obtain ⟨h1, h | ⟨i, -, j, -, h2, h3⟩⟩ := h
    · rw [eq_nil h1.1 h]; exact pos_iff_ne_zero.mpr (succ_ne_zero _)
    · exact (hw.bd h1.1 (h2.trans ((len_le _).trans (ent_le _ _))) fun k hk =>
        (lt_succ_le _ _).mpr ((h3 k hk).le.trans ((ent_le _ _).trans (ent_le _ _)))).trans (lt_succ_self w)
  have pre (x z : 𝔐.N) (h : S x) (hz : IsSeq z) (le : len z ≤ len x) (e : ∀ i, i < len z → ent z i = ent x i) : S z := by
    refine ⟨pw_pre hz h.1 le e, ?_⟩
    rcases h.2 with h | ⟨i, hi, j, hj, h2, h3⟩
    · exact .inl (le_antisymm (h ▸ le) _root_.zero_le)
    · exact .inr ⟨i, hi, j, hj, le.trans h2, fun k hk => e k hk ▸ h3 k (hk.trans_le le)⟩
  obtain ⟨y, y1, y2⟩ := closed_mk o pw_nil hS (fun z h => h.1) bd ⟨pw_nil, .inl len_zero⟩ pre (fun x z h hz a => add0_eq o hz.1 h.1.1 a ▸ h)
  refine ⟨y, ⟨y1, fun z hz q hq a => (y2 z).mpr ⟨hz, ?_⟩⟩, fun i hi => (y2 _).mpr ⟨h3 i hi, .inr ⟨i, hi, 0, pos_iff_ne_zero.mpr (succ_ne_zero _), le_rfl, fun k hk => (sf_zero ((h3 i hi).2.1 k hk)).mpr rfl⟩⟩, fun p hp => ((y2 _).mp ⟨p, hp, rfl⟩).2⟩
  -- one more step down
  obtain ⟨-, -, a1, a2⟩ := a
  rcases ((y2 _).mp ⟨q, hq, rfl⟩).2 with h | ⟨i, hi, j, hj, b1, b2⟩
  · exact .inl (a1.trans h)
  · have b3 (k : 𝔐.N) (hk : k < len z) : Sf (j + 1) (ent z k) (ent (ent s i) k) := (a2 k hk).comp.mp (b2 k (a1 ▸ hk))
    by_cases c : ∃ k, k < len z ∧ ∃ n, ent z k = pair 0 n
    · obtain ⟨k, hk, n, e⟩ := c
      have e' := sf0.mp (e ▸ b3 k hk)
      have : j + 1 ≤ s := le_add_self.trans ((snd_le_pair 0 (n + (j + 1))).trans (e' ▸ (ent_le _ _).trans (ent_le _ _)))
      exact .inr ⟨i, hi, j + 1, (lt_succ_le _ _).mpr this, a1 ▸ b1, b3⟩
    · refine .inr ⟨i, hi, 0, pos_iff_ne_zero.mpr (succ_ne_zero _), a1 ▸ b1, fun k hk => ?_⟩
      rcases (b3 k hk).cases with ⟨n, e, -⟩ | ⟨u, e, e'⟩
      · exact absurd ⟨k, hk, n, e⟩ c
      · rw [e, e']; exact sf1.mpr rfl

/-- **The hull**: 0 and the beginnings of the points with a number subtracted from the finite exponents. -/
theorem hullM_iff {m s y : 𝔐.N} (hs : Pts (FD D) (FL L) m s) : HullM D L s y ↔ ClosedM D L y ∧ Has y s ∧ OwnM s y := by
  refine ⟨fun h => ⟨h.1.1, h.1.2, fun p hp => ?_⟩, fun h => own_hullM l h.1 h.2.1 h.2.2⟩
  obtain ⟨y', h1, h2, h3⟩ := ownM_ex l hs
  obtain ⟨q, hq, e⟩ := h.2 y' h1 h2 p hp
  exact e ▸ h3 q hq
theorem hullM_uniq {s y y' : 𝔐.N} (h : HullM D L s y) (h' : HullM D L s y') : y = y' :=
  (tup_ext (pw_lin (sum_lin l)) h.1.1.1.tup h'.1.1.1.tup fun _ => ⟨fun ⟨p, hp, e⟩ => e ▸ h.2 y' h'.1.1 h'.1.2 p hp, fun ⟨p, hp, e⟩ => e ▸ h'.2 y h.1.1 h.1.2 p hp⟩).2

/-- The datum, by a bounded condition. -/
theorem datM_sig : ∃ T : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => T (v 0) (v 1)) ∧ ∀ y, (∀ p, p < len y → ent y p ∈ Pw (FD D) (FL L)) → ∀ P, DatM D L P y ↔ T P y := by
  obtain ⟨T, hT, e⟩ := dat_sig (sum_lin l) (B := (0 : 𝔐.N)) pw_nil
  let F (y f : 𝔐.N) : Prop := (∃ p, p < len y ∧ ∃ q, q < len y ∧ (f = pair 0 (pair p q) ∧ ShR (ent y p) (ent y q))) ∨ ∃ q, q < len y ∧ (f = pair 1 q ∧ ∀ k, k < len (ent y q) → ¬ ent (ent y q) k = pair 0 0)
  refine ⟨fun P y => P = pair (fst P) (snd P) ∧ T (fst P) y ∧ Tup Set.univ (NLt 𝔐) (len (snd P)) (snd P) ∧ ∀ f, f < pair 1 (pair (len y) (len y)) + P + 1 → ((∃ i, i < len (snd P) ∧ ent (snd P) i = f) ↔ F y f), ?_, fun y hy P => ?_⟩
  · simp only [F]; bdd [hT.app2, sh_sig, Fn0.tup nlt_lin, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]
  · have fe (f : 𝔐.N) : FctS D L y f ↔ F y f := or_congr Iff.rfl (exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => val_no (hy q hq))
    refine and_congr_right fun _ => and_congr (e y hy _) (and_congr_right fun _ => ?_)
    simp only [fe]
    refine ⟨fun h f _ => h f, fun h f => ?_⟩
    by_cases hf : f < pair 1 (pair (len y) (len y)) + P + 1
    · exact h f hf
    · refine iff_of_false ?_ ?_
      · rintro ⟨i, -, rfl⟩
        exact hf ((lt_succ_le _ _).mpr (((ent_le _ _).trans (snd_le _)).trans le_add_self))
      · intro k
        refine hf ((lt_succ_le _ _).mpr (le_trans ?_ le_self_add))
        rcases k with ⟨p, hp, q, hq, rfl, -⟩ | ⟨q, hq, rfl, -⟩
        · exact pair_mono _root_.zero_le (pair_mono hp.le hq.le)
        · exact pair_mono le_rfl (hq.le.trans (fst_le_pair _ _))
theorem datM_ex {y : 𝔐.N} (hy : ∀ p, p < len y → ent y p ∈ Pw (FD D) (FL L)) : ∃ P, DatM D L P y := by
  obtain ⟨P, hP⟩ := datB_ex (sum_lin l) pw_nil hy
  have fe (f : 𝔐.N) : FctS D L y f ↔ ((∃ p, p < len y ∧ ∃ q, q < len y ∧ (f = pair 0 (pair p q) ∧ ShR (ent y p) (ent y q))) ∨ ∃ q, q < len y ∧ (f = pair 1 q ∧ ∀ k, k < len (ent y q) → ¬ ent (ent y q) k = pair 0 0)) :=
    or_congr Iff.rfl (exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => val_no (hy q hq))
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => FctS D L y (v 0) := by simp only [fe]; bdd [sh_sig, Fn0.len, Fn0.ent]
  obtain ⟨s, s1, s2⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) hS (fun _ _ => Set.mem_univ _) (pair 1 (pair (len y) (len y)) + 1)
  refine ⟨pair P s, ?_⟩
  unfold DatM; rw [fst_pair, snd_pair]
  refine ⟨rfl, hP, s1, fun f => (s2 f).trans ⟨fun h => h.2, fun h => ⟨(lt_succ_le _ _).mpr ?_, h⟩⟩⟩
  rcases h with ⟨p, hp, q, hq, rfl, -⟩ | ⟨q, hq, rfl, -⟩
  · exact pair_mono _root_.zero_le (pair_mono hp.le hq.le)
  · exact pair_mono le_rfl (hq.le.trans (fst_le_pair _ _))
omit l in
theorem datM_uniq {y P P' : 𝔐.N} (h : DatM D L P y) (h' : DatM D L P' y) : P = P' := by
  rw [h.1, h'.1, datB_uniq h.2.1 h'.2.1, (tup_ext nlt_lin h.2.2.1 h'.2.2.1 fun z => (h.2.2.2 z).trans (h'.2.2.2 z).symm).2]

/-- **Every tuple of points has a type.** -/
theorem typM_ex {m s : 𝔐.N} (hs : Pts (FD D) (FL L) m s) : ∃ t, TypM D L s t := by
  obtain ⟨y, h⟩ := ownM_ex l hs
  have h := (hullM_iff l hs).mpr h
  obtain ⟨P, hP⟩ := datM_ex l h.1.1.1.tup.dom
  obtain ⟨σ, hσ⟩ := plc_ex (sum_lin l) h.1.2
  exact ⟨pair P σ, y, h, by rw [fst_pair, snd_pair], by rw [fst_pair]; exact hP, by rw [snd_pair]; exact hσ⟩
/-- **It has only one.** -/
theorem typM_uniq {s t t' : 𝔐.N} (h : TypM D L s t) (h' : TypM D L s t') : t = t' := by
  obtain ⟨y, a, a1, a2, a3, a4, a5⟩ := h; obtain ⟨y', b, b1, b2, b3, b4, b5⟩ := h'
  obtain rfl := hullM_uniq l a b
  rw [a1, b1, datM_uniq a2 b2, seq_ext a3 b3 (a4.trans b4.symm) fun i hi => ?_]
  have hi := a4 ▸ hi
  exact (a.1.1.1.tup.eq_iff (pw_lin (sum_lin l)) (a5 i hi).1 (b5 i hi).1).mp ((a5 i hi).2.trans (b5 i hi).2.symm)
end

/-! ### Two worlds -/

/-- The relation on ω + Y given by one on Y: finite exponents are kept. -/
def RM (R : 𝔐.N → 𝔐.N → Prop) (e f : 𝔐.N) : Prop := (e = pair 0 (snd e) ∧ f = e) ∨ (e = pair 1 (snd e) ∧ f = pair 1 (snd f) ∧ R (snd e) (snd f))
theorem rm_sig {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => RM R (v 0) (v 1) := by unfold RM; bdd [h.app2, Fn0.snd]
theorem rm0 {R : 𝔐.N → 𝔐.N → Prop} (n : 𝔐.N) : RM R (pair 0 n) (pair 0 n) := .inl (by rw [snd_pair]; exact ⟨rfl, rfl⟩)
theorem rm1 {R : 𝔐.N → 𝔐.N → Prop} {u v : 𝔐.N} (h : R u v) : RM R (pair 1 u) (pair 1 v) := .inr (by rw [snd_pair, snd_pair]; exact ⟨rfl, rfl, h⟩)
theorem RM.cases {R : 𝔐.N → 𝔐.N → Prop} {e f : 𝔐.N} (h : RM R e f) : (∃ n, e = pair 0 n ∧ f = pair 0 n) ∨ ∃ u v, e = pair 1 u ∧ f = pair 1 v ∧ R u v :=
  h.elim (fun h => .inl ⟨_, h.1, h.2.trans h.1⟩) fun h => .inr ⟨_, _, h⟩
theorem RM.flip {R : 𝔐.N → 𝔐.N → Prop} {e f : 𝔐.N} (h : RM R e f) : RM (fun x y => R y x) f e := by
  rcases h.cases with ⟨n, rfl, rfl⟩ | ⟨u, v, rfl, rfl, k⟩
  exacts [rm0 n, rm1 k]
theorem seq_flip {R : 𝔐.N → 𝔐.N → Prop} {x y : 𝔐.N} (h : SeqR (RM R) x y) : SeqR (RM fun x y => R y x) y x := ⟨h.2.1, h.1, h.2.2.1.symm, fun i hi => (h.2.2.2 i (h.2.2.1 ▸ hi)).flip⟩

section
variable {D L D' L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (P : PI L L' R)
include P
theorem rm_PI : PI (FL L) (FL L') (RM R) := fun e f e' f' h h' => by
  rcases h.cases with ⟨n, rfl, rfl⟩ | ⟨u, v, rfl, rfl, k⟩ <;> rcases h'.cases with ⟨n', rfl, rfl⟩ | ⟨u', v', rfl, rfl, k'⟩
  · rw [fl00, fl00]; exact ⟨Iff.rfl, Iff.rfl⟩
  · exact ⟨iff_of_true fl01 fl01, iff_of_false ne_pair ne_pair⟩
  · exact ⟨iff_of_false fl10 fl10, iff_of_false (fun h => ne_pair h.symm) fun h => ne_pair h.symm⟩
  · obtain ⟨a, b⟩ := P _ _ _ _ k k'
    rw [fl11, fl11]
    exact ⟨a, fun h => by rw [b.mp (pair_inj h).2], fun h => by rw [b.mpr (pair_inj h).2]⟩
/-- It commutes with the addition of j. -/
theorem rm_sf {j e f e' f' : 𝔐.N} (h : RM R e e') (k : RM R f f') : Sf j e f ↔ Sf j e' f' := by
  rcases h.cases with ⟨n, rfl, rfl⟩ | ⟨u, v, rfl, rfl, a⟩ <;> rcases k.cases with ⟨n', rfl, rfl⟩ | ⟨u', v', rfl, rfl, a'⟩
  · exact Iff.rfl
  · rw [sf0, sf0]; exact iff_of_false (fun h => ne_pair h.symm) fun h => ne_pair h.symm
  · rw [sf1, sf1]; exact iff_of_false ne_pair ne_pair
  · rw [sf1, sf1]
    have := (P _ _ _ _ a' a).2
    exact ⟨fun h => by rw [this.mp (pair_inj h).2], fun h => by rw [this.mpr (pair_inj h).2]⟩
theorem sh_two {z x z' x' : 𝔐.N} (hz : SeqR (RM R) z z') (hx : SeqR (RM R) x x') (h : ShR z x) : ShR z' x' := by
  refine ⟨hz.2.1, hx.2.1, hz.2.2.1.symm.trans (h.2.2.1.trans hx.2.2.1), fun k hk => ?_⟩
  have hk := hz.2.2.1.symm ▸ hk
  exact (rm_sf P (hz.2.2.2 k hk) (hx.2.2.2 k (h.2.2.1 ▸ hk))).mp (h.2.2.2 k hk)

/-- **Images of beginnings with j subtracted.** -/
theorem img_ex (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) {j x x' z : 𝔐.N} (hx : SeqR (RM R) x x') (hx' : x' ∈ Pw (FD D') (FL L')) (hz : z ∈ Pw (FD D) (FL L)) (h : DnR j z x) :
    ∃ z', SeqR (RM R) z z' ∧ z' ∈ Pw (FD D') (FL L') ∧ DnR j z' x' := by
  have rs := rm_sig hR
  have ex (k : 𝔐.N) (hk : k < len z) : ∃ f, RM R (ent z k) f ∧ f ∈ FD D' := by
    have hk' := hk.trans_le h.1
    rcases (h.2 k hk).cases with ⟨n, e, -⟩ | ⟨u, e, e'⟩
    · rw [e]; exact ⟨_, rm0 n, fd0 n⟩
    · rw [e, ← e']; exact ⟨_, hx.2.2.2 k hk', hx'.2.1 k (hx.2.2.1 ▸ hk')⟩
  obtain ⟨z', h1, h2, h3⟩ := exists_seq (R := fun k f => RM R (ent z k) f) (by bdd [rs.app2, Fn0.ent]) (len z) fun k hk => by obtain ⟨f, hf, -⟩ := ex k hk; exact ⟨f, hf⟩
  have S : SeqR (RM R) z z' := ⟨hz.1, h1, h2.symm, h3⟩
  refine ⟨z', S, PI.pw (rm_PI P) S hz fun k hk => ?_, by rw [h2, ← hx.2.2.1]; exact h.1, fun k hk => ?_⟩
  · have hk := h2 ▸ hk
    obtain ⟨f, hf, d⟩ := ex k hk
    exact (rm_PI P _ _ _ _ hf (h3 k hk)).2.mp rfl ▸ d
  · have hk := h2 ▸ hk
    exact (rm_sf P (h3 k hk) (hx.2.2.2 k (hk.trans_le h.1))).mp (h.2 k hk)

theorem fctS_two (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) {y c f : 𝔐.N} (e : len c = len y) (h : ∀ p, p < len y → SeqR (RM R) (ent y p) (ent c p)) (w : ∀ p, p < len y → ent c p ∈ Pw (FD D') (FL L')) (k : FctS D L y f) : FctS D' L' c f := by
  unfold FctS; rw [e]
  rcases k with ⟨p, hp, q, hq, k, z⟩ | ⟨q, hq, k, z, hz, S⟩
  · exact .inl ⟨p, hp, q, hq, k, sh_two P (h p hp) (h q hq) z⟩
  · obtain ⟨z', a, b, c1, c2⟩ := img_ex P hR (h q hq) (w q hq) hz ⟨S.2.2.1.le, S.2.2.2⟩
    exact .inr ⟨q, hq, k, z', b, a.2.1, (w q hq).1, a.2.2.1.symm.trans (S.2.2.1.trans (h q hq).2.2.1), c2⟩
/-- **The datum is the same in both worlds.** -/
theorem datM_two (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) {y c Q : 𝔐.N} (e : len c = len y) (h : ∀ p, p < len y → SeqR (RM R) (ent y p) (ent c p)) (v : ∀ p, p < len y → ent y p ∈ Pw (FD D) (FL L)) (w : ∀ p, p < len y → ent c p ∈ Pw (FD D') (FL L')) :
    DatM D L Q y ↔ DatM D' L' Q c := by
  refine and_congr_right fun _ => and_congr (dat_two (rm_PI P) e h v w) (and_congr_right fun _ => forall_congr' fun f => ?_)
  rw [show FctS D L y f ↔ FctS D' L' c f from ⟨fctS_two P hR e h w, fctS_two P.symm (hR.app2 (.var 1) (.var 0)) e.symm (fun p hp => seq_flip (h p (e ▸ hp))) fun p hp => v p (e ▸ hp)⟩]

/-- **The image of a closed tuple is closed.** -/
theorem clsM_two (l : Lin D L) (l' : Lin D' L') (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) {y c : 𝔐.N} (hc : IsSeq c) (e : len c = len y) (h : ∀ p, p < len y → SeqR (RM R) (ent y p) (ent c p)) (w : ∀ p, p < len y → ent c p ∈ Pw (FD D') (FL L'))
    (hy : ClosedM D L y) : ClosedM D' L' c := by
  refine ⟨cls_two (sum_lin l) (sum_lin l') (rm_PI P) hc e h w hy.1, fun z' hz' q hq S => ?_⟩
  have hq := e ▸ hq
  obtain ⟨z, a, b, c1, c2⟩ := img_ex P.symm (hR.app2 (.var 1) (.var 0)) (seq_flip (h q hq)) (hy.1.tup.dom q hq) hz' ⟨S.2.2.1.le, S.2.2.2⟩
  obtain ⟨r, hr, rfl⟩ := hy.2 z b q hq ⟨a.2.1, (hy.1.tup.dom q hq).1, a.2.2.1.symm.trans (S.2.2.1.trans (h q hq).2.2.1.symm), c2⟩
  exact ⟨r, e.symm ▸ hr, (rm_PI P).eq (h r hr) (seq_flip a) rfl⟩

/-- **The type is the same in both worlds.** -/
theorem typM_ren (l : Lin D L) (l' : Lin D' L') (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) {m s s' t : 𝔐.N} (hs : Pts (FD D) (FL L) m s) (hs' : Pts (FD D') (FL L') m s') (h : ∀ i, i < m → SeqR (RM R) (ent s i) (ent s' i)) (k : TypM D L s t) : TypM D' L' s' t := by
  obtain ⟨y, k0, k1, k2, k3, k4, k5⟩ := k
  obtain ⟨hy, hh, ho⟩ := (hullM_iff l hs).mp k0
  have es : len s = m := hs.2.1
  have es' : len s' = m := hs'.2.1
  have im (p : 𝔐.N) (hp : p < len y) : ∃ z, SeqR (RM R) (ent y p) z ∧ z ∈ Pw (FD D') (FL L') := by
    have yp := hy.1.tup.dom p hp
    rcases ho p hp with e | ⟨i, hi, j, -, b⟩
    · rw [eq_nil yp.1 e]; exact ⟨0, seq0, pw_nil⟩
    · have hi := es ▸ hi
      obtain ⟨z, a, b, -⟩ := img_ex P hR (h i hi) (hs'.2.2 i hi) yp b
      exact ⟨z, a, b⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR (RM R) (ent y p) z) (by bdd [Fn0.seqR (rm_sig hR), Fn0.ent]) (len y) fun p hp => by obtain ⟨z, a, -⟩ := im p hp; exact ⟨z, a⟩
  have Q := rm_PI P
  have w (p : 𝔐.N) (hp : p < len y) : ent c p ∈ Pw (FD D') (FL L') := by obtain ⟨z, a, b⟩ := im p hp; rw [Q.eq (c3 p hp) a rfl]; exact b
  have pl (i : 𝔐.N) (hi : i < m) (p : 𝔐.N) (hp : p < len y) (e : ent y p = ent s i) : ent c p = ent s' i := Q.eq (c3 p hp) (h i hi) e
  have hc := clsM_two P l l' hR c1 c2 c3 w hy
  refine ⟨c, ⟨⟨hc, fun i hi => ?_⟩, fun y' hy' h' p hp => ?_⟩, k1, (datM_two P hR c2 c3 hy.1.tup.dom w).mp k2, k3, k4.trans (es.trans es'.symm), fun i hi => ?_⟩
  · have hi := es' ▸ hi
    obtain ⟨p, hp, e⟩ := hh i (es.symm ▸ hi)
    exact ⟨p, c2.symm ▸ hp, pl i hi p hp e⟩
  · have hp := c2 ▸ hp
    rcases ho p hp with e | ⟨i, hi, j, -, b⟩
    · obtain ⟨q, hq, e'⟩ := hy'.1.zero
      exact ⟨q, hq, (eq_nil (hy'.1.tup.dom q hq).1 e').trans (eq_nil (w p hp).1 ((c3 p hp).2.2.1.symm.trans e)).symm⟩
    · have hi := es ▸ hi
      obtain ⟨z, a, a1, a2⟩ := img_ex P hR (h i hi) (hs'.2.2 i hi) (hy.1.tup.dom p hp) b
      rw [Q.eq (c3 p hp) a rfl]
      exact dn_mem l' hy' (h' i (es'.symm ▸ hi)) j z ⟨a1, a2⟩
  · have hi := es' ▸ hi
    obtain ⟨a, b⟩ := k5 i (es.symm ▸ hi)
    exact ⟨c2.symm ▸ a, pl i hi _ a b⟩
end

/-! ### The facts fix the finite exponents -/

/-- A name whose last exponent is not 0 is a value of ω·ξ, and conversely. -/
theorem val_last {D L : Set 𝔐.N} {x i : 𝔐.N} (hx : x ∈ Pw (FD D) (FL L)) (h : len x = i + 1) : (∃ z, z ∈ Pw (FD D) (FL L) ∧ ShR z x) ↔ ¬ ent x i = pair 0 0 := by
  have hi : i < len x := h ▸ lt_succ_self i
  rw [val_no hx]
  refine ⟨fun k => k i hi, fun k j hj e => ?_⟩
  rcases ((lt_succ _ _).mp (h ▸ hj)) with q | rfl
  · refine hx.2.2 i hi j q ?_
    rw [e]
    rcases fd_cases (hx.2.1 i hi) with ⟨n, e'⟩ | ⟨u, -, e'⟩
    · rw [e'] at k ⊢; exact fl00.mpr (pos_iff_ne_zero.mpr fun z => k (by rw [z]))
    · rw [e']; exact fl01
  · exact k e

/-- **Closed tuples with the same datum have the same finite exponents at the same places.** -/
theorem fin_fix {D L D' L' : Set 𝔐.N} {P y y' : 𝔐.N} (hy : ClosedM D L y) (hy' : ClosedM D' L' y') (d : DatM D L P y) (d' : DatM D' L' P y') (e : ∀ p, p < len y → len (ent y p) = len (ent y' p))
    (x : ∀ p, p < len y → ∀ q, q < len y → ∀ i, i < len (ent y p) → i < len (ent y q) → ent (ent y p) i = ent (ent y q) i → ent (ent y' p) i = ent (ent y' q) i) :
    ∀ n, ∀ p, p < len y → ∀ i, i < len (ent y p) → ent (ent y p) i = pair 0 n → ent (ent y' p) i = pair 0 n := by
  have ln : len y' = len y := (pair_inj (d'.2.1.1.symm.trans d.2.1.1)).1
  have F (f : 𝔐.N) : FctS D L y f ↔ FctS D' L' y' f := (d.2.2.2 f).symm.trans (d'.2.2.2 f)
  have dm {p : 𝔐.N} (hp : p < len y) := hy.1.tup.dom p hp
  have dm' {p : 𝔐.N} (hp : p < len y) := hy'.1.tup.dom p (ln.symm ▸ hp)
  have V {q : 𝔐.N} (hq : q < len y) : (∃ z, z ∈ Pw (FD D) (FL L) ∧ ShR z (ent y q)) ↔ ∃ z, z ∈ Pw (FD D') (FL L') ∧ ShR z (ent y' q) := by
    constructor
    · intro h
      rcases (F (pair 1 q)).mp (.inr ⟨q, hq, rfl, h⟩) with ⟨_, _, _, _, k, _⟩ | ⟨q', _, k, h⟩
      · exact absurd k.symm ne_pair
      · rw [(pair_inj k).2]; exact h
    · intro h
      rcases (F (pair 1 q)).mpr (.inr ⟨q, ln.symm ▸ hq, rfl, h⟩) with ⟨_, _, _, _, k, _⟩ | ⟨q', _, k, h⟩
      · exact absurd k.symm ne_pair
      · rw [(pair_inj k).2]; exact h
  -- the beginning with i + 1 terms
  have pre {p i : 𝔐.N} (hp : p < len y) (hi : i < len (ent y p)) : ∃ q, q < len y ∧ len (ent y q) = i + 1 ∧ ent (ent y q) i = ent (ent y p) i ∧ ent (ent y' q) i = ent (ent y' p) i := by
    obtain ⟨q, hq, q1, q2⟩ := hy.1.prefixes hp _ ((succ_le _ _).mpr hi)
    have a := q2 i (lt_succ_self i)
    exact ⟨q, hq, q1, a, x q hq p hp i (q1 ▸ lt_succ_self i) hi a⟩
  refine induction _ (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (fun p hp i hi a => ?_) fun n ih p hp i hi a => ?_
  · obtain ⟨q, hq, q1, q2, q3⟩ := pre hp hi
    by_contra c
    have := (V hq).mpr ((val_last (dm' hq) ((e q hq).symm.trans q1)).mpr (q3 ▸ c))
    exact (val_last (dm hq) q1).mp this (q2.trans a)
  · obtain ⟨q, hq, q1, q2, q3⟩ := pre hp hi
    obtain ⟨z, hz, S⟩ := (val_last (dm hq) q1).mpr fun h => succ_ne_zero n (pair_inj ((q2.trans a).symm.trans h)).2
    obtain ⟨r, hr, rfl⟩ := hy.2 z hz q hq S
    have ri : i < len (ent y r) := by rw [S.2.2.1, q1]; exact lt_succ_self i
    have a1 := S.2.2.2 i ri
    rw [q2, a] at a1
    have a2 : ent (ent y r) i = pair 0 n := by
      rcases a1.cases with ⟨k, b, c⟩ | ⟨u, _, c⟩
      · rw [b, add_right_cancel (pair_inj c).2]
      · exact absurd c ne_pair
    have a3 := ih r hr i ri a2
    rcases (F (pair 0 (pair r q))).mp (.inl ⟨r, hr, q, hq, rfl, S⟩) with ⟨r', _, q', _, k, S'⟩ | ⟨_, _, k, _⟩
    · obtain ⟨rfl, rfl⟩ := pair_inj (pair_inj k).2
      have := S'.2.2.2 i (e r hr ▸ ri)
      rw [a3, sf0] at this
      exact q3.symm.trans this
    · exact absurd k ne_pair

/-- The relation between the elements of Y used in y and in y′. -/
def ExY (y y' u v : 𝔐.N) : Prop := ExpR y y' (pair 1 u) (pair 1 v)
theorem exY_sig (y y' : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ExY y y' (v 0) (v 1) := by unfold ExY ExpR; bdd [Fn0.len, Fn0.ent]
/-- **Closed tuples over one Y with the same datum**: the finite exponents are the same, those of Y correspond to each other in their order. -/
theorem same_dat {D L : Set 𝔐.N} (l : Lin D L) {P y y' : 𝔐.N} (hy : ClosedM D L y) (hy' : ClosedM D L y') (d : DatM D L P y) (d' : DatM D L P y') :
    PI L L (ExY y y') ∧ ∀ p, p < len y → SeqR (RM (ExY y y')) (ent y p) (ent y' p) := by
  have o := sum_lin l
  have C := ((dat_iff d.2.1 hy'.1.tup).mp d'.2.1).form o pw_nil hy.1
  have Q := C.PI o hy.1.tup
  have rl {p : 𝔐.N} (hp : p < len y) := C.rel hy.1.tup hp
  have ln : len y' = len y := C.seq.2
  have f1 := fin_fix hy hy' d d' (fun p hp => (rl hp).2.2.1) fun p hp q hq i hi hj a => (Q _ _ _ _ ((rl hp).2.2.2 i hi) ((rl hq).2.2.2 i hj)).2.mp a
  have f2 := fin_fix hy' hy d' d (fun p hp => (rl (ln ▸ hp)).2.2.1.symm) fun p hp q hq i hi hj a =>
    (Q _ _ _ _ ((rl (ln ▸ hp)).2.2.2 i ((rl (ln ▸ hp)).2.2.1 ▸ hi)) ((rl (ln ▸ hq)).2.2.2 i ((rl (ln ▸ hq)).2.2.1 ▸ hj))).2.mpr a
  refine ⟨fun u v u' v' a b => ?_, fun p hp => ?_⟩
  · obtain ⟨q1, q2⟩ := Q _ _ _ _ a b
    rw [fl11, fl11] at q1
    exact ⟨q1, fun e => (pair_inj (q2.mp (by rw [e]))).2, fun e => (pair_inj (q2.mpr (by rw [e]))).2⟩
  · obtain ⟨a1, a2, a3, a4⟩ := rl hp
    refine ⟨a1, a2, a3, fun i hi => ?_⟩
    have k := a4 i hi
    rcases fd_cases ((hy.1.tup.dom p hp).2.1 i hi) with ⟨n, e⟩ | ⟨u, -, e⟩
    · rw [e, f1 n p hp i hi e]; exact rm0 n
    · rcases fd_cases ((hy'.1.tup.dom p (ln.symm ▸ hp)).2.1 i (a3 ▸ hi)) with ⟨n, e'⟩ | ⟨v, -, e'⟩
      · exact absurd ((f2 n p (ln.symm ▸ hp) i (a3 ▸ hi) e').symm.trans e) ne_pair
      · rw [e, e'] at k ⊢; exact rm1 k

/-! ### Canonical tuples -/

/-- **κ is canonical with r elements of Y**: a tuple of names over ω + ω whose exponents in the second part are 0, …, r − 1. -/
def CanM (m r κ : 𝔐.N) : Prop := Pts (FD Set.univ) (FL (NLt 𝔐)) m κ ∧ (∀ i, i < m → ∀ j, j < len (ent κ i) → fst (ent (ent κ i) j) = 1 → snd (ent (ent κ i) j) < r) ∧ ∀ v, v < r → ∃ i, i < m ∧ ∃ j, j < len (ent κ i) ∧ ent (ent κ i) j = pair 1 v
/-- s is κ with the elements of the list e in place of the exponents of the second part. -/
def ImgM (m e κ s : 𝔐.N) : Prop := ∀ i, i < m → SeqR (RM (At e)) (ent κ i) (ent s i)

theorem ptsM_img {D L : Set 𝔐.N} (l : Lin D L) {m e κ : 𝔐.N} (he : Tup D L (len e) e) (hκ : Pts (FD Set.univ) (FL (NLt 𝔐)) m κ) (h : ∀ i, i < m → ∀ j, j < len (ent κ i) → fst (ent (ent κ i) j) = 1 → snd (ent (ent κ i) j) < len e) :
    ∃ s, Pts (FD D) (FL L) m s ∧ ImgM m e κ s := by
  have rs := rm_sig (at_sig e)
  obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun i z => SeqR (RM (At e)) (ent κ i) z) (by bdd [Fn0.seqR rs, Fn0.ent]) m fun i hi => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun j f => RM (At e) (ent (ent κ i) j) f) (by bdd [rs.app2, Fn0.ent]) (len (ent κ i)) fun j hj => by
      have b := h i hi j hj
      rcases fd_cases ((hκ.2.2 i hi).2.1 j hj) with ⟨n, a⟩ | ⟨u, -, a⟩ <;> rw [a] at b ⊢
      · exact ⟨_, rm0 n⟩
      · rw [fst_pair, snd_pair] at b; exact ⟨pair 1 (ent e u), rm1 ⟨b rfl, rfl⟩⟩
    exact ⟨z, (hκ.2.2 i hi).1, z1, z2.symm, z3⟩
  refine ⟨s, ⟨s1, s2, fun i hi => PI.pw (rm_PI (at_PI l he)) (s3 i hi) (hκ.2.2 i hi) fun j hj => ?_⟩, s3⟩
  rcases ((s3 i hi).2.2.2 j ((s3 i hi).2.2.1 ▸ hj)).cases with ⟨n, -, a⟩ | ⟨u, v, -, a, b1, b2⟩
  · rw [a]; exact fd0 n
  · rw [a, ← b2]; exact fd1 (he.dom u b1)

/-- **Each tuple of points is the image of a canonical tuple.** -/
theorem canM_ex {D L : Set 𝔐.N} (l : Lin D L) {m s : 𝔐.N} (hs : Pts (FD D) (FL L) m s) : ∃ e κ, Tup D L (len e) e ∧ CanM m (len e) κ ∧ ImgM m e κ s := by
  obtain ⟨e, e1, e2⟩ := sort_ex l (P := fun u => ∃ i, i < m ∧ ∃ j, j < len (ent s i) ∧ ent (ent s i) j = pair 1 u) (by bdd [Fn0.len, Fn0.ent]) (by
    rintro u ⟨i, hi, j, hj, a⟩
    rcases fd_cases ((hs.2.2 i hi).2.1 j hj) with ⟨n, b⟩ | ⟨v, hv, b⟩
    · exact absurd (b.symm.trans a) ne_pair
    · exact (pair_inj (b.symm.trans a)).2 ▸ hv) (s + 1)
  have rs := rm_sig (at_sig e)
  obtain ⟨κ, k1, k2, k3⟩ := exists_seq (R := fun i z => SeqR (RM (At e)) z (ent s i)) (by bdd [Fn0.seqR rs, Fn0.ent]) m fun i hi => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun j v => RM (At e) v (ent (ent s i) j)) (by bdd [rs.app2, Fn0.ent]) (len (ent s i)) fun j hj => by
      rcases fd_cases ((hs.2.2 i hi).2.1 j hj) with ⟨n, a⟩ | ⟨u, -, a⟩
      · rw [a]; exact ⟨_, rm0 n⟩
      · obtain ⟨v, hv, b⟩ := (e2 u).mpr ⟨(lt_succ_le _ _).mpr ((snd_le_pair 1 u).trans (a ▸ (ent_le _ _).trans (ent_le _ _))), i, hi, j, hj, a⟩
        rw [a]; exact ⟨pair 1 v, rm1 ⟨hv, b⟩⟩
    exact ⟨z, z1, (hs.2.2 i hi).1, z2, fun j hj => z3 j (z2 ▸ hj)⟩
  have K {i j : 𝔐.N} (hi : i < m) (hj : j < len (ent κ i)) := ((k3 i hi).2.2.2 j hj).cases
  refine ⟨e, κ, e1, ⟨⟨k1, k2, fun i hi => PI.pw (rm_PI (at_PI l e1)).symm (k3 i hi).symm (hs.2.2 i hi) fun j hj => ?_⟩, fun i hi j hj q => ?_, fun v hv => ?_⟩, k3⟩
  · rcases K hi hj with ⟨n, a, -⟩ | ⟨u, v, a, -⟩
    · rw [a]; exact fd0 n
    · rw [a]; exact fd1 (Set.mem_univ _)
  · rcases K hi hj with ⟨n, a, -⟩ | ⟨u, v, a, -, b, -⟩
    · rw [a, fst_pair] at q; exact absurd q ne01
    · rw [a, snd_pair]; exact b
  · obtain ⟨-, i, hi, j, hj, q⟩ := (e2 _).mp ⟨v, hv, rfl⟩
    have hj := (k3 i hi).2.2.1.symm ▸ hj
    refine ⟨i, hi, j, hj, ?_⟩
    rcases K hi hj with ⟨n, -, a⟩ | ⟨u, w, a, a', b1, b2⟩
    · exact absurd (a.symm.trans q) ne_pair
    · rw [a, (e1.eq_iff l b1 hv).mp (b2.trans (pair_inj (a'.symm.trans q)).2)]

/-- The canonical tuple has the same type. -/
theorem canM_typ {D L : Set 𝔐.N} (l : Lin D L) {m s e κ t : 𝔐.N} (hs : Pts (FD D) (FL L) m s) (he : Tup D L (len e) e) (hκ : Pts (FD Set.univ) (FL (NLt 𝔐)) m κ) (h : ImgM m e κ s) : TypM D L s t ↔ TypM Set.univ (NLt 𝔐) κ t :=
  ⟨typM_ren (at_PI l he).symm l nlt_lin ((at_sig e).app2 (.var 1) (.var 0)) hs hκ fun i hi => seq_flip (h i hi), typM_ren (at_PI l he) nlt_lin l (at_sig e) hκ hs h⟩

/-- **Canonical tuples of the same type are equal.** -/
theorem canM_uniq {m r r' κ κ' t : 𝔐.N} (h : CanM m r κ) (h' : CanM m r' κ') (k : TypM Set.univ (NLt 𝔐) κ t) (k' : TypM Set.univ (NLt 𝔐) κ' t) : κ = κ' := by
  have l := nlt_lin (𝔐 := 𝔐)
  obtain ⟨y, k0, -, k2, -, k4, k5⟩ := k; obtain ⟨y', k0', -, k2', -, k4', k5'⟩ := k'
  obtain ⟨hy, hh, ho⟩ := (hullM_iff l h.1).mp k0; obtain ⟨hy', hh', ho'⟩ := (hullM_iff l h'.1).mp k0'
  obtain ⟨Q, rl⟩ := same_dat l hy hy' k2 k2'
  have em : len κ = m := h.1.2.1
  have em' : len κ' = m := h'.1.2.1
  have ln : len y' = len y := (pair_inj (k2'.2.1.1.symm.trans k2.2.1.1)).1
  have rel (i : 𝔐.N) (hi : i < m) : SeqR (RM (ExY y y')) (ent κ i) (ent κ' i) := by
    obtain ⟨a, b⟩ := k5 i (em.symm ▸ hi); obtain ⟨-, b'⟩ := k5' i (em'.symm ▸ hi)
    have := rl _ a; rwa [b, b'] at this
  have use {m r κ y p i u : 𝔐.N} (h : CanM m r κ) (em : len κ = m) (ho : OwnM κ y) (hp : p < len y) (hi : i < len (ent y p)) (e : ent (ent y p) i = pair 1 u) : u < r := by
    rcases ho p hp with e | ⟨c, hc, j, -, b1, b2⟩
    · exact absurd (e ▸ hi) (not_lt_zero i)
    · have a := sf1.mp (e ▸ b2 i hi)
      have := h.2.1 c (em ▸ hc) i (hi.trans_le b1)
      rw [a, fst_pair, snd_pair] at this
      exact this rfl
  have low {u v : 𝔐.N} (a : ExY y y' u v) : u < r ∧ v < r' := by
    obtain ⟨p, hp, i, hi, e1, e2⟩ := a
    exact ⟨use h em ho hp hi e1, use h' em' ho' (ln.symm ▸ hp) ((rl p hp).2.2.1 ▸ hi) e2⟩
  have ex1 {u : 𝔐.N} (hu : u < r) : ∃ v, ExY y y' u v := by
    obtain ⟨i, hi, j, hj, e⟩ := h.2.2 u hu
    rcases ((rel i hi).2.2.2 j hj).cases with ⟨n, a, -⟩ | ⟨u', v, a, -, b⟩
    · exact absurd (a.symm.trans e) ne_pair
    · exact ⟨v, (pair_inj (a.symm.trans e)).2 ▸ b⟩
  have ex2 {v : 𝔐.N} (hv : v < r') : ∃ u, ExY y y' u v := by
    obtain ⟨i, hi, j, hj, e⟩ := h'.2.2 v hv
    rcases ((rel i hi).2.2.2 j ((rel i hi).2.2.1.symm ▸ hj)).cases with ⟨n, -, a⟩ | ⟨u, v', -, a, b⟩
    · exact absurd (a.symm.trans e) ne_pair
    · exact ⟨u, (pair_inj (a.symm.trans e)).2 ▸ b⟩
  have key : ∀ u v, ExY y y' u v → u = v := by
    refine strong1 (R := fun u => ∀ v, ExY y y' u v → u = v) ?_ fun u ih v a => ?_
    · have hE := exY_sig y y'
      have : Sig0 𝔐 fun w : Fin 1 → 𝔐.N => ∀ v, v < r' → ExY y y' (w 0) v → w 0 = v := by bdd [hE.app2]
      exact this.of_iff fun w => ⟨fun h v _ => h v, fun h v a => h v (low a).2 a⟩
    rcases lt_trichotomy u v with q | q | q
    · obtain ⟨w, b⟩ := ex2 (q.trans (low a).2)
      have c := nlt.mp ((Q _ _ _ _ b a).1.mpr (nlt.mpr q))
      exact absurd c (ih w c u b ▸ RCA0.irrefl _)
    · exact q
    · obtain ⟨w, b⟩ := ex1 (q.trans (low a).1)
      obtain rfl := ih v q w b
      exact ((Q _ _ _ _ b a).2.mpr rfl).symm
  refine seq_ext h.1.1 h'.1.1 (em.trans em'.symm) fun i hi => ?_
  obtain ⟨a1, a2, a3, a4⟩ := rel i (em ▸ hi)
  refine seq_ext a1 a2 a3 fun j hj => ?_
  rcases (a4 j hj).cases with ⟨n, a, b⟩ | ⟨u, v, a, b, c⟩
  · rw [a, b]
  · rw [a, b, key u v c]

/-- **A closed set around the points decides their type.** -/
theorem typM_inv {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {P y y' s s' σ m t : 𝔐.N} (hy : ClosedM D L y) (hy' : ClosedM D' L' y') (d : DatM D L P y) (d' : DatM D' L' P y')
    (hs : Pts (FD D) (FL L) m s) (hs' : Pts (FD D') (FL L') m s') (p : Plc y s σ) (p' : Plc y' s' σ) (h : TypM D L s t) : TypM D' L' s' t := by
  have ln := nlt_lin (𝔐 := 𝔐)
  have mk {D L : Set 𝔐.N} (l : Lin D L) {y s : 𝔐.N} (hy : ClosedM D L y) (d : DatM D L P y) (hs : Pts (FD D) (FL L) m s) (p : Plc y s σ) : ∃ c x, ClosedM Set.univ (NLt 𝔐) c ∧ DatM Set.univ (NLt 𝔐) P c ∧
      Pts (FD Set.univ) (FL (NLt 𝔐)) m x ∧ (∀ i, i < m → ent σ i < len c ∧ ent c (ent σ i) = ent x i) ∧ ∀ t, TypM D L s t ↔ TypM Set.univ (NLt 𝔐) x t := by
    obtain ⟨e, c, e1, c1, c2⟩ := canM_ex l (m := len y) (s := y) ⟨hy.1.tup.seq, rfl, hy.1.tup.dom⟩
    have Q := (at_PI l e1).symm
    have hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => At e (v 1) (v 0) := (at_sig e).app2 (.var 1) (.var 0)
    have ec : len c = len y := c1.1.2.1
    have rl (p : 𝔐.N) (hp : p < len y) := seq_flip (c2 p hp)
    have es : len s = m := hs.2.1
    obtain ⟨x, x1, x2, x3⟩ := seq_fn (g := fun i => ent c (ent σ i)) (by bdd [Fn0.ent]) m
    have pl (i : 𝔐.N) (hi : i < m) := p.2.2 i (es.symm ▸ hi)
    have hx : Pts (FD Set.univ) (FL (NLt 𝔐)) m x := ⟨x1, x2, fun i hi => by rw [x3 i hi]; exact c1.1.2.2 _ (pl i hi).1⟩
    refine ⟨c, x, clsM_two Q l ln hR c1.1.1 ec rl c1.1.2.2 hy, (datM_two Q hR ec rl hy.1.tup.dom c1.1.2.2).mp d, hx, fun i hi => ⟨ec.symm ▸ (pl i hi).1, (x3 i hi).symm⟩, fun t => canM_typ l hs e1 hx fun i hi => ?_⟩
    rw [x3 i hi, ← (pl i hi).2]; exact c2 _ (pl i hi).1
  obtain ⟨c, x, c1, c2, c3, c4, c5⟩ := mk l hy d hs p
  obtain ⟨c', x', c1', c2', c3', c4', c5'⟩ := mk l' hy' d' hs' p'
  obtain ⟨Q, rl⟩ := same_dat ln c1 c1' c2 c2'
  refine (c5' t).mpr (typM_ren Q ln ln (exY_sig c c') c3 c3' (fun i hi => ?_) ((c5 t).mp h))
  have := rl _ (c4 i hi).1
  rwa [(c4 i hi).2, (c4' i hi).2] at this

end LogicUnity.CrossRepo.WeakBase.Res

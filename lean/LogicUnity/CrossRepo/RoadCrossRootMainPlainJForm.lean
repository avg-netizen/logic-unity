import LogicUnity.CrossRepo.RoadCrossRootMainPlainJRec

/-!
# Formulas as terms

`FT u`: terms made like formulas over a set u. A formula-term is true at s if its value there is not empty. `FD V u`: the sets {y ∈ u : φ(y)} for these terms. `fd_eq`: **for transitive u these are
the subsets of u that are definable over (u, ∈, V) with parameters**, and `fd_sub`: they are in rud_V(u ∪ {u}).

`fr_knows`, `fd_knows`: for a limit γ of limits, a hierarchy knows both operations at the stage γ, in the sense of `Knows`.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Jh
open Ordinal
open MainCoitPart (Df)
open MainCoitPart.Rel (Dl Trans' In' F bot' eq' mem' big' imp' all')

set_option autoImplicit false

universe u

variable {V X : Set ZFSet.{u}} {n : ℕ}

/-! ### Sets of codes -/

theorem lt_pl (a b : ZFSet.{u}) : a.rank < (ZFSet.pair a b).rank := by
  obtain ⟨x, hx, k⟩ := ZFSet.mem_sUnion.mp (parts a b).1; exact (ZFSet.rank_lt_of_mem k).trans (ZFSet.rank_lt_of_mem hx)
theorem lt_pr (a b : ZFSet.{u}) : b.rank < (ZFSet.pair a b).rank := by
  obtain ⟨x, hx, k⟩ := ZFSet.mem_sUnion.mp (parts a b).2; exact (ZFSet.rank_lt_of_mem k).trans (ZFSet.rank_lt_of_mem hx)
theorem lt_cm1 (a b : ZFSet.{u}) : a.rank < (ccm a b).rank := (lt_pl _ _).trans (lt_pr _ _)
theorem lt_cm2 (a b : ZFSet.{u}) : b.rank < (ccm a b).rank := (lt_pr _ _).trans (lt_pr _ _)
theorem lt_cf1 (a b : ZFSet.{u}) : a.rank < (cfr a b).rank := (lt_pl _ _).trans (lt_pr _ _)
theorem lt_cf2 (a b : ZFSet.{u}) : b.rank < (cfr a b).rank := (lt_pr _ _).trans (lt_pr _ _)
theorem lt_cu (a : ZFSet.{u}) : a.rank < (cun a).rank := lt_pr _ _

/-- Every element of c satisfies the rule R. -/
def Cl (X : Set ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) (c : ZFSet.{u}) : Prop := ∀ t : X, t.1 ∈ c → R c t.1

/-- One more element. -/
theorem Cl.add {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M) {a : Ordinal.{u}} (l : Order.IsSuccLimit a) {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (mono : ∀ c c' t, (∀ z ∈ c, z ∈ c') → R c t → R c' t) {c c' t : ZFSet.{u}} (hc : c ∈ M a) (hc' : c' ∈ M a) (ht : t ∈ M a) (k : Cl (M a) R c) (k' : Cl (M a) R c')
    (r : ∀ w, (∀ z ∈ c, z ∈ w) → (∀ z ∈ c', z ∈ w) → R w t) : ∃ w ∈ M a, Cl (M a) R w ∧ t ∈ w ∧ (∀ z ∈ c, z ∈ w) ∧ ∀ z ∈ c', z ∈ w := by
  obtain ⟨w1, h1, e1⟩ := H.uni l hc hc'
  obtain ⟨w, h2, e2⟩ := H.uni l h1 ((H.nice l).sing ht)
  have s1 : ∀ z ∈ c, z ∈ w := fun z hz => (e2 z).mpr (.inl ((e1 z).mpr (.inl hz)))
  have s2 : ∀ z ∈ c', z ∈ w := fun z hz => (e2 z).mpr (.inl ((e1 z).mpr (.inr hz)))
  refine ⟨w, h2, fun q hq => ?_, (e2 t).mpr (.inr (ZFSet.mem_singleton.mpr rfl)), s1, s2⟩
  rcases (e2 _).mp hq with h | h
  · rcases (e1 _).mp h with h | h
    · exact mono _ _ _ s1 (k q h)
    · exact mono _ _ _ s2 (k' q h)
  · rw [ZFSet.mem_singleton.mp h]; exact r w s1 s2

/-- The value of a term, read from a certificate. -/
theorem val_cert {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M) {γ : Ordinal.{u}} (hγ : LL γ) (t : Tm.{u}) (c : Cst (fun a => a ∈ M γ) t) :
    ∃ e ∈ M γ, Just V (M γ) e ∧ Ent e (code t) ∅ (val V t ∅) := by
  have N := H.nice hγ.lim
  obtain ⟨e, he, J, k⟩ := H.cert hγ t c {∅} (N.sing N.emp)
  obtain ⟨v, hv⟩ := k ∅ (ZFSet.mem_singleton.mpr rfl)
  exact ⟨e, he, J, just_val N he J t _ _ hv ▸ hv⟩
theorem val_mem {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M) {γ : Ordinal.{u}} (hγ : LL γ) (t : Tm.{u}) (c : Cst (fun a => a ∈ M γ) t) : val V t ∅ ∈ M γ := by
  have N := H.nice hγ.lim
  obtain ⟨e, he, -, k⟩ := val_cert H hγ t c
  exact (N.parts (N.parts (N.tr _ he _ k)).2).2

/-! ### All terms -/

/-- The rule for codes of terms with constants in u ∪ {u}. -/
def RT (X : Set ZFSet.{u}) (u c t : ZFSet.{u}) : Prop := (∃ a : X, (a.1 ∈ u ∨ a.1 = u) ∧ t = cco a.1) ∨ (∃ o : Op, t = cop o) ∨
  (∃ a b : X, a.1 ∈ c ∧ b.1 ∈ c ∧ (t = ccm a.1 b.1 ∨ t = cfr a.1 b.1)) ∨ ∃ a : X, a.1 ∈ c ∧ t = cun a.1

theorem RT.mono {u c c' t : ZFSet.{u}} (s : ∀ z ∈ c, z ∈ c') : RT X u c t → RT X u c' t := by
  rintro (h | h | ⟨a, b, h1, h2, h3⟩ | ⟨a, h1, h2⟩)
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl ⟨a, b, s _ h1, s _ h2, h3⟩)), .inr (.inr (.inr ⟨a, s _ h1, h2⟩))]

theorem rt_sound {u c : ZFSet.{u}} (tX : Trans' X) (hc : c ∈ X) (k : Cl X (RT X u) c) (t : ZFSet.{u}) (ht : t ∈ c) :
    ∃ τ : Tm.{u}, Cst (fun a => a ∈ u ∨ a = u) τ ∧ code τ = t := by
  induction h : t.rank using WellFoundedLT.induction generalizing t with
  | ind r ih =>
    subst h
    rcases k ⟨t, tX _ hc _ ht⟩ ht with ⟨a, h, e⟩ | ⟨o, e⟩ | ⟨a, b, h1, h2, h3⟩ | ⟨a, h1, h2⟩
    · exact ⟨.con a.1, h, e.symm⟩
    · exact ⟨.op o, trivial, e.symm⟩
    · rcases h3 with rfl | rfl
      · obtain ⟨τ, c1, e1⟩ := ih _ (lt_cm1 _ _) a.1 h1 rfl
        obtain ⟨τ', c2, e2⟩ := ih _ (lt_cm2 _ _) b.1 h2 rfl
        exact ⟨.cmp τ τ', ⟨c1, c2⟩, by rw [code, e1, e2]⟩
      · obtain ⟨τ, c1, e1⟩ := ih _ (lt_cf1 _ _) a.1 h1 rfl
        obtain ⟨τ', c2, e2⟩ := ih _ (lt_cf2 _ _) b.1 h2 rfl
        exact ⟨.frk τ τ', ⟨c1, c2⟩, by rw [code, e1, e2]⟩
    · subst h2
      obtain ⟨τ, c1, e1⟩ := ih _ (lt_cu _) a.1 h1 rfl
      exact ⟨.uni τ, c1, by rw [code, e1]⟩

theorem cl_empty (N : Nice V X) (R : ZFSet.{u} → ZFSet.{u} → Prop) : Cl X R ∅ := fun _ h => absurd h (ZFSet.notMem_empty _)

theorem rt_exists {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M) {a : Ordinal.{u}} (l : Order.IsSuccLimit a) {u : ZFSet.{u}} (hu : u ∈ M a) (τ : Tm.{u})
    (h : Cst (fun a => a ∈ u ∨ a = u) τ) : ∃ c ∈ M a, Cl (M a) (RT (M a) u) c ∧ code τ ∈ c := by
  have N := H.nice l
  have cX {τ} (h : Cst (fun a => a ∈ u ∨ a = u) τ) : code τ ∈ M a := N.code (h.mono fun a k => k.elim (N.tr _ hu a) fun e => e ▸ hu)
  have m (c c' t : ZFSet.{u}) (s : ∀ z ∈ c, z ∈ c') : RT (M a) u c t → RT (M a) u c' t := RT.mono s
  induction τ with
  | con b =>
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l m N.emp N.emp (cX h) (cl_empty N _) (cl_empty N _) fun w _ _ => .inl ⟨⟨b, h.elim (N.tr _ hu b) fun e => e ▸ hu⟩, h, rfl⟩
    exact ⟨w, h1, h2, h3⟩
  | op o =>
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l m N.emp N.emp (cX h) (cl_empty N _) (cl_empty N _) fun w _ _ => .inr (.inl ⟨o, rfl⟩)
    exact ⟨w, h1, h2, h3⟩
  | cmp τ τ' ih ih' =>
    obtain ⟨c, c1, c2, c3⟩ := ih h.1
    obtain ⟨c', d1, d2, d3⟩ := ih' h.2
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l m c1 d1 (cX h) c2 d2 fun w s s' => .inr (.inr (.inl ⟨⟨_, cX h.1⟩, ⟨_, cX h.2⟩, s _ c3, s' _ d3, .inl rfl⟩))
    exact ⟨w, h1, h2, h3⟩
  | frk τ τ' ih ih' =>
    obtain ⟨c, c1, c2, c3⟩ := ih h.1
    obtain ⟨c', d1, d2, d3⟩ := ih' h.2
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l m c1 d1 (cX h) c2 d2 fun w s s' => .inr (.inr (.inl ⟨⟨_, cX h.1⟩, ⟨_, cX h.2⟩, s _ c3, s' _ d3, .inr rfl⟩))
    exact ⟨w, h1, h2, h3⟩
  | uni τ ih =>
    obtain ⟨c, c1, c2, c3⟩ := ih h
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l m c1 N.emp (cX (τ := .uni τ) h) c2 (cl_empty N _) fun w s s' => .inr (.inr (.inr ⟨⟨_, cX (τ := τ) h⟩, s _ c3, rfl⟩))
    exact ⟨w, h1, h2, h3⟩

/-- **A hierarchy knows the rudimentary closure at limits of limits.** -/
theorem fr_knows {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M) {γ : Ordinal.{u}} (hγ : LL γ) : Knows V (FR V) (M γ) := by
  have N := H.nice hγ.lim
  have cX {u} (hu : u ∈ M γ) {τ} (h : Cst (fun a => a ∈ u ∨ a = u) τ) : Cst (fun a => a ∈ M γ) τ := h.mono fun a k => k.elim (N.tr _ hu a) fun e => e ▸ hu
  refine ⟨fun u hu => ?_, ?_⟩
  · rintro _ ⟨τ, h, rfl⟩; exact val_mem H hγ τ (cX hu h)
  · have : Dl V (M γ) 2 fun v => ∃ c t e : M γ, (∀ q : M γ, q.1 ∈ c.1 → RT (M γ) (v 1).1 c.1 q.1) ∧ t.1 ∈ c.1 ∧ Just V (M γ) e.1 ∧ ZFSet.pair t.1 (ZFSet.pair ∅ (v 0).1) ∈ e.1 := by
      refine Df.ex (Df.ex (Df.ex (Df.and ?_ (Df.and ?_ (Df.and (df_just N ⟨_, fun _ => rfl⟩) ?_)))))
      · simp only [RT]; dl N
      · dl N
      · dl N
    refine this.congr fun v => ⟨?_, ?_⟩
    · rintro ⟨τ, h, e⟩
      obtain ⟨c, c1, c2, c3⟩ := rt_exists H hγ.lim (v 1).2 τ h
      obtain ⟨w, w1, w2, w3⟩ := val_cert H hγ τ (cX (v 1).2 h)
      exact ⟨⟨c, c1⟩, ⟨_, N.tr _ c1 _ c3⟩, ⟨w, w1⟩, c2, c3, w2, e ▸ w3⟩
    · rintro ⟨c, t, w, c2, c3, w2, w3⟩
      obtain ⟨τ, h, e⟩ := rt_sound N.tr c.2 c2 t.1 c3
      exact ⟨τ, h, just_val N w.2 w2 τ _ _ (e ▸ w3)⟩

/-! ### Terms for truth -/

def tSing (a : Tm.{u}) : Tm.{u} := .cmp (.op .upr) (.frk a a)
def tDif (a b : Tm.{u}) : Tm.{u} := .cmp (.op .dif) (.frk a b)
def tOne : Tm.{u} := tSing tz
def tNz (a : Tm.{u}) : Tm.{u} := .cmp (.uni tOne) (.frk a (.op .id))
def tNeg (a : Tm.{u}) : Tm.{u} := tDif tOne (tNz a)
def tAnd (a b : Tm.{u}) : Tm.{u} := .cmp (.uni (.cmp b (.op .snd))) (.frk a (.op .id))
def tEx (u : ZFSet.{u}) (a : Tm.{u}) : Tm.{u} := .cmp (.uni a) (.frk (.con u) (.op .id))
def tMem (a b : Tm.{u}) : Tm.{u} := tNeg (tDif (tSing a) b)
def tEq (a b : Tm.{u}) : Tm.{u} := tMem a (tSing b)
def tBig (a : Tm.{u}) : Tm.{u} := .cmp (.op .cap) (tSing a)
def tImp (a b : Tm.{u}) : Tm.{u} := tNeg (tAnd a (tNeg b))
def tAll (u : ZFSet.{u}) (a : Tm.{u}) : Tm.{u} := tNeg (tEx u (tNeg a))
/-- {y ∈ u : a is true at (y, s)}. -/
def tSep (u : ZFSet.{u}) (a : Tm.{u}) : Tm.{u} := .cmp (.uni (.cmp (.uni (.cmp (tSing (.op .fst)) (.op .snd))) (.frk a (.op .id)))) (.frk (.con u) (.op .id))

/-- True: the value is not empty. -/
def Tru (V : Set ZFSet.{u}) (a : Tm.{u}) (s : ZFSet.{u}) : Prop := ∃ z, z ∈ val V a s

section Truth
variable (a b : Tm.{u}) (s : ZFSet.{u})
theorem val_sing : val V (tSing a) s = {val V a s} := by
  change {p1 (ZFSet.pair _ _), p2 (ZFSet.pair _ _)} = _
  rw [p1_pair, p2_pair, ZFSet.pair_eq_singleton]
theorem val_dif : val V (tDif a b) s = val V a s \ val V b s := by
  change p1 (ZFSet.pair _ _) \ p2 (ZFSet.pair _ _) = _
  rw [p1_pair, p2_pair]
theorem val_uni (c : Tm.{u}) (z : ZFSet.{u}) : z ∈ val V (.cmp (.uni a) (.frk c (.op .id))) s ↔ ∃ y ∈ val V c s, z ∈ val V a (ZFSet.pair y s) := by
  change z ∈ big (p1 (ZFSet.pair (val V c s) s)) (fun y => val V a (ZFSet.pair y (p2 (ZFSet.pair (val V c s) s)))) ↔ _
  rw [p1_pair, p2_pair]; exact mem_big
theorem val_snd (y : ZFSet.{u}) : val V (.cmp a (.op .snd)) (ZFSet.pair y s) = val V a s := by change val V a (p2 _) = _; rw [p2_pair]
theorem val_one : val V tOne s = {∅} := by rw [tOne, val_sing, val_tz]
theorem tru_neg : Tru V (tNeg a) s ↔ ¬ Tru V a s := by
  have e (z) : z ∈ val V (tNeg a) s ↔ z = ∅ ∧ ¬ Tru V a s := by
    rw [tNeg, val_dif, ZFSet.mem_sdiff, val_one, ZFSet.mem_singleton]
    refine and_congr_right fun h => not_congr ?_
    subst h
    rw [tNz, val_uni]
    simp only [val_one, ZFSet.mem_singleton, and_true]; exact Iff.rfl
  exact ⟨fun ⟨z, k⟩ => ((e z).mp k).2, fun k => ⟨∅, (e _).mpr ⟨rfl, k⟩⟩⟩
theorem tru_and : Tru V (tAnd a b) s ↔ Tru V a s ∧ Tru V b s := by
  unfold Tru tAnd
  simp only [val_uni, val_snd]
  exact ⟨fun ⟨z, y, h1, h2⟩ => ⟨⟨y, h1⟩, z, h2⟩, fun ⟨⟨y, h1⟩, z, h2⟩ => ⟨z, y, h1, h2⟩⟩
theorem tru_ex (u : ZFSet.{u}) : Tru V (tEx u a) s ↔ ∃ y ∈ u, Tru V a (ZFSet.pair y s) := by
  unfold Tru tEx
  simp only [val_uni]
  exact ⟨fun ⟨z, y, h1, h2⟩ => ⟨y, h1, z, h2⟩, fun ⟨y, h1, z, h2⟩ => ⟨z, y, h1, h2⟩⟩
theorem tru_mem : Tru V (tMem a b) s ↔ val V a s ∈ val V b s := by
  rw [tMem, tru_neg, Tru]
  simp only [val_dif, val_sing, ZFSet.mem_sdiff, ZFSet.mem_singleton, exists_eq_left, not_not]
theorem tru_eq : Tru V (tEq a b) s ↔ val V a s = val V b s := by rw [tEq, tru_mem, val_sing, ZFSet.mem_singleton]
theorem tru_big : Tru V (tBig a) s ↔ val V a s ∈ V := by
  change (∃ z, z ∈ ZFSet.sep (fun z => z ∈ V) (val V (tSing a) s)) ↔ _
  simp only [val_sing, ZFSet.mem_sep, ZFSet.mem_singleton, exists_eq_left]
theorem tru_imp : Tru V (tImp a b) s ↔ (Tru V a s → Tru V b s) := by rw [tImp, tru_neg, tru_and, tru_neg]; tauto
theorem tru_all (u : ZFSet.{u}) : Tru V (tAll u a) s ↔ ∀ y ∈ u, Tru V a (ZFSet.pair y s) := by
  rw [tAll, tru_neg, tru_ex]; simp only [tru_neg]; push Not; rfl
theorem mem_sep (u z : ZFSet.{u}) : z ∈ val V (tSep u a) s ↔ z ∈ u ∧ Tru V a (ZFSet.pair z s) := by
  rw [tSep, val_uni]
  simp only [val_uni, val_snd, val_sing, ZFSet.mem_singleton]
  constructor
  · rintro ⟨y, h1, w, h2, e⟩
    have e : z = p1 (ZFSet.pair y s) := e
    rw [p1_pair] at e; subst e; exact ⟨h1, w, h2⟩
  · rintro ⟨h1, w, h2⟩
    exact ⟨z, h1, w, h2, (p1_pair z s).symm⟩
end Truth

/-! ### Formula-terms -/

inductive VT (u : ZFSet.{u}) : Tm.{u} → Prop
  | con (a : ZFSet.{u}) : a ∈ u → VT u (.con a)
  | fst : VT u (.op .fst)
  | nxt (t : Tm.{u}) : VT u t → VT u (.cmp t (.op .snd))

inductive FT (u : ZFSet.{u}) : Tm.{u} → Prop
  | bot : FT u tz
  | mem (a b : Tm.{u}) : VT u a → VT u b → FT u (tMem a b)
  | eq (a b : Tm.{u}) : VT u a → VT u b → FT u (tEq a b)
  | big (a : Tm.{u}) : VT u a → FT u (tBig a)
  | imp (a b : Tm.{u}) : FT u a → FT u b → FT u (tImp a b)
  | all (a : Tm.{u}) : FT u a → FT u (tAll u a)

/-- The sets {y ∈ u : φ(y)}. -/
def FD (V : Set ZFSet.{u}) (u : ZFSet.{u}) : Set ZFSet.{u} := {y | ∃ t, FT u t ∧ y = val V (tSep u t) ∅}

variable {u : ZFSet.{u}}

theorem VT.cst {t : Tm.{u}} (h : VT u t) : Cst (fun a => a ∈ u ∨ a = u) t := by
  induction h with
  | con a h => exact .inl h
  | fst => trivial
  | nxt t _ ih => exact ⟨ih, trivial⟩
theorem FT.cst {t : Tm.{u}} (h : FT u t) : Cst (fun a => a ∈ u ∨ a = u) t := by
  induction h with
  | bot => simp [tz, Cst]
  | mem a b ha hb => simp [tMem, tNeg, tDif, tOne, tNz, tSing, tz, Cst, ha.cst, hb.cst]
  | eq a b ha hb => simp [tEq, tMem, tNeg, tDif, tOne, tNz, tSing, tz, Cst, ha.cst, hb.cst]
  | big a ha => simp [tBig, tSing, Cst, ha.cst]
  | imp a b _ _ i j => simp [tImp, tAnd, tNeg, tDif, tOne, tNz, tSing, tz, Cst, i, j]
  | all a _ i => simp [tAll, tEx, tNeg, tDif, tOne, tNz, tSing, tz, Cst, i]
theorem sep_cst {t : Tm.{u}} (h : FT u t) : Cst (fun a => a ∈ u ∨ a = u) (tSep u t) := by simp [tSep, tSing, Cst, h.cst]

theorem fd_sub : FD V u ⊆ FR V u := by rintro _ ⟨t, h, rfl⟩; exact ⟨_, sep_cst h, rfl⟩

/-- **From formulas to terms.** -/
theorem form_term {U : Set ZFSet.{u}} (hu : S u U) : ∀ (n : ℕ) (φ : F n) (τ : Fin n → Tm.{u}), (∀ i, VT u (τ i)) →
    ∃ ψ, FT u ψ ∧ ∀ (s : ZFSet.{u}) (x : Fin n → U), (∀ i, val V (τ i) s = (x i).1) → (Tru V ψ s ↔ In' V U φ x) := by
  refine MainCoitPart.Rel.formula_ind ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun n τ _ => ⟨tz, .bot, fun s x _ => ⟨fun ⟨z, h⟩ => absurd (val_tz (V := V) s ▸ h) (ZFSet.notMem_empty z), fun h => h.elim⟩⟩
  · exact fun n i j τ h => ⟨_, .eq _ _ (h i) (h j), fun s x e => by rw [tru_eq, e, e]; exact Subtype.ext_iff.symm⟩
  · exact fun n i j τ h => ⟨_, .mem _ _ (h i) (h j), fun s x e => by rw [tru_mem, e, e]; exact Iff.rfl⟩
  · exact fun n i τ h => ⟨_, .big _ (h i), fun s x e => by rw [tru_big, e]; exact Iff.rfl⟩
  · intro n φ ψ ih ih' τ h
    obtain ⟨a, h1, h2⟩ := ih τ h
    obtain ⟨b, k1, k2⟩ := ih' τ h
    exact ⟨_, .imp _ _ h1 k1, fun s x e => by rw [tru_imp, h2 s x e, k2 s x e]; exact Iff.rfl⟩
  · intro n φ ih τ h
    obtain ⟨a, h1, h2⟩ := ih (Fin.snoc (fun i => .cmp (τ i) (.op .snd)) (.op .fst)) (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact .fst
      · rw [Fin.snoc_castSucc]; exact .nxt _ (h i))
    refine ⟨_, .all _ h1, fun s x e => ?_⟩
    have k (y : ZFSet.{u}) (hy : y ∈ U) := h2 (ZFSet.pair y s) (Fin.snoc x ⟨y, hy⟩) (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last]; exact p1_pair y s
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, val_snd]; exact e i)
    rw [tru_all]
    change _ ↔ ∀ y : U, In' V U φ (Fin.snoc x y)
    exact ⟨fun h y => (k y.1 y.2).mp (h y.1 ((hu _).mpr y.2)), fun h y hy => (k y ((hu _).mp hy)).mpr (h ⟨y, (hu _).mp hy⟩)⟩

/-- The value of a variable-term is a variable or a constant. -/
theorem vt_val {U : Set ZFSet.{u}} {t : Tm.{u}} (h : VT u t) : ∀ n, (∃ i : Fin n, ∀ v : Fin n → U, val V t (tup fun i => (v i).1) = (v i).1) ∨
    ∃ a, (a ∈ u ∨ a = ∅) ∧ ∀ v : Fin n → U, val V t (tup fun i => (v i).1) = a := by
  have ep : ¬ ∃ a b : ZFSet.{u}, (∅ : ZFSet.{u}) = ZFSet.pair a b := fun ⟨a, b, e⟩ => ZFSet.notMem_empty {a} (e ▸ ZFSet.mem_pair.mpr (.inl rfl))
  induction h with
  | con a h => exact fun n => .inr ⟨a, .inl h, fun _ => rfl⟩
  | fst =>
    rintro (_ | n)
    · exact .inr ⟨∅, .inr rfl, fun v => p1_not ep⟩
    · exact .inl ⟨0, fun v => p1_pair _ _⟩
  | nxt t _ ih =>
    rintro (_ | n)
    · refine .inr ?_
      rcases ih 0 with ⟨i, -⟩ | ⟨a, h, k⟩
      · exact i.elim0
      · exact ⟨a, h, fun v => (congrArg (val V t) (p2_not ep)).trans (k v)⟩
    · have e (v : Fin (n+1) → U) : val V (.cmp t (.op .snd)) (tup fun i => (v i).1) = val V t (tup fun i => (v (Fin.succ i)).1) := congrArg (val V t) (p2_pair _ _)
      rcases ih n with ⟨i, k⟩ | ⟨a, h, k⟩
      · exact .inl ⟨i.succ, fun v => (e v).trans (k fun i => v i.succ)⟩
      · exact .inr ⟨a, h, fun v => (e v).trans (k fun i => v i.succ)⟩

/-- **From terms to definable relations.** -/
theorem term_form {U : Set ZFSet.{u}} (hu : S u U) (tU : Trans' U) {t : Tm.{u}} (h : FT u t) : ∀ n, Dl V U n fun v => Tru V t (tup fun i => (v i).1) := by
  -- the empty structure
  have key (n : ℕ) (Q : (Fin n → U) → Prop) (h : ∅ ∈ U → Dl V U n Q) : Dl V U n Q := by
    by_cases c : ∅ ∈ U
    · exact h c
    have no (x : U) : False := by
      obtain ⟨x, hx⟩ := x
      induction x using ZFSet.inductionOn with
      | _ x ih =>
        have e : x = ∅ := (ZFSet.eq_empty x).mpr fun y hy => ih y hy (tU x hx y hy)
        exact c (e ▸ hx)
    rcases n with _ | n
    · exact (Df.const (Q Fin.elim0)).congr fun v => by rw [Subsingleton.elim v Fin.elim0]
    · exact Df.true.congr fun v => (no (v 0)).elim
  have vd {a : Tm.{u}} (h : VT u a) (h0 : ∅ ∈ U) (n) : DFn V U n fun v => val V a (tup fun i => (v i).1) := by
    rcases vt_val (V := V) (U := U) h n with ⟨i, k⟩ | ⟨c, hc, k⟩
    · simp only [k]; exact .vr ⟨i, fun _ => rfl⟩
    · simp only [k]; exact .con (hc.elim (hu c).mp fun e => e ▸ h0)
  induction h with
  | bot => exact fun n => Df.false.congr fun v => ⟨fun ⟨z, h⟩ => absurd (val_tz (V := V) _ ▸ h) (ZFSet.notMem_empty z), fun h => h.elim⟩
  | mem a b ha hb => exact fun n => key n _ fun h0 => (df_mem (vd ha h0 n) (vd hb h0 n)).congr fun v => tru_mem _ _ _
  | eq a b ha hb => exact fun n => key n _ fun h0 => (df_eq (vd ha h0 n) (vd hb h0 n)).congr fun v => tru_eq _ _ _
  | big a ha => exact fun n => key n _ fun h0 => (df_V (vd ha h0 n)).congr fun v => tru_big _ _
  | imp a b _ _ i j => exact fun n => ((i n).imp (j n)).congr fun v => tru_imp _ _ _
  | all a _ ih =>
    intro n
    refine (Df.all (Q := fun v (y : U) => Tru V a (ZFSet.pair y.1 (tup fun i => (v i).1)))
      ((Df.rename (ih (n+1)) (Fin.cons (Fin.last n) Fin.castSucc : Fin (n+1) → Fin (n+1))).congr fun v => Iff.rfl)).congr fun v => ?_
    rw [tru_all]
    exact ⟨fun h y => h y.1 ((hu _).mpr y.2), fun h y hy => h ⟨y, (hu _).mp hy⟩⟩

/-- A definable class of elements of U as a set in `Def V U`. -/
theorem dl_def {U : Set ZFSet.{u}} {Q : ZFSet.{u} → Prop} (h : Dl V U 1 fun v => Q (v 0).1) {y : ZFSet.{u}} (e : ∀ z, z ∈ y ↔ z ∈ U ∧ Q z) : y ∈ MainCoitPart.Rel.Def V U := by
  obtain ⟨m, χ, p, k⟩ := h
  refine ⟨m, χ, p, fun z => (e z).trans ⟨fun ⟨h, q⟩ => ⟨h, ?_⟩, fun ⟨h, q⟩ => ⟨h, ?_⟩⟩⟩
  · have := (k fun _ => ⟨z, h⟩).mp q
    rw [Fin.append_right_eq_snoc] at this; exact this
  · refine (k fun _ => ⟨z, h⟩).mpr ?_
    rw [Fin.append_right_eq_snoc]; exact q

/-- **`FD V u` is the set of definable subsets of u**, for transitive u. -/
theorem fd_eq {U : Set ZFSet.{u}} (hu : S u U) (tU : Trans' U) : FD V u = MainCoitPart.Rel.Def V U := by
  ext y
  constructor
  · rintro ⟨t, h, rfl⟩
    refine dl_def (Q := fun z => Tru V t (ZFSet.pair z ∅)) ((term_form hu tU h 1).congr fun v => Iff.rfl) fun z => ?_
    rw [mem_sep, hu]
  · rintro ⟨n, φ, p, e⟩
    obtain ⟨ψ, h1, h2⟩ := form_term (V := V) hu (n+1) φ (Fin.snoc (fun i => .con (p i).1) (.op .fst)) (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact .fst
      · rw [Fin.snoc_castSucc]; exact .con _ ((hu _).mpr (p i).2))
    refine ⟨ψ, h1, ?_⟩
    ext z
    rw [mem_sep, e, hu]
    have k (hz : z ∈ U) := h2 (ZFSet.pair z ∅) (Fin.snoc p ⟨z, hz⟩) (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last]; exact p1_pair z ∅
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl)
    exact ⟨fun ⟨hz, q⟩ => ⟨hz, (k hz).mpr q⟩, fun ⟨hz, q⟩ => ⟨hz, (k hz).mp q⟩⟩

/-! ### Recognising formula-terms -/

noncomputable def kTz : ZFSet.{u} := ccm (cop .dif) (cfr (cop .id) (cop .id))
noncomputable def kSing (a : ZFSet.{u}) : ZFSet.{u} := ccm (cop .upr) (cfr a a)
noncomputable def kDif (a b : ZFSet.{u}) : ZFSet.{u} := ccm (cop .dif) (cfr a b)
noncomputable def kNeg (a : ZFSet.{u}) : ZFSet.{u} := kDif (kSing kTz) (ccm (cun (kSing kTz)) (cfr a (cop .id)))
noncomputable def kAnd (a b : ZFSet.{u}) : ZFSet.{u} := ccm (cun (ccm b (cop .snd))) (cfr a (cop .id))
noncomputable def kEx (u a : ZFSet.{u}) : ZFSet.{u} := ccm (cun a) (cfr (cco u) (cop .id))
noncomputable def kMem (a b : ZFSet.{u}) : ZFSet.{u} := kNeg (kDif (kSing a) b)
noncomputable def kBig (a : ZFSet.{u}) : ZFSet.{u} := ccm (cop .cap) (kSing a)
noncomputable def kImp (a b : ZFSet.{u}) : ZFSet.{u} := kNeg (kAnd a (kNeg b))
noncomputable def kAll (u a : ZFSet.{u}) : ZFSet.{u} := kNeg (kEx u (kNeg a))
noncomputable def kSep (u a : ZFSet.{u}) : ZFSet.{u} :=
  ccm (cun (ccm (cun (ccm (kSing (cop .fst)) (cop .snd))) (cfr a (cop .id)))) (cfr (cco u) (cop .id))

theorem lt_kNeg (a : ZFSet.{u}) : a.rank < (kNeg a).rank := (lt_cf1 _ _).trans ((lt_cm2 _ _).trans ((lt_cf2 _ _).trans (lt_cm2 _ _)))
theorem lt_kAnd1 (a b : ZFSet.{u}) : a.rank < (kAnd a b).rank := (lt_cf1 _ _).trans (lt_cm2 _ _)
theorem lt_kAnd2 (a b : ZFSet.{u}) : b.rank < (kAnd a b).rank := (lt_cm1 _ _).trans ((lt_cu _).trans (lt_cm1 _ _))
theorem lt_kImp1 (a b : ZFSet.{u}) : a.rank < (kImp a b).rank := by rw [kImp]; exact (lt_kAnd1 a (kNeg b)).trans (lt_kNeg (kAnd a (kNeg b)))
theorem lt_kEx (u a : ZFSet.{u}) : a.rank < (kEx u a).rank := (lt_cu _).trans (lt_cm1 _ _)
theorem lt_kImp2 (a b : ZFSet.{u}) : b.rank < (kImp a b).rank := by rw [kImp]; exact (lt_kNeg b).trans ((lt_kAnd2 a (kNeg b)).trans (lt_kNeg (kAnd a (kNeg b))))
theorem lt_kAll (u a : ZFSet.{u}) : a.rank < (kAll u a).rank := by rw [kAll]; exact (lt_kNeg a).trans ((lt_kEx u (kNeg a)).trans (lt_kNeg (kEx u (kNeg a))))

theorem co_sing (a : Tm.{u}) : code (tSing a) = kSing (code a) := rfl
theorem co_dif (a b : Tm.{u}) : code (tDif a b) = kDif (code a) (code b) := rfl
theorem co_neg (a : Tm.{u}) : code (tNeg a) = kNeg (code a) := by rw [tNeg, co_dif, kNeg]; rfl
theorem co_and (a b : Tm.{u}) : code (tAnd a b) = kAnd (code a) (code b) := rfl
theorem co_ex (u : ZFSet.{u}) (a : Tm.{u}) : code (tEx u a) = kEx u (code a) := rfl
theorem co_mem (a b : Tm.{u}) : code (tMem a b) = kMem (code a) (code b) := by rw [tMem, co_neg, co_dif, co_sing, kMem]
theorem co_eq (a b : Tm.{u}) : code (tEq a b) = kMem (code a) (kSing (code b)) := by rw [tEq, co_mem, co_sing]
theorem co_big (a : Tm.{u}) : code (tBig a) = kBig (code a) := rfl
theorem co_imp (a b : Tm.{u}) : code (tImp a b) = kImp (code a) (code b) := by rw [tImp, co_neg, co_and, co_neg, kImp]
theorem co_all (u : ZFSet.{u}) (a : Tm.{u}) : code (tAll u a) = kAll u (code a) := by rw [tAll, co_neg, co_ex, co_neg, kAll]

/-- The rule for codes of variable-terms. -/
def RV (X : Set ZFSet.{u}) (u c t : ZFSet.{u}) : Prop := (∃ a : X, a.1 ∈ u ∧ t = cco a.1) ∨ t = cop .fst ∨ ∃ a : X, a.1 ∈ c ∧ t = ccm a.1 (cop .snd)

/-- The rule for codes of formula-terms; c is a set of codes of variable-terms. -/
def RF (X : Set ZFSet.{u}) (u c d t : ZFSet.{u}) : Prop := t = kTz ∨ (∃ a b : X, a.1 ∈ c ∧ b.1 ∈ c ∧ (t = kMem a.1 b.1 ∨ t = kMem a.1 (kSing b.1))) ∨ (∃ a : X, a.1 ∈ c ∧ t = kBig a.1) ∨
  (∃ a b : X, a.1 ∈ d ∧ b.1 ∈ d ∧ t = kImp a.1 b.1) ∨ ∃ a : X, a.1 ∈ d ∧ t = kAll u a.1

theorem RV.mono {u c c' t : ZFSet.{u}} (s : ∀ z ∈ c, z ∈ c') : RV X u c t → RV X u c' t := by
  rintro (h | h | ⟨a, h1, h2⟩); exacts [.inl h, .inr (.inl h), .inr (.inr ⟨a, s _ h1, h2⟩)]
theorem RF.mono {u c c' d d' t : ZFSet.{u}} (s : ∀ z ∈ c, z ∈ c') (s' : ∀ z ∈ d, z ∈ d') : RF X u c d t → RF X u c' d' t := by
  rintro (h | ⟨a, b, h1, h2, h3⟩ | ⟨a, h1, h2⟩ | ⟨a, b, h1, h2, h3⟩ | ⟨a, h1, h2⟩)
  exacts [.inl h, .inr (.inl ⟨a, b, s _ h1, s _ h2, h3⟩), .inr (.inr (.inl ⟨a, s _ h1, h2⟩)), .inr (.inr (.inr (.inl ⟨a, b, s' _ h1, s' _ h2, h3⟩))),
    .inr (.inr (.inr (.inr ⟨a, s' _ h1, h2⟩)))]

theorem rv_sound {c : ZFSet.{u}} (tX : Trans' X) (hc : c ∈ X) (k : Cl X (RV X u) c) (t : ZFSet.{u}) (ht : t ∈ c) : ∃ τ : Tm.{u}, VT u τ ∧ code τ = t := by
  induction h : t.rank using WellFoundedLT.induction generalizing t with
  | ind r ih =>
    subst h
    rcases k ⟨t, tX _ hc _ ht⟩ ht with ⟨a, h, e⟩ | e | ⟨a, h1, (h2 : t = _)⟩
    · exact ⟨_, .con a.1 h, e.symm⟩
    · exact ⟨_, .fst, e.symm⟩
    · obtain ⟨τ, c1, e1⟩ := ih _ (by rw [h2]; exact lt_cm1 _ _) a.1 h1 rfl
      exact ⟨_, .nxt τ c1, by rw [code, e1]; exact h2.symm⟩
theorem rf_sound {c d : ZFSet.{u}} (tX : Trans' X) (hc : c ∈ X) (hd : d ∈ X) (k : Cl X (RV X u) c) (k' : Cl X (RF X u c) d) (t : ZFSet.{u}) (ht : t ∈ d) :
    ∃ τ : Tm.{u}, FT u τ ∧ code τ = t := by
  induction h : t.rank using WellFoundedLT.induction generalizing t with
  | ind r ih =>
    subst h
    rcases k' ⟨t, tX _ hd _ ht⟩ ht with e | ⟨a, b, h1, h2, (h3 : t = _ ∨ t = _)⟩ | ⟨a, h1, (h2 : t = _)⟩ | ⟨a, b, h1, h2, (h3 : t = _)⟩ | ⟨a, h1, (h2 : t = _)⟩
    · exact ⟨_, .bot, e.symm⟩
    · obtain ⟨τ, c1, e1⟩ := rv_sound tX hc k _ h1
      obtain ⟨τ', c2, e2⟩ := rv_sound tX hc k _ h2
      rcases h3 with h3 | h3
      · exact ⟨_, .mem τ τ' c1 c2, by rw [h3, ← e1, ← e2, co_mem]⟩
      · exact ⟨_, .eq τ τ' c1 c2, by rw [h3, ← e1, ← e2, co_eq]⟩
    · obtain ⟨τ, c1, e1⟩ := rv_sound tX hc k _ h1
      exact ⟨_, .big τ c1, by rw [h2, ← e1, co_big]⟩
    · obtain ⟨τ, c1, e1⟩ := ih _ (by rw [h3]; exact lt_kImp1 _ _) a.1 h1 rfl
      obtain ⟨τ', c2, e2⟩ := ih _ (by rw [h3]; exact lt_kImp2 _ _) b.1 h2 rfl
      exact ⟨_, .imp τ τ' c1 c2, by rw [h3, ← e1, ← e2, co_imp]⟩
    · obtain ⟨τ, c1, e1⟩ := ih _ (by rw [h2]; exact lt_kAll _ _) a.1 h1 rfl
      exact ⟨_, .all τ c1, by rw [h2, ← e1, co_all]⟩

section Exist
variable {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M) {a : Ordinal.{u}} (l : Order.IsSuccLimit a) (hu : u ∈ M a)
include H l hu

omit l in
theorem cst_low {τ : Tm.{u}} (h : Cst (fun a => a ∈ u ∨ a = u) τ) : Cst (fun x => x ∈ M a) τ := h.mono fun x k => k.elim (H.tr a _ hu x) fun e => e ▸ hu

theorem rv_exists {τ : Tm.{u}} (h : VT u τ) : ∃ c ∈ M a, Cl (M a) (RV (M a) u) c ∧ code τ ∈ c := by
  have N := H.nice l
  have cX {τ} (h : VT u τ) : code τ ∈ M a := N.code (cst_low H hu h.cst)
  have m (c c' t : ZFSet.{u}) (s : ∀ z ∈ c, z ∈ c') : RV (M a) u c t → RV (M a) u c' t := RV.mono s
  induction h with
  | con b h =>
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l m N.emp N.emp (cX (.con b h)) (cl_empty N _) (cl_empty N _) fun w _ _ => .inl ⟨⟨b, N.tr _ hu b h⟩, h, rfl⟩
    exact ⟨w, h1, h2, h3⟩
  | fst =>
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l m N.emp N.emp (cX .fst) (cl_empty N _) (cl_empty N _) fun w _ _ => .inr (.inl rfl)
    exact ⟨w, h1, h2, h3⟩
  | nxt τ h ih =>
    obtain ⟨c, c1, c2, c3⟩ := ih
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l m c1 N.emp (cX (.nxt τ h)) c2 (cl_empty N _) fun w s _ => .inr (.inr ⟨⟨_, cX h⟩, s _ c3, rfl⟩)
    exact ⟨w, h1, h2, h3⟩

set_option maxRecDepth 4000 in
theorem rf_exists {τ : Tm.{u}} (h : FT u τ) : ∃ c ∈ M a, ∃ d ∈ M a, Cl (M a) (RV (M a) u) c ∧ Cl (M a) (RF (M a) u c) d ∧ code τ ∈ d := by
  have N := H.nice l
  have cV {τ} (h : VT u τ) : code τ ∈ M a := N.code (cst_low H hu h.cst)
  have cX {τ} (h : FT u τ) : code τ ∈ M a := N.code (cst_low H hu h.cst)
  have m (c d d' t : ZFSet.{u}) (s : ∀ z ∈ d, z ∈ d') : RF (M a) u c d t → RF (M a) u c d' t := RF.mono (fun _ h => h) s
  have uV {c c' : ZFSet.{u}} (h1 : c ∈ M a) (h2 : c' ∈ M a) (k1 : Cl (M a) (RV (M a) u) c) (k2 : Cl (M a) (RV (M a) u) c') :
      ∃ w ∈ M a, Cl (M a) (RV (M a) u) w ∧ (∀ z ∈ c, z ∈ w) ∧ ∀ z ∈ c', z ∈ w := by
    obtain ⟨w, e1, e2, -, e3⟩ := Cl.add H l (R := RV (M a) u) (fun _ _ _ s => RV.mono s) h1 h2 (cV .fst) k1 k2 fun w _ _ => .inr (.inl rfl)
    exact ⟨w, e1, e2, e3⟩
  induction h with
  | bot =>
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l (m ∅) N.emp N.emp (cX .bot) (cl_empty N _) (cl_empty N _) fun w _ _ => .inl rfl
    exact ⟨∅, N.emp, w, h1, cl_empty N _, h2, h3⟩
  | mem x y hx hy =>
    obtain ⟨c, c1, c2, c3⟩ := rv_exists H l hu hx
    obtain ⟨c', d1, d2, d3⟩ := rv_exists H l hu hy
    obtain ⟨b, b1, b2, b3, b4⟩ := uV c1 d1 c2 d2
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l (m b) N.emp N.emp (cX (.mem x y hx hy)) (cl_empty N _) (cl_empty N _)
      fun w _ _ => .inr (.inl ⟨⟨_, cV hx⟩, ⟨_, cV hy⟩, b3 _ c3, b4 _ d3, .inl (co_mem x y)⟩)
    exact ⟨b, b1, w, h1, b2, h2, h3⟩
  | eq x y hx hy =>
    obtain ⟨c, c1, c2, c3⟩ := rv_exists H l hu hx
    obtain ⟨c', d1, d2, d3⟩ := rv_exists H l hu hy
    obtain ⟨b, b1, b2, b3, b4⟩ := uV c1 d1 c2 d2
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l (m b) N.emp N.emp (cX (.eq x y hx hy)) (cl_empty N _) (cl_empty N _)
      fun w _ _ => .inr (.inl ⟨⟨_, cV hx⟩, ⟨_, cV hy⟩, b3 _ c3, b4 _ d3, .inr (co_eq x y)⟩)
    exact ⟨b, b1, w, h1, b2, h2, h3⟩
  | big x hx =>
    obtain ⟨c, c1, c2, c3⟩ := rv_exists H l hu hx
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l (m c) N.emp N.emp (cX (.big x hx)) (cl_empty N _) (cl_empty N _) fun w _ _ => .inr (.inr (.inl ⟨⟨_, cV hx⟩, c3, rfl⟩))
    exact ⟨c, c1, w, h1, c2, h2, h3⟩
  | imp x y hx hy ih ih' =>
    obtain ⟨c, c1, d, d1, c2, d2, d3⟩ := ih
    obtain ⟨c', c1', d', d1', c2', d2', d3'⟩ := ih'
    obtain ⟨b, b1, b2, b3, b4⟩ := uV c1 c1' c2 c2'
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l (m b) d1 d1' (cX (.imp x y hx hy)) (fun t ht => (d2 t ht).mono b3 fun _ h => h) (fun t ht => (d2' t ht).mono b4 fun _ h => h)
      fun w s s' => .inr (.inr (.inr (.inl ⟨⟨_, cX hx⟩, ⟨_, cX hy⟩, s _ d3, s' _ d3', co_imp x y⟩)))
    exact ⟨b, b1, w, h1, b2, h2, h3⟩
  | all x hx ih =>
    obtain ⟨c, c1, d, d1, c2, d2, d3⟩ := ih
    obtain ⟨w, h1, h2, h3, -⟩ := Cl.add H l (m c) d1 N.emp (cX (.all x hx)) d2 (cl_empty N _) fun w s _ => .inr (.inr (.inr (.inr ⟨⟨_, cX hx⟩, s _ d3, co_all u x⟩)))
    exact ⟨c, c1, w, h1, c2, h2, h3⟩
end Exist

set_option maxRecDepth 4000 in
/-- **A hierarchy knows the definable subsets at limits of limits.** -/
theorem fd_knows {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M) {γ : Ordinal.{u}} (hγ : LL γ) : Knows V (FD V) (M γ) := by
  have N := H.nice hγ.lim
  refine ⟨fun u hu => fd_sub.trans ((fr_knows H hγ).sub u hu), ?_⟩
  have : Dl V (M γ) 2 fun v => ∃ c d t e : M γ, (∀ q : M γ, q.1 ∈ c.1 → RV (M γ) (v 1).1 c.1 q.1) ∧ (∀ q : M γ, q.1 ∈ d.1 → RF (M γ) (v 1).1 c.1 d.1 q.1) ∧ t.1 ∈ d.1 ∧
      Just V (M γ) e.1 ∧ ZFSet.pair (kSep (v 1).1 t.1) (ZFSet.pair ∅ (v 0).1) ∈ e.1 := by
    refine Df.ex (Df.ex (Df.ex (Df.ex (Df.and ?_ (Df.and ?_ (Df.and ?_ (Df.and (df_just N ⟨_, fun _ => rfl⟩) ?_)))))))
    · simp only [RV]; dl N
    · simp only [RF, kMem, kNeg, kDif, kSing, kTz, kBig, kImp, kAnd, kAll, kEx]; dl N
    · dl N
    · simp only [kSep, kSing]; dl N
  refine this.congr fun v => ⟨?_, ?_⟩
  · rintro ⟨τ, h, e⟩
    obtain ⟨c, c1, d, d1, c2, d2, d3⟩ := rf_exists H hγ.lim (v 1).2 h
    obtain ⟨w, w1, w2, w3⟩ := val_cert H hγ _ (cst_low H (v 1).2 (sep_cst h))
    exact ⟨⟨c, c1⟩, ⟨d, d1⟩, ⟨_, N.tr _ d1 _ d3⟩, ⟨w, w1⟩, c2, d2, d3, w2, e ▸ w3⟩
  · rintro ⟨c, d, t, w, c2, d2, d3, w2, w3⟩
    obtain ⟨τ, h, e⟩ := rf_sound N.tr c.2 d.2 c2 d2 t.1 d3
    refine ⟨τ, h, just_val N w.2 w2 (tSep (v 1).1 τ) _ _ ?_⟩
    rw [← e] at w3; exact w3

end LogicUnity.CrossRepo.PlainMeas.Jh

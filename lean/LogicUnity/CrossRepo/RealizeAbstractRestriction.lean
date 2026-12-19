import LogicUnity.CrossRepo.AppDyadicCritical

/-!
# Local congruences for a bare embedding algebra

Dougherty and Jech, Lemma 5.6 and Proposition 5.5. The restriction here
is inclusive, so the argument applies at a point of an arbitrary well-order
without a successor operation. We use no identity or composition symbol.
-/

namespace LogicUnity.CrossRepo.RealizeAbstractRestriction

open LogicUnity.TrackA

variable {α : Type*} [LinearOrder α]

def MatchAt (γ x y : α) : Prop := x ≤ γ ∨ y ≤ γ → x = y

variable {γ x y z : α}

theorem MatchAt.refl (γ x : α) : MatchAt γ x x := fun _ => rfl

theorem MatchAt.symm (h : MatchAt γ x y) : MatchAt γ y x := fun u => (h u.symm).symm

theorem MatchAt.trans (h : MatchAt γ x y) (g : MatchAt γ y z) : MatchAt γ x z := by
  rintro (u|u)
  · have e := h (.inl u)
    exact e.trans (g (.inl (e ▸ u)))
  · have e := g (.inr u)
    exact (h (.inr (e.symm ▸ u))).trans e

variable [WellFoundedLT α] {E : EmbeddingAlgebra α}

variable (E) in
def chain (a : E.A) (xs : List E.A) := xs.foldl E.app a

theorem chain_dist (r a : E.A) (xs : List E.A) :
    E.app r (chain E a xs) = chain E (E.app r a) (xs.map (E.app r)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change E.app r (chain E (E.app a x) xs) =
      chain E (E.app (E.app r a) (E.app r x)) (xs.map (E.app r))
    rw [ih,E.ld]

/-- One application of an element fixing the output. -/
theorem single {r : E.A} (h : γ < E.crit r) (a : E.A) (δ : α) :
    MatchAt γ (E.act (E.app r a) δ) (E.act a δ) := by
  intro low
  have d : δ ≤ γ := low.elim (le_trans (E.act_strictMono _).le_apply)
    (le_trans (E.act_strictMono _).le_apply)
  have e := E.act_app r a δ
  rw [E.crit_fix r _ (d.trans_lt h)] at e
  rw [e] at low ⊢
  exact E.crit_fix r _ ((low.elim (le_trans (E.act_strictMono _).le_apply) id).trans_lt h)

variable (E) in
def Strip (γ : α) (n : ℕ) : Prop :=
  ∀ r : E.A, γ < E.crit r → ∀ a xs, xs.length ≤ n → ∀ δ,
    MatchAt γ (E.act (chain E (E.app r a) xs) δ) (E.act (chain E a xs) δ)

theorem unmap {n : ℕ} (ih : Strip E γ n) {r : E.A} (h : γ < E.crit r)
    (a : E.A) (xs : List E.A) (len : xs.length ≤ n + 1) (δ : α) :
    MatchAt γ (E.act (chain E a (xs.map (E.app r))) δ) (E.act (chain E a xs) δ) := by
  induction xs generalizing a with
  | nil => exact .refl _ _
  | cons b bs rec =>
    simp only [List.length_cons] at len
    change MatchAt γ (E.act (chain E (E.app a (E.app r b)) (bs.map (E.app r))) δ)
      (E.act (chain E (E.app a b) bs) δ)
    rw [E.ld]
    have big : γ < E.crit (E.app a r) := by
      rw [E.crit_app]
      exact h.trans_le (E.act_strictMono _).le_apply
    exact (rec _ (by omega)).trans (ih _ big _ _ (by omega) δ)

theorem strip (E : EmbeddingAlgebra α) (γ : α) (n : ℕ) : Strip E γ n := by
  induction n with
  | zero =>
    intro r h a xs len δ
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    exact single h a δ
  | succ n ih =>
    intro r h a xs len δ
    cases xs with
    | nil => exact single h a δ
    | cons b bs =>
      have l : bs.length ≤ n := by simpa using len
      let s := E.app (E.app r a) r
      have big : γ < E.crit s := by
        unfold s
        rw [E.crit_app]
        exact h.trans_le (E.act_strictMono _).le_apply
      have e : E.app s (E.app (E.app r a) b) = E.app r (E.app a b) := by
        unfold s
        rw [← E.ld,← E.ld]
      change MatchAt γ (E.act (chain E (E.app (E.app r a) b) bs) δ)
        (E.act (chain E (E.app a b) bs) δ)
      apply (single big (chain E (E.app (E.app r a) b) bs) δ).symm.trans
      rw [chain_dist,e]
      apply (ih r h (E.app a b) _ (by simpa using l) δ).trans
      exact unmap ih big _ _ (by omega) δ

variable (E) in
def lift (rs : List E.A) (a : E.A) := rs.foldl (fun b r => E.app r b) a

theorem lift_dist (rs : List E.A) (a b : E.A) :
    lift E rs (E.app a b) = E.app (lift E rs a) (lift E rs b) := by
  induction rs generalizing a b with
  | nil => rfl
  | cons r rs ih =>
    change lift E rs (E.app r (E.app a b)) = _
    rw [E.ld,ih]
    rfl

theorem lift_crit (rs : List E.A) (a : E.A) : E.crit a ≤ E.crit (lift E rs a) := by
  induction rs generalizing a with
  | nil => exact le_rfl
  | cons r rs ih =>
    apply le_trans _ (ih (E.app r a))
    rw [E.crit_app]
    exact (E.act_strictMono _).le_apply

variable (E) in
def Agree (γ : α) (a b : E.A) : Prop :=
  ∀ rs xs δ, MatchAt γ (E.act (chain E (lift E rs a) xs) δ)
    (E.act (chain E (lift E rs b) xs) δ)

variable {a b c : E.A}

theorem Agree.refl (γ : α) (a : E.A) : Agree E γ a a := fun _ _ _ => .refl _ _

theorem Agree.symm (h : Agree E γ a b) : Agree E γ b a := fun r x d => (h r x d).symm

theorem Agree.trans (h : Agree E γ a b) (g : Agree E γ b c) :
    Agree E γ a c := fun r x d => (h r x d).trans (g r x d)

theorem Agree.left (h : Agree E γ a b) (c : E.A) :
    Agree E γ (E.app c a) (E.app c b) := fun rs => h (c :: rs)

theorem Agree.right (h : Agree E γ a b) (c : E.A) :
    Agree E γ (E.app a c) (E.app b c) := by
  intro rs xs δ
  rw [lift_dist,lift_dist]
  exact h rs (lift E rs c :: xs) δ

theorem Agree.app {d : E.A} (h : Agree E γ a b) (g : Agree E γ c d) :
    Agree E γ (E.app a c) (E.app b d) := (h.right _).trans (g.left _)

theorem Agree.act (h : Agree E γ a b) (δ : α) :
    MatchAt γ (E.act a δ) (E.act b δ) := h [] [] δ

theorem Agree.crit (h : Agree E γ a b) : MatchAt γ (E.crit a) (E.crit b) := by
  intro low
  rcases lt_trichotomy (E.crit a) (E.crit b) with l|e|g
  · have u : E.crit a ≤ γ := low.elim id (l.le.trans ·)
    have f := E.crit_fix b _ l
    exact ((E.crit_lt a).ne (((h.act _ (.inr (f.trans_le u))).trans f).symm)).elim
  · exact e
  · have u : E.crit b ≤ γ := low.elim (g.le.trans ·) id
    have f := E.crit_fix a _ g
    exact ((E.crit_lt b).ne (f.symm.trans (h.act _ (.inl (f.trans_le u))))).elim

theorem drop (h : γ < E.crit a) (b : E.A) : Agree E γ (E.app a b) b := by
  intro rs xs δ
  rw [lift_dist]
  exact strip E γ xs.length _ (h.trans_le (lift_crit rs a)) _ _ le_rfl _

end LogicUnity.CrossRepo.RealizeAbstractRestriction

#print axioms LogicUnity.CrossRepo.RealizeAbstractRestriction.strip
#print axioms LogicUnity.CrossRepo.RealizeAbstractRestriction.Agree.app
#print axioms LogicUnity.CrossRepo.RealizeAbstractRestriction.Agree.crit
#print axioms LogicUnity.CrossRepo.RealizeAbstractRestriction.drop

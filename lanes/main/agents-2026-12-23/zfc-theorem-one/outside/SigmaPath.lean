import Sigma

/-! Not part of our library. Continues `Sigma.lean`: the relation χ, its path in the numbers, and what a set without minimal element gives in a model
of Z₂. **`hasPath_sigma`**: every true Σ¹₁ sentence is an axiom `HasPath`. -/
namespace QiOutside

open LogicUnity.CrossRepo.BoundedForm (Tm)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open LaverZ2.Search (add mul)

variable {M : Str} {B : SortContext sig} {n : ℕ}

/-! ### Finite pieces as numbers -/

/-- `w` is the remainder of a by (r+1)b+1, for s = (a, b). -/
def Gd (s r w : Num M) : Prop :=
  ∃ a b q, s = pair a b ∧ a = add (mul q (succ (mul (succ r) b))) w ∧ below w (succ (mul (succ r) b))
/-- The least such w. -/
def Ent (s r w : Num M) : Prop := Gd s r w ∧ ∀ w', below w' w → ¬ Gd s r w'
/-- The value at r of the piece p = (s, k), for r < k. -/
def E (p r w : Num M) : Prop := ∃ s k, p = pair s k ∧ below r k ∧ Ent s r w

theorem df_Gd (s r w : Tm n) : Df fun M _ v => Gd (M := M) (tval v s) (tval v r) (tval v w) := by
  let k : Tm n → Tm (n + 3) := fun t => twk (twk (twk t))
  let m : Tm (n + 3) := .succ (.mul (.succ (k r)) (.var 1))
  refine ((df_eq (k s) (tpair (.var 2) (.var 1))).and ((df_eq (.var 2) (.add (.mul (.var 0) m) (k w))).and (df_below (k w) m))).ex.ex.ex.of_iff
    fun M P v => ?_
  simp only [k, m, tval, tval_wk, tval_pair]; rfl
theorem df_Ent (s r w : Tm n) : Df fun M _ v => Ent (M := M) (tval v s) (tval v r) (tval v w) :=
  ((df_Gd s r w).and ((df_below (.var 0) (twk w)).imp (df_Gd (twk s) (twk r) (.var 0)).not).all).of_iff fun M P v => by
    simp only [tval, tval_wk]; rfl
theorem df_E (p r w : Tm n) : Df fun M _ v => E (M := M) (tval v p) (tval v r) (tval v w) :=
  ((df_eq (twk (twk p)) (tpair (.var 1) (.var 0))).and ((df_below (twk (twk r)) (.var 0)).and (df_Ent (.var 1) (twk (twk r)) (twk (twk w))))).ex.ex.of_iff
    fun M P v => by simp only [tval, tval_wk, tval_pair]; rfl

theorem below_cases (hM : Theory.Models M Z2) (a b : Num M) : below a b ∨ a = b ∨ below b a := Z2BM4.DiagramPairing.below_trichotomy hM a b

theorem Ent.unique (hM : Theory.Models M Z2) {s r w w' : Num M} (h : Ent s r w) (h' : Ent s r w') : w = w' := by
  rcases below_cases hM w w' with c | c | c
  · exact absurd h.1 (h'.2 _ c)
  · exact c
  · exact absurd h'.1 (h.2 _ c)
theorem E.unique (hM : Theory.Models M Z2) {p r w w' : Num M} (h : E p r w) (h' : E p r w') : w = w' := by
  obtain ⟨s, k, rfl, _, h⟩ := h
  obtain ⟨s', k', e, _, h'⟩ := h'
  obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM e
  exact h.unique hM h'

/-! ### The relation -/

def idx : SV B [] → ℕ
  | .inl x => x.index + 1
  | .inr x => nomatch x

def num : ℕ → Tm n
  | 0 => .zero
  | k + 1 => .succ (num k)
def nval (M : Str) : ℕ → Num M
  | 0 => zero M
  | k + 1 => succ (nval M k)
theorem tval_num (v : Fin n → Num M) (k : ℕ) : tval v (num k) = nval M k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg succ ih
theorem nval_full (k : ℕ) : nval fullModel k = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

/-- The piece of the sets. -/
def setPart (p : Num M) (X : SV B []) : PF M := fun r w => E p (pair (nval M (idx X)) r) w

/-- `p` is a finite function that does not contradict A. -/
def Adm (A : Formula sig B []) (p : Num M) : Prop :=
  (∀ s k, p = pair s k → ∀ r, below r k → ∃ w, E p r w) ∧ ∀ η : Env M B [], Ap A true η (setPart p) (part (zero M) (E p))

/-- `q` extends `p` by one value. -/
def Step (A : Formula sig B []) (q p : Num M) : Prop :=
  Adm A p ∧ Adm A q ∧ (∀ r w, E p r w → E q r w) ∧ ∃ s k s', p = pair s k ∧ q = pair s' (succ k)

theorem says_piece {A : Formula sig B []} (hA : NoSets A) (hB : Variable B N → False) (p : Tm n) : ∃ q : Fm n,
    ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M) (η : Env M B []), q.holds P v ↔ Ap A true η (setPart (tval v p)) (part (zero M) (E (tval v p))) := by
  have e : ∀ k : ℕ, ∃ u : Fm (n + 2), ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M), pf P v u = part (nval M k) (E (tval v p)) := fun k => by
    obtain ⟨u, hu⟩ := df_E (n := n + 2) (twk (twk p)) (tpair (num k) (.var 0)) (.var 1)
    refine ⟨u, fun M P v => ?_⟩
    funext a c
    refine propext ((hu M P _).trans ?_)
    simp only [tval_wk, tval_pair, tval_num]; rfl
  choose u hu using e
  obtain ⟨q, hq⟩ := says_ex A hA true (n := n) (fun x => (hB x).elim) (fun x => nomatch x) (fun X => u (idx X)) (u 0)
  refine ⟨q, fun M P v η => ?_⟩
  have := hq M P v η ⟨fun x => (hB x).elim, fun x => nomatch x⟩
  simp only [hu] at this
  exact this

/-- The sets of the environment do not matter for `Ap`. -/
theorem ap_env {A : Formula sig B []} (hA : NoSets A) (hB : Variable B N → False) (p : Num M) (η η' : Env M B [])
    (h : Ap A true η (setPart p) (part (zero M) (E p))) : Ap A true η' (setPart p) (part (zero M) (E p)) := by
  obtain ⟨q, hq⟩ := says_piece hA hB (n := 1) (.var 0)
  exact (hq M (fun _ => False) (fun _ => p) η').1 ((hq M (fun _ => False) (fun _ => p) η).2 h)

theorem df_Adm {A : Formula sig B []} (hA : NoSets A) (hB : Variable B N → False) (p : Tm n) : Df fun M _ v => Adm (M := M) A (tval v p) := by
  have a : Df fun M _ v => ∀ s k, tval v p = pair s k → ∀ r, below r k → ∃ w, E (M := M) (tval v p) r w := by
    refine ((df_eq (twk (twk p)) (tpair (.var 1) (.var 0))).imp ((df_below (.var 0) (.var 1)).imp
      (df_E (twk (twk (twk (twk p)))) (.var 1) (.var 0)).ex).all).all.all.of_iff fun M P v => ?_
    simp only [tval, tval_wk, tval_pair]; rfl
  refine a.and ?_
  obtain ⟨q, hq⟩ := says_piece hA hB p
  refine ⟨q, fun M P v => ?_⟩
  have η₀ : Env M B [] := ⟨fun {s} _ => (M.nonempty s).some, fun x => nomatch x⟩
  exact ⟨fun g η => (hq M P v η).1 g, fun g => (hq M P v η₀).2 (g η₀)⟩

theorem df_Step {A : Formula sig B []} (hA : NoSets A) (hB : Variable B N → False) (q p : Tm n) :
    Df fun M _ v => Step (M := M) A (tval v q) (tval v p) := by
  refine ((df_Adm hA hB p).and ((df_Adm hA hB q).and (((df_E (twk (twk p)) (.var 1) (.var 0)).imp (df_E (twk (twk q)) (.var 1) (.var 0))).all.all.and
    ((df_eq (twk (twk (twk p))) (tpair (.var 2) (.var 1))).and (df_eq (twk (twk (twk q))) (tpair (.var 0) (.succ (.var 1))))).ex.ex.ex))).of_iff
    fun M P v => ?_
  simp only [tval, tval_wk, tval_pair]; rfl

/-! ### In a model -/

def Agree (p q k : Num M) : Prop := ∀ r, below r k → ∀ w, E p r w ↔ E q r w
/-- Below k the values of p are the least possible ones, one after another. -/
def Left (P : Num M → Prop) (p k : Num M) : Prop :=
  ∀ q, P q → ∀ r, below r k → Agree p q r → ∀ w w', E p r w → E q r w' → ¬ below w' w
def Long (p k : Num M) : Prop := ∃ s l, p = pair s l ∧ ¬ below l k
def Good (P : Num M → Prop) (p k : Num M) : Prop := P p ∧ Long p k ∧ Left P p k

theorem df_Agree (p q k : Tm n) : Df fun M _ v => Agree (M := M) (tval v p) (tval v q) (tval v k) :=
  ((df_below (.var 0) (twk k)).imp ((df_E (twk (twk p)) (.var 1) (.var 0)).iff (df_E (twk (twk q)) (.var 1) (.var 0))).all).all.of_iff
    fun M P v => by simp only [tval, tval_wk]; rfl
theorem df_Good (p k : Tm n) : Df fun M P v => Good (M := M) P (tval v p) (tval v k) := by
  have l : Df fun M _ v => Long (M := M) (tval v p) (tval v k) :=
    ((df_eq (twk (twk p)) (tpair (.var 1) (.var 0))).and (df_below (.var 0) (twk (twk k))).not).ex.ex.of_iff
      fun M P v => by simp only [tval, tval_wk, tval_pair]; rfl
  refine (df_mem p).and (l.and ?_)
  let p2 : Tm (n + 2) := twk (twk p)
  refine ((df_mem (.var 0)).imp ((df_below (.var 0) (twk (twk k))).imp ((df_Agree p2 (.var 1) (.var 0)).imp
    ((df_E (twk (twk p2)) (.var 2) (.var 1)).imp ((df_E (.var 3) (.var 2) (.var 0)).imp (df_below (.var 0) (.var 1)).not)).all.all)).all).all.of_iff
      fun M P v => ?_
  simp only [p2, tval, tval_wk]; rfl

theorem below_long (hM : Theory.Models M Z2) {p k r : Num M} (h : Long p k) (hr : below r k) : ∃ s l, p = pair s l ∧ below r l := by
  obtain ⟨s, l, e, no⟩ := h
  refine ⟨s, l, e, ?_⟩
  rcases below_cases hM k l with c | c | c
  · exact Z2BM4.DiagramPairing.below_trans hM hr c
  · exact c ▸ hr
  · exact absurd c no

theorem self_succ (hM : Theory.Models M Z2) (x : Num M) : below x (succ x) := (Z2BM4.DiagramColumns.below_succ hM x x).2 (.inr rfl)

variable {A : Formula sig B []}

theorem good_ex (hM : Theory.Models M Z2) (P : Real M) (ne : ∃ x, member x P) (next : ∀ p, member p P → ∃ q, member q P ∧ Step A q p) (k : Num M) :
    ∃ p, Good (member · P) p k := by
  have d : Df (n := 4) fun M P v => ∃ p, Good (M := M) P p (v 0) := (df_Good (.var 0) (.var 1)).ex.of_iff fun M P v => Iff.rfl
  refine d.induct hM P (zero M) (zero M) (zero M) ?_ (fun k ih => ?_) k
  · obtain ⟨p, hp⟩ := ne
    obtain ⟨_, _, _, _, _, s, l, _, e, _⟩ := next p hp
    exact ⟨p, hp, ⟨s, l, e, Z2BM4.DiagramColumns.below_zero hM _⟩, fun _ _ r hr => (Z2BM4.DiagramColumns.below_zero hM _ hr).elim⟩
  · obtain ⟨p, hp, long, left⟩ := ih
    change Left (member · P) p k at left
    change Long p k at long
    obtain ⟨q₁, hq₁, admp, admq, ext, s, l, s', e, e'⟩ := next p hp
    have kl : below k (succ l) := by
      obtain ⟨_, l', e2, no⟩ := long
      obtain ⟨_, rfl⟩ := Z2BM4.DiagramPairing.injective hM (e.symm.trans e2)
      rcases below_cases hM k l with c | c | c
      · exact (Z2BM4.DiagramColumns.below_succ hM _ _).2 (.inl c)
      · exact (Z2BM4.DiagramColumns.below_succ hM _ _).2 (.inr c)
      · exact absurd c no
    have agree : Agree p q₁ k := fun r hr w => by
      refine ⟨ext r w, fun h => ?_⟩
      obtain ⟨s2, l2, e2, h2⟩ := below_long hM long hr
      obtain ⟨w', hw'⟩ := admp.1 _ _ e2 r h2
      exact (ext r w' hw').unique hM h ▸ hw'
    obtain ⟨w₁, hw₁⟩ := admq.1 _ _ e' k kl
    have c : Df (n := 4) fun M P v => ∃ q, P q ∧ Agree (M := M) (v 1) q (v 2) ∧ E q (v 2) (v 0) :=
      ((df_mem (.var 0)).and ((df_Agree (.var 2) (.var 0) (.var 3)).and (df_E (.var 0) (.var 3) (.var 1)))).ex.of_iff fun M P v => Iff.rfl
    obtain ⟨w, ⟨q, hq, ag, hw⟩, least⟩ := c.least hM P p k (zero M) ⟨w₁, q₁, hq₁, agree, hw₁⟩
    change Agree p q k at ag
    change E q k w at hw
    have least : ∀ y, below y w → ¬ ∃ q, member q P ∧ Agree p q k ∧ E q k y := least
    refine ⟨q, hq, ?_, fun q' hq' r hr ag' v v' hv hv' => ?_⟩
    · obtain ⟨s2, l2, e2, h2, _⟩ := hw
      refine ⟨s2, l2, e2, fun h => ?_⟩
      rcases (Z2BM4.DiagramColumns.below_succ hM _ _).1 h with h | rfl
      · exact Z2BM4.DiagramPairing.below_irrefl hM _ (Z2BM4.DiagramPairing.below_trans hM h h2)
      · exact Z2BM4.DiagramPairing.below_irrefl hM _ h2
    · rcases (Z2BM4.DiagramColumns.below_succ hM _ _).1 hr with hr | rfl
      · refine left q' hq' r hr (fun x hx y => ?_) v v' ((ag r hr v).2 hv) hv'
        exact (ag x (Z2BM4.DiagramPairing.below_trans hM hx hr) y).trans (ag' x hx y)
      · obtain rfl := hv.unique hM hw
        exact fun lt => least v' lt ⟨q', hq', fun x hx y => (ag x hx y).trans (ag' x hx y), hv'⟩

theorem good_agree (hM : Theory.Models M Z2) (P : Real M) (adm : ∀ p, member p P → Adm A p) {p q k l : Num M} (hp : Good (member · P) p k)
    (hq : Good (member · P) q l) (kl : ¬ below l k) : Agree p q k := by
  have d : Df (n := 4) fun M _ v => ¬ below (v 3) (v 0) → Agree (M := M) (v 1) (v 2) (v 0) :=
    (df_below (.var 3) (.var 0)).not.imp (df_Agree (.var 1) (.var 2) (.var 0))
  have key : ∀ x, ¬ below k x → Agree p q x := d.induct hM P p q k (fun _ r hr => (Z2BM4.DiagramColumns.below_zero hM _ hr).elim) fun x ih hx => by
    have ih : ¬ below k x → Agree p q x := ih
    have hx : ¬ below k (succ x) := hx
    have ag := ih fun c => hx ((Z2BM4.DiagramColumns.below_succ hM _ _).2 (.inl c))
    have xk : below x k := by
      rcases below_cases hM x k with c | c | c
      · exact c
      · exact absurd (c ▸ self_succ hM x) hx
      · exact absurd ((Z2BM4.DiagramColumns.below_succ hM _ _).2 (.inl c)) hx
    have xl : below x l := by
      rcases below_cases hM k l with c | c | c
      · exact Z2BM4.DiagramPairing.below_trans hM xk c
      · exact c ▸ xk
      · exact absurd c kl
    obtain ⟨s1, l1, e1, h1⟩ := below_long hM hp.2.1 xk
    obtain ⟨s2, l2, e2, h2⟩ := below_long hM hq.2.1 xl
    obtain ⟨w, hw⟩ := (adm p hp.1).1 _ _ e1 x h1
    obtain ⟨w', hw'⟩ := (adm q hq.1).1 _ _ e2 x h2
    have same : w = w' := by
      rcases below_cases hM w w' with c | c | c
      · exact absurd c (hq.2.2 p hp.1 x xl (fun r hr y => (ag r hr y).symm) _ _ hw' hw)
      · exact c
      · exact absurd c (hp.2.2 q hq.1 x xk ag _ _ hw hw')
    intro r hr y
    rcases (Z2BM4.DiagramColumns.below_succ hM _ _).1 hr with hr | rfl
    · exact ag r hr y
    · exact ⟨fun h => h.unique hM hw ▸ same ▸ hw', fun h => h.unique hM hw' ▸ same ▸ hw⟩
  exact key k (Z2BM4.DiagramPairing.below_irrefl hM k)

/-- **A set without minimal element gives sets with A.** -/
theorem sets_of_path (hM : Theory.Models M Z2) (hB : Variable B N → False) (P : Real M) (ne : ∃ x, member x P)
    (next : ∀ p, member p P → ∃ q, member q P ∧ Step A q p) : ∃ η : Env M B [], A.satisfies η := by
  have adm : ∀ p, member p P → Adm A p := fun p hp => (next p hp).choose_spec.2.1
  let I := {x : Num M × Num M // Good (member · P) x.1 x.2}
  let V : I → PF M := fun i r w => below r i.1.2 ∧ E i.1.1 r w
  have comp : ∀ i j : I, (∀ r w, V i r w → V j r w) ∨ ∀ r w, V j r w → V i r w := by
    have one : ∀ i j : I, ¬ below j.1.2 i.1.2 → ∀ r w, V i r w → V j r w := fun i j h r w ⟨h1, h2⟩ => by
      refine ⟨?_, (good_agree hM P adm i.2 j.2 h r h1 w).1 h2⟩
      rcases below_cases hM i.1.2 j.1.2 with c | c | c
      · exact Z2BM4.DiagramPairing.below_trans hM h1 c
      · exact c ▸ h1
      · exact absurd c h
    intro i j
    by_cases c : below j.1.2 i.1.2
    · exact .inr (one j i fun c' => Z2BM4.DiagramPairing.below_irrefl hM _ (Z2BM4.DiagramPairing.below_trans hM c c'))
    · exact .inl (one i j c)
  have total : ∀ r, ∃ i w, V i r w := fun r => by
    obtain ⟨p, hp⟩ := good_ex hM P ne next (succ r)
    obtain ⟨s, l, e, h⟩ := below_long hM hp.2.1 (self_succ hM r)
    obtain ⟨w, hw⟩ := (adm p hp.1).1 _ _ e r h
    exact ⟨⟨(p, succ r), hp⟩, w, self_succ hM r, hw⟩
  have uniq : ∀ i j r w w', V i r w → V j r w' → w = w' := fun i j r w w' h h' => by
    rcases comp i j with c | c
    · exact (c r w h).2.unique hM h'.2
    · exact h.2.unique hM (c r w' h').2
  have sets : ∀ X : SV B [], ∃ Q : Real M, ∀ r, member r Q ↔ ∃ i, V i (pair (nval M (idx X)) r) (zero M) := fun X => by
    have d : Df (n := 4) fun M P v => ∃ p k, Good (M := M) P p k ∧ below (pair (v 1) (v 0)) k ∧ E p (pair (v 1) (v 0)) (zero M) :=
      ((df_Good (.var 1) (.var 0)).and ((df_below (tpair (.var 3) (.var 2)) (.var 0)).and (df_E (.var 1) (tpair (.var 3) (.var 2)) .zero))).ex.ex.of_iff
        fun M P v => Iff.rfl
    obtain ⟨Q, hQ⟩ := d.set hM P (nval M (idx X)) (zero M) (zero M)
    refine ⟨Q, fun r => (hQ r).trans ?_⟩
    exact ⟨fun ⟨p, k, h1, h2⟩ => ⟨⟨(p, k), h1⟩, h2⟩, fun ⟨i, h⟩ => ⟨_, _, i.2, h⟩⟩
  choose Q hQ using sets
  let η : Env M B [] := ⟨fun {s} x => match s, x with
    | .num, x => (hB x).elim
    | .set, x => Q (.inl x), fun x => nomatch x⟩
  have ηQ : ∀ X : SV B [], sval η X = Q X := fun X => by
    cases X with
    | inl x => rfl
    | inr x => cases x
  refine ⟨η, (ap_limit (I := I) A true η (U := fun i X r w => V i (pair (nval M (idx X)) r) w) (W := fun i => part (zero M) (V i)) ⟨?_, ?_⟩ ?_ ?_).2 rfl⟩
  · exact fun i j => (comp i j).imp (fun h => ⟨fun _ _ _ => h _ _, fun _ _ => h _ _⟩) (fun h => ⟨fun _ _ _ => h _ _, fun _ _ => h _ _⟩)
  · exact fun r => total _
  · intro X r
    obtain ⟨i, w, h⟩ := total (pair (nval M (idx X)) r)
    refine ⟨i, w, h, ?_⟩
    rw [ηQ, hQ]
    exact ⟨fun e => ⟨i, e ▸ h⟩, fun ⟨j, h'⟩ => uniq _ _ _ _ _ h h'⟩
  · intro i
    exact ap_mono A true η (fun _ _ _ h => h.2) (fun _ _ h => h.2) ((adm _ i.2.1).2 η)

/-! ### In the numbers -/

theorem index_inj : ∀ {Γ : SortContext sig} {s : sig.SortSymbol} (x y : Variable Γ s), x.index = y.index → x = y
  | _, _, .here, .here, _ => rfl
  | _, _, .here, .there _, h => absurd h (Nat.succ_ne_zero _).symm
  | _, _, .there _, .here, h => absurd h (Nat.succ_ne_zero _)
  | _, _, .there x, .there y, h => congrArg Variable.there (index_inj x y (Nat.succ.inj h))

theorem idx_inj {X Y : SV B []} (h : idx X = idx Y) : X = Y := by
  match X, Y with
  | .inl x, .inl y => exact congrArg Sum.inl (index_inj x y (Nat.succ.inj h))

theorem below_full {a b : ℕ} : below (M := fullModel) a b ↔ a < b := by
  constructor
  · rintro ⟨d, h⟩
    have : a + (d + 1) = b := h
    omega
  · intro h
    obtain ⟨d, hd⟩ : ∃ d : ℕ, a + (d + 1) = b := ⟨b - a - 1, by omega⟩
    exact ⟨d, hd⟩

theorem ent_full (a b r w : ℕ) : Ent (M := fullModel) (pair (M := fullModel) a b) r w ↔ w = a % ((r + 1) * b + 1) := by
  have g : ∀ w : ℕ, Gd (M := fullModel) (pair (M := fullModel) a b) r w ↔ w = a % ((r + 1) * b + 1) := fun w => by
    constructor
    · rintro ⟨a', b', q, e, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := pair_inj e
      have h1 : a = q * ((r + 1) * b + 1) + w := h1
      have h2 : w < (r + 1) * b + 1 := below_full.1 h2
      rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    · rintro rfl
      exact ⟨a, b, (a / ((r + 1) * b + 1) : ℕ), rfl, (Nat.div_add_mod' _ _).symm, below_full.2 (Nat.mod_lt _ (Nat.succ_pos _))⟩
  unfold Ent
  rw [g]
  refine ⟨fun h => h.1, fun h => ⟨h, fun w' hw' h' => ?_⟩⟩
  have := below_full.1 hw'
  have h' := (g w').1 h'
  omega

/-- Finite pieces of any function are given by numbers. -/
theorem piece_ex (V : ℕ → ℕ) (k : ℕ) : ∃ s : ℕ, ∀ r < k, ∀ w : ℕ, Ent (M := fullModel) s r w ↔ w = V r := by
  let L := (List.range k).map V
  refine ⟨pair (M := fullModel) (Nat.unbeta L).unpair.1 (Nat.unbeta L).unpair.2, fun r hr w => ?_⟩
  rw [ent_full]
  have := Nat.beta_unbeta_coe L ⟨r, by simpa [L] using hr⟩
  rw [Nat.beta] at this
  rw [this]; simp [L]

/-- A formula as in `Sigma.lean`, for a set of sets. -/
theorem sigma_formula {A : Formula sig B []} (hA : NoSets A) (hB : Variable B N → False) : ∃ χ : FormulaR, Arithmetic χ ∧
    ((∃ η : Env fullModel B [], A.satisfies η) → ¬ Mins fullModel χ) ∧
    ∀ M : Str, Theory.Models M Z2 → ¬ Mins M χ → ∃ η : Env M B [], A.satisfies η := by
  classical
  obtain ⟨χ, h1, h2⟩ := (df_Step hA hB (n := 2) (.var 0) (.var 1)).formula
  have h2 : ∀ (M : Str) (q p : Num M), Rel M χ q p ↔ Step A q p := h2
  refine ⟨χ, h1, ?_, fun M hM no => ?_⟩
  · rintro ⟨η, hη⟩ mins
    obtain ⟨g, hg⟩ := ap_true A hA true η (by simp [hη])
    obtain ⟨V, hV⟩ := glue fun k => if k = 0 then g else if h : ∃ X : SV B [], idx X = k then ofSet (sval η h.choose) else id
    have hV0 : part (M := fullModel) (zero fullModel) (ofFun V) = ofFun g := (hV 0).trans (by simp)
    have hVX : ∀ X : SV B [], part (M := fullModel) (nval fullModel (idx X)) (ofFun V) = setsOf η X := fun X => by
      have pos : idx X ≠ 0 := by
        cases X with
        | inl x => exact Nat.succ_ne_zero _
        | inr x => cases x
      have h : ∃ Y : SV B [], idx Y = idx X := ⟨X, rfl⟩
      rw [nval_full, hV, if_neg pos, dif_pos h, idx_inj h.choose_spec]; rfl
    let P : ℕ → Prop := fun p => ∃ s k : ℕ, p = pair (M := fullModel) s k ∧ ∀ r < k, ∀ w : ℕ, Ent (M := fullModel) s r w ↔ w = V r
    have val : ∀ (s k : ℕ), (∀ r < k, ∀ w : ℕ, Ent (M := fullModel) s r w ↔ w = V r) → ∀ r w : ℕ,
        E (M := fullModel) (pair (M := fullModel) s k) r w ↔ r < k ∧ w = V r := fun s k h r w => by
      constructor
      · rintro ⟨s', k', e, h3, h4⟩
        obtain ⟨rfl, rfl⟩ := pair_inj e
        have h3 := below_full.1 h3
        exact ⟨h3, (h r h3 w).1 h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨s, k, rfl, below_full.2 h3, (h r h3 w).2 h4⟩
    have adm : ∀ p, P p → Adm (M := fullModel) A p := by
      rintro p ⟨s, k, rfl, h⟩
      refine ⟨fun s' k' e r hr => ?_, fun η' => ap_env hA hB _ η η' (ap_mono A true η ?_ ?_ hg)⟩
      · obtain ⟨rfl, rfl⟩ := pair_inj e
        exact ⟨V r, (val s k h r _).2 ⟨below_full.1 hr, rfl⟩⟩
      · intro X r w hw
        rw [← hVX X]
        exact ((val s k h _ _).1 hw).2
      · intro r w hw
        rw [← hV0]
        exact ((val s k h _ _).1 hw).2
    obtain ⟨p, hp, no⟩ := mins P ⟨(pair (M := fullModel) (0 : ℕ) (0 : ℕ) : ℕ), 0, 0, rfl, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
    have hp' : P p := hp
    obtain ⟨s, k, rfl, h⟩ := hp'
    obtain ⟨s', h'⟩ := piece_ex V (k + 1)
    have hq : P (pair (M := fullModel) s' (k + 1 : ℕ)) := ⟨s', k + 1, rfl, h'⟩
    refine no _ ((h2 _ _ _).2 ⟨adm _ hp, adm _ hq, fun r w hw => ?_, s, k, s', rfl, rfl⟩) hq
    obtain ⟨h3, h4⟩ := (val s k h r w).1 hw
    exact (val s' (k + 1) h' r w).2 ⟨Nat.lt_succ_of_lt h3, h4⟩
  · simp only [Mins, not_forall] at no
    obtain ⟨P, ne, no⟩ := no
    refine sets_of_path hM hB P ne fun p hp => ?_
    by_contra c
    exact no ⟨p, hp, fun q h hq => c ⟨q, hq, (h2 M q p).1 h⟩⟩

/-! ### Σ¹₁ sentences -/

/-- `∃ X₁ … ∃ X_k A`, `A` without quantifiers over sets and without equations between sets. -/
inductive Sigma11 : ∀ {B : SortContext sig}, Formula sig B [] → Prop
  | base {B : SortContext sig} {A : Formula sig B []} : NoSets A → Sigma11 A
  | ex {B : SortContext sig} {A : Formula sig (S :: B) []} : Sigma11 A → Sigma11 (.existsE S A)

theorem Sigma11.block {B : SortContext sig} {A : Formula sig B []} (h : Sigma11 A) : (Variable B N → False) →
    ∃ (B' : SortContext sig) (A' : Formula sig B' []), NoSets A' ∧ (Variable B' N → False) ∧
      ∀ M : Str, (∃ η : Env M B [], A.satisfies η) ↔ ∃ η : Env M B' [], A'.satisfies η := by
  induction h with
  | @base B A h => exact fun hB => ⟨B, A, h, hB, fun M => Iff.rfl⟩
  | @ex B A _ ih =>
    intro hB
    obtain ⟨B', A', h1, h2, h3⟩ := ih fun x => match x with | .there x => hB x
    refine ⟨B', A', h1, h2, fun M => Iff.trans ⟨fun ⟨η, X, h⟩ => ⟨η.pushBound (sort := S) X, h⟩, fun ⟨η, h⟩ => ?_⟩ (h3 M)⟩
    refine ⟨⟨fun x => η.boundVal (.there x), η.freeVal⟩, η.boundVal .here, ?_⟩
    have e : (⟨fun x => η.boundVal (.there x), η.freeVal⟩ : Env M B []).pushBound (sort := S) (η.boundVal .here) = η := by
      apply Env.ext
      · intro _ x; cases x <;> rfl
      · intro _ x; rfl
    exact e.symm ▸ h

/-- **Every true Σ¹₁ sentence is an axiom `HasPath`.** -/
theorem hasPath_sigma {s : Sentence sig} (h : Sigma11 s) (t : s.TrueIn fullModel) : HasPath s := by
  obtain ⟨B, A, h1, h2, h3⟩ := h.block fun x => nomatch x
  obtain ⟨χ, h4, h5, h6⟩ := sigma_formula h1 h2
  exact ⟨χ, h4, h5 ((h3 fullModel).1 ⟨Env.empty, t⟩), fun M hM no => by
    obtain ⟨η, h⟩ := (h3 M).2 (h6 M hM no)
    rwa [Env.empty_unique η] at h⟩

/-- **The ordinal of Z₂ bounds what Z₂ with all true Σ¹₁ sentences proves**: if it derives the minimum principle for the arithmetical relation φ, this
relation is well-founded with ranks bounded by an ordinal below that of Z₂. -/
theorem bounded_of_true_sigma {φ : FormulaR} (ar : Arithmetic φ)
    (D : HilbertDerivation (Plus fun s => Sigma11 s ∧ s.TrueIn fullModel) [] (sentence φ)) : Bounded (Rel fullModel φ) :=
  bounded_of_proof (fun _ h => hasPath_sigma h.1 h.2) ar D

end QiOutside

#print axioms QiOutside.bounded_of_true_sigma

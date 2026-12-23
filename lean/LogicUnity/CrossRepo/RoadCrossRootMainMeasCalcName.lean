import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcIter
import Mathlib.Computability.Primrec.List

/-!
# Finite names, their normal form and a comparison

A name is a base and a finite list of exponents: `(some i, [k₁, …, kₘ])` stands for the seed i plus
ω^k₁ + … + ω^kₘ, and `(none, [k₁, …, kₘ])` for the ordinal ω^k₁ + … + ω^kₘ. Every list is a name.
* `nf`: the normal form; it drops exponents that are absorbed by a later one. `ev_eq_iff`: two names have the
  same point iff their normal forms are equal. `nf_iff`: a name is normal iff its exponents do not increase.
* `nlt`: the comparison. `nlt_iff`: it is right in every iterate along every linear order of the indices.
* `nf_primrec`, `nlt_primrec`: both are primitive recursive if the index order is.
* `named_iff_free`: the points with a name are the points without parameters.
* `ev_map`: a map of the indices acts on names by renaming the seed.
-/

namespace LogicUnity.CrossRepo.MainMeasCalc
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Lists of exponents -/

/-- ω^k₁ + … + ω^kₘ. -/
noncomputable def val : List ℕ → Ordinal.{u}
  | [] => 0
  | k :: l => W k + val l

/-- One step of the normal form: k is dropped if a larger exponent follows. -/
def put (k : ℕ) (l : List ℕ) : List ℕ := if k < l.head?.getD 0 then l else k :: l

/-- The normal form of a list. -/
def norm (l : List ℕ) : List ℕ := l.foldr put []

/-- The exponents do not increase. -/
abbrev Dec (l : List ℕ) : Prop := l.Pairwise (· ≥ ·)

theorem dec_cons {k : ℕ} {l : List ℕ} : Dec (k :: l) ↔ l.head?.getD 0 ≤ k ∧ Dec l := by
  unfold Dec
  rw [List.pairwise_cons]
  refine and_congr_left fun d => ?_
  cases l with
  | nil => simp
  | cons m l =>
    simp only [List.head?_cons, Option.getD_some]
    refine ⟨fun h => h m (by simp), fun h j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h
    · exact le_trans ((List.pairwise_cons.mp d).1 j hj) h

theorem norm_cons (k : ℕ) (l : List ℕ) : norm (k :: l) = put k (norm l) := rfl

theorem norm_dec : ∀ l : List ℕ, Dec (norm l)
  | [] => List.Pairwise.nil
  | k :: l => by
    rw [norm_cons, put]
    split
    · exact norm_dec l
    · next h => exact dec_cons.mpr ⟨not_lt.mp h, norm_dec l⟩

theorem norm_of_dec : ∀ {l : List ℕ}, Dec l → norm l = l
  | [], _ => rfl
  | k :: l, h => by
    obtain ⟨a, b⟩ := dec_cons.mp h
    rw [norm_cons, norm_of_dec b, put, if_neg (not_lt.mpr a)]

theorem W_principal (k : ℕ) : IsPrincipal (· + ·) (W.{u} k) := by
  have := isPrincipal_add_omega0_opow (k : Ordinal.{u})
  rwa [opow_natCast] at this

theorem W_strict {k l : ℕ} (h : k < l) : W.{u} k < W l := by
  rw [W, W, ← opow_natCast, ← opow_natCast]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (Nat.cast_lt.mpr h)

theorem val_lt : ∀ {l : List ℕ} {k : ℕ}, (∀ j ∈ l, j < k) → val.{u} l < W k
  | [], k, _ => W_pos k
  | j :: l, k, h => W_principal k (W_strict (h j (by simp))) (val_lt fun i hi => h i (by simp [hi]))

theorem val_norm : ∀ l : List ℕ, val.{u} (norm l) = val l
  | [] => rfl
  | k :: l => by
    rw [norm_cons, put]
    split
    · next h =>
      rw [val, ← val_norm l]
      cases e : norm l with
      | nil => simp [e] at h
      | cons m t =>
        rw [e] at h
        exact (absorb (W_strict h) (le_self_add)).symm
    · rw [val, val, val_norm l]

/-- One step of the comparison: the rest of the first list, and the answer if there is one. -/
def step (st : List ℕ × Option Bool) (b : ℕ) : List ℕ × Option Bool :=
  Option.casesOn (motive := fun _ => List ℕ × Option Bool) st.2
    (List.casesOn (motive := fun _ => List ℕ × Option Bool) st.1 ([], some true)
      fun a t => if a < b then (t, some true) else if b < a then (t, some false) else (t, none))
    fun x => (st.1, some x)

/-- The comparison of lists from the left; a proper initial part is smaller. -/
def ltL (l l' : List ℕ) : Bool := decide ((l'.foldl step (l, none)).2 = some true)

theorem foldl_some (x : Bool) : ∀ (l' l : List ℕ), (l'.foldl step (l, some x)).2 = some x
  | [], _ => rfl
  | _ :: l', l => foldl_some x l' l

theorem ltL_nil_right (l : List ℕ) : ltL l [] = false := rfl

theorem ltL_nil_cons (b : ℕ) (l' : List ℕ) : ltL [] (b :: l') = true := by
  have : (List.foldl step ([], none) (b :: l')).2 = some true := foldl_some true l' []
  exact decide_eq_true this

theorem ltL_cons (a b : ℕ) (l l' : List ℕ) :
    ltL (a :: l) (b :: l') = true ↔ a < b ∨ a = b ∧ ltL l l' = true := by
  have e : List.foldl step (a :: l, none) (b :: l') =
      List.foldl step (if a < b then (l, some true) else if b < a then (l, some false) else (l, none)) l' := rfl
  unfold ltL
  rw [e]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, foldl_some]
  · simp
  · simp [h, h.ne', not_lt.mpr h.le, foldl_some]

theorem ltL_iff : ∀ {l l' : List ℕ}, Dec l → Dec l' → (ltL l l' = true ↔ val.{u} l < val l')
  | l, [], _, _ => by simp [ltL_nil_right, val]
  | [], _ :: _, _, _ => by
    simp only [ltL_nil_cons, true_iff]
    exact (W_pos _).trans_le le_self_add
  | a :: l, b :: l', h, h' => by
    rw [ltL_cons]
    have small {a b : ℕ} {l l' : List ℕ} (h : Dec (a :: l)) (k : a < b) : val.{u} (a :: l) < val (b :: l') := by
      refine lt_of_lt_of_le (val_lt fun j hj => ?_) (le_self_add : W b ≤ _)
      rcases List.mem_cons.mp hj with rfl | hj
      · exact k
      · exact ((List.pairwise_cons.mp h).1 j hj).trans_lt k
    rcases lt_trichotomy a b with k | rfl | k
    · exact iff_of_true (.inl k) (small h k)
    · rw [val, val, add_lt_add_iff_left, ← ltL_iff (List.pairwise_cons.mp h).2 (List.pairwise_cons.mp h').2]
      simp
    · exact iff_of_false (by rintro (c | c); exacts [lt_asymm c k, k.ne' c.1]) (lt_asymm (small h' k))

theorem ltL_irrefl : ∀ l : List ℕ, ltL l l = false
  | [] => rfl
  | a :: l => by
    have := ltL_irrefl l
    rw [← Bool.not_eq_true, ltL_cons]
    simp [this]

/-- Different nonincreasing lists have different values. -/
theorem val_inj : ∀ {l l' : List ℕ}, Dec l → Dec l' → val.{u} l = val l' → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: l', _, _, e => absurd e ((W_pos b).trans_le le_self_add).ne
  | a :: l, [], _, _, e => absurd e.symm ((W_pos a).trans_le le_self_add).ne
  | a :: l, b :: l', h, h', e => by
    have n1 := fun c => ((ltL_iff.{u} h h').mp c).ne e
    have n2 := fun c => ((ltL_iff.{u} h' h).mp c).ne e.symm
    rw [ltL_cons] at n1 n2
    obtain rfl : a = b := le_antisymm (not_lt.mp fun c => n2 (.inl c)) (not_lt.mp fun c => n1 (.inl c))
    rw [val_inj (List.pairwise_cons.mp h).2 (List.pairwise_cons.mp h').2 (add_left_cancel e)]

/-- Every ordinal below ω^ω is the value of a list. -/
theorem exists_val (δ : Ordinal.{u}) : δ < ω ^ (ω : Ordinal.{u}) → ∃ l, val l = δ := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro hδ
    by_cases z : δ = 0
    · exact ⟨[], z.symm⟩
    obtain ⟨m, hm⟩ := dl_lt ⟨δ, hδ⟩
    -- the largest k with ω^k ≤ δ
    have ex : ∃ k, δ < W k := ⟨m, hm⟩
    classical
    obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun e => z ?_
      have := Nat.find_spec ex
      rw [e] at this
      simpa [W] using this
    have up : δ < W (k+1) := hk ▸ Nat.find_spec ex
    have low : W k ≤ δ := not_lt.mp (Nat.find_min ex (by omega))
    have e : W k + (δ - W k) = δ := Ordinal.add_sub_cancel_of_le low
    have le : δ - W k ≤ δ := Ordinal.sub_le_self _ _
    rcases le.lt_or_eq with lt | eq
    · obtain ⟨l, hl⟩ := ih _ lt (le.trans_lt hδ)
      exact ⟨k :: l, by rw [val, hl, e]⟩
    · rw [eq] at e
      have mul : ∀ n : ℕ, W k * n ≤ δ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have : W k + W k * n = W k * ((n + 1 : ℕ) : Ordinal.{u}) := by
            rw [Nat.add_comm n 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          rw [← this]
          exact ((add_le_add_iff_left _).mpr ih).trans e.le
      refine absurd up (not_lt.mpr ?_)
      rw [W_succ]
      refine (Ordinal.mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun c hc => ?_
      obtain ⟨n, rfl⟩ := lt_omega0.mp hc
      exact mul n

/-! ### Names -/

/-- A name: a seed or 0, and a list of exponents. -/
abbrev Nm (I : Type v) := Option I × List ℕ

theorem val_dl (l : List ℕ) : val.{u} l < (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ j ∈ l, j < k := ⟨l.sum + 1, fun j hj => Nat.lt_succ_of_le (List.le_sum_of_mem hj)⟩
  exact W_dl (val_lt hk)

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v}

/-- The position of a name. -/
noncomputable def ev : Nm I → Pos θ I
  | (none, l) => .inl ⟨val l, dl_theta h ⟨_, val_dl l⟩⟩
  | (some i, l) => .inr (i, ⟨val l, val_dl l⟩)

/-- The normal form. -/
def nf (t : Nm I) : Nm I := (t.1, norm t.2)

theorem nf_idem (t : Nm I) : nf (nf t) = nf t := by
  rw [nf, nf, norm_of_dec (norm_dec _)]

/-- **Recognition**: a name is normal iff its exponents do not increase. -/
theorem nf_iff (t : Nm I) : nf t = t ↔ Dec t.2 :=
  ⟨fun e => by rw [← e]; exact norm_dec _, fun d => Prod.ext rfl (norm_of_dec d)⟩

theorem ev_nf (t : Nm I) : ev h (nf t) = ev h t := by
  obtain ⟨_ | i, l⟩ := t
  · exact congrArg Sum.inl (Subtype.ext (val_norm l))
  · exact congrArg (fun δ => Sum.inr (i, δ)) (Subtype.ext (val_norm l))

/-- **Canonical form**: two names have the same position iff they have the same normal form. -/
theorem ev_eq_iff (t t' : Nm I) : ev h t = ev h t' ↔ nf t = nf t' := by
  refine ⟨fun e => ?_, fun e => by rw [← ev_nf h t, e, ev_nf h t']⟩
  rw [← ev_nf h t, ← ev_nf h t'] at e
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t'
  · have := congrArg (Subtype.val) (Sum.inl.inj e)
    exact Prod.ext rfl (val_inj (norm_dec l) (norm_dec l') this)
  · exact absurd e Sum.inl_ne_inr
  · exact absurd e Sum.inr_ne_inl
  · have e := Sum.inr.inj e
    have e1 : i = j := congrArg Prod.fst e
    have e2 := congrArg (fun q : I × Dl.{u} => (q.2 : Ordinal.{u})) e
    exact Prod.ext (congrArg some e1) (val_inj (norm_dec l) (norm_dec l') e2)

section Order
variable [LinearOrder I]

/-- The comparison of names. -/
def nlt (t t' : Nm I) : Bool :=
  Option.casesOn (motive := fun _ => Bool) t.1
    (Option.casesOn (motive := fun _ => Bool) t'.1 (ltL (norm t.2) (norm t'.2)) fun _ => true)
    fun i => Option.casesOn (motive := fun _ => Bool) t'.1 false
      fun j => decide (i < j) || (decide (i = j) && ltL (norm t.2) (norm t'.2))

theorem nlt_ev (t t' : Nm I) : nlt t t' = true ↔ ev h t < ev h t' := by
  rw [← ev_nf h t, ← ev_nf h t']
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t'
  · exact (ltL_iff (norm_dec l) (norm_dec l')).trans
      (Sum.Lex.inl_lt_inl_iff (α := Pt θ) (β := I ×ₗ Dl.{u}) (a := ⟨val (norm l), _⟩)
        (b := ⟨val (norm l'), _⟩)).symm
  · exact iff_of_true rfl (Sum.Lex.inl_lt_inr _ _)
  · exact iff_of_false (by simp [nlt]) Sum.Lex.not_inr_lt_inl
  · refine Iff.trans ?_ (Sum.Lex.inr_lt_inr_iff.trans Prod.Lex.toLex_lt_toLex).symm
    simp only [nlt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact or_congr Iff.rfl (and_congr Iff.rfl (ltL_iff (norm_dec l) (norm_dec l')))

/-- **The comparison is right in every iterate**, for every regular uncountable θ and every linear order of
the indices. -/
theorem nlt_iff (t t' : Nm I) : nlt t t' = true ↔ pt r h (ev h t) < pt r h (ev h t') :=
  (nlt_ev h t t').trans (pt_strict r h).lt_iff_lt.symm

/-- Equality of points is equality of normal forms. -/
theorem pt_eq_iff (t t' : Nm I) : pt r h (ev h t) = pt r h (ev h t') ↔ nf t = nf t' :=
  (pt_strict r h).injective.eq_iff.trans (ev_eq_iff h t t')

/-- **The points with a name are the points without parameters.** -/
theorem named_iff_free (p : (order r h).Iter I) : (∃ t, pt r h (ev h t) = p) ↔ Free r h p := by
  constructor
  · rintro ⟨⟨_ | i, l⟩, rfl⟩
    · exact (free_iff r h _).mpr (.inl ⟨⟨val l, dl_theta h ⟨_, val_dl l⟩⟩, val_dl l, rfl⟩)
    · exact (free_iff r h _).mpr (.inr ⟨i, ⟨val l, val_dl l⟩, rfl⟩)
  · intro f
    obtain ⟨q, rfl⟩ := pt_surjective r h p
    rcases (free_iff r h q).mp f with ⟨c, hc, rfl⟩ | ⟨i, δ, rfl⟩
    · obtain ⟨l, hl⟩ := exists_val _ hc
      exact ⟨(none, l), congrArg _ (congrArg Sum.inl (Subtype.ext hl))⟩
    · obtain ⟨l, hl⟩ := exists_val _ δ.2
      exact ⟨(some i, l), congrArg _ (congrArg (fun d => Sum.inr (i, d)) (Subtype.ext hl))⟩

end Order

/-- Renaming the seed. -/
def ren {J : Type w} (σ : I → J) (t : Nm I) : Nm J := (t.1.map σ, t.2)

theorem ev_ren {J : Type w} (σ : I → J) (t : Nm I) : ev h (ren σ t) = move σ (ev h t) := by
  obtain ⟨_ | i, l⟩ := t <;> rfl

/-- **Shifts of seeds act on names by renaming.** -/
theorem ext_ev {J : Type v} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) (t : Nm I) :
    (order r h).ext hσ (pt r h (ev h t)) = pt r h (ev h (ren σ t)) := by
  rw [ext_pt, ev_ren]

/-! ### The programs -/

theorem put_primrec : Primrec₂ put := by
  have hd : Primrec fun p : ℕ × List ℕ => p.2.head? := Primrec.list_head?.comp Primrec.snd
  have g : Primrec fun p : ℕ × List ℕ => p.2.head?.getD 0 := Primrec.option_getD.comp hd (Primrec.const 0)
  have c : PrimrecPred fun p : ℕ × List ℕ => p.1 < p.2.head?.getD 0 :=
    Primrec.nat_lt.comp Primrec.fst g
  exact Primrec.ite c Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)

theorem norm_primrec : Primrec norm :=
  Primrec.list_foldr (h := fun (_ : List ℕ) (p : ℕ × List ℕ) => put p.1 p.2) Primrec.id (Primrec.const [])
    (put_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem step_primrec : Primrec₂ step := by
  have a : Primrec fun q : ((List ℕ × Option Bool) × ℕ) × (ℕ × List ℕ) => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have b : Primrec fun q : ((List ℕ × Option Bool) × ℕ) × (ℕ × List ℕ) => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have t : Primrec fun q : ((List ℕ × Option Bool) × ℕ) × (ℕ × List ℕ) => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have o : Primrec fun q : (List ℕ × Option Bool) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have m : Primrec fun q : (List ℕ × Option Bool) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have cons : Primrec fun q : ((List ℕ × Option Bool) × ℕ) × (ℕ × List ℕ) =>
      if q.2.1 < q.1.2 then (q.2.2, some true) else if q.1.2 < q.2.1 then (q.2.2, some false)
        else (q.2.2, (none : Option Bool)) :=
    Primrec.ite (Primrec.nat_lt.comp a b) (Primrec.pair t (Primrec.const _))
      (Primrec.ite (Primrec.nat_lt.comp b a) (Primrec.pair t (Primrec.const _))
        (Primrec.pair t (Primrec.const _)))
  have new : Primrec fun q : (List ℕ × Option Bool) × ℕ =>
      List.casesOn (motive := fun _ => List ℕ × Option Bool) q.1.1 ([], some true)
        fun a t => if a < q.2 then (t, some true) else if q.2 < a then (t, some false) else (t, none) :=
    Primrec.list_casesOn m (Primrec.const _) cons.to₂
  have old : Primrec₂ fun (q : (List ℕ × Option Bool) × ℕ) (x : Bool) => (q.1.1, some x) :=
    Primrec.pair (m.comp Primrec.fst) (Primrec.option_some.comp Primrec.snd)
  exact Primrec.option_casesOn o new old

theorem ltL_primrec : Primrec₂ ltL := by
  have f : Primrec fun p : List ℕ × List ℕ => p.2.foldl step (p.1, none) :=
    Primrec.list_foldl (h := fun (_ : List ℕ × List ℕ) (q : (List ℕ × Option Bool) × ℕ) => step q.1 q.2)
      Primrec.snd (Primrec.pair Primrec.fst (Primrec.const none))
      (step_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.eq.comp (Primrec.snd.comp f) (Primrec.const (some true))).decide

section
variable [Primcodable I]

/-- **The normal form is primitive recursive.** -/
theorem nf_primrec : Primrec (nf : Nm I → Nm I) :=
  Primrec.pair Primrec.fst (norm_primrec.comp Primrec.snd)

variable [LinearOrder I]

/-- **The comparison is primitive recursive**, if the order of the indices is. For I = ℕ it is. -/
theorem nlt_primrec (hI : PrimrecRel fun i j : I => i < j) : Primrec₂ (nlt : Nm I → Nm I → Bool) := by
  have n1 : Primrec fun p : Nm I × Nm I => norm p.1.2 :=
    norm_primrec.comp (Primrec.snd.comp Primrec.fst)
  have n2 : Primrec fun p : Nm I × Nm I => norm p.2.2 :=
    norm_primrec.comp (Primrec.snd.comp Primrec.snd)
  have l : Primrec fun p : Nm I × Nm I => ltL (norm p.1.2) (norm p.2.2) := ltL_primrec.comp n1 n2
  have o1 : Primrec fun p : Nm I × Nm I => p.1.1 := Primrec.fst.comp Primrec.fst
  have o2 : Primrec fun p : Nm I × Nm I => p.2.1 := Primrec.fst.comp Primrec.snd
  refine Primrec.option_casesOn o1 ?_ ?_
  · exact Primrec.option_casesOn o2 l (Primrec.const true).to₂
  · refine Primrec.option_casesOn (o2.comp Primrec.fst) (Primrec.const false) ?_
    have i : Primrec fun q : ((Nm I × Nm I) × I) × I => q.1.2 := Primrec.snd.comp Primrec.fst
    exact Primrec.or.comp (hI.comp i Primrec.snd).decide
      (Primrec.and.comp (Primrec.eq.comp i Primrec.snd).decide (l.comp (Primrec.fst.comp Primrec.fst)))

end

/-- The comparison for indices in ℕ is a computable function. -/
theorem nlt_computable : Computable₂ (nlt : Nm ℕ → Nm ℕ → Bool) := (nlt_primrec Primrec.nat_lt).to_comp

theorem nf_computable : Computable (nf : Nm ℕ → Nm ℕ) := nf_primrec.to_comp

end LogicUnity.CrossRepo.MainMeasCalc

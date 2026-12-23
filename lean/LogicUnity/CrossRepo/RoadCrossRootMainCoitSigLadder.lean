import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigShort
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigDeriv
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoAttach

/-!
# An example where only the bounded version applies

`Lad θ m`, for m ≤ ω: the ordinals below θ followed by m further points, with the sets of the hierarchy `H θ`.
The set with the number θ + j consists of the nonzero multiples of ω^(j+1). `ladder` gives it functions over the
order structure on θ: functions that take finitely many of the new values, each on a set definable in the order.

`ladder_not_long`: for m = ω there is no structure `Long` with these sets, whatever functions are taken,
because "x is in all large sets" says that x is a multiple of ω^ω, and this is not definable in the order.
`ladder_type`, `ladder_initial`: the iterates along κ have the order type κ + m, and for m < m' one is a proper initial
part of the other; m' = ω is allowed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open MainCoit (Stage clubs)
open RnKunenCoiterationFodor (Pt)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

theorem lexl_lt {Ω J : Type v} [LinearOrder Ω] [LinearOrder J] {x y : Ω} :
    (Sum.inlₗ x : Ω ⊕ₗ J) < Sum.inlₗ y ↔ x < y := Sum.Lex.inl_lt_inl_iff

theorem lexr_lt {Ω J : Type v} [LinearOrder Ω] [LinearOrder J] {x y : J} :
    (Sum.inrₗ x : Ω ⊕ₗ J) < Sum.inrₗ y ↔ x < y := Sum.Lex.inr_lt_inr_iff

/-! ### Witnesses -/

section Witness
variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {m n k : ℕ}

/-- Existential statements over Ω + m have witnesses by functions, if M has definable choice. -/
theorem att_witness (ch : M.Choice) {R : Set (Fin (k+1) → Ω ⊕ₗ Pts.{u} m)} (hR : AttRel M m (k+1) R)
    {g : Fin k → (Fin n → Ω) → Ω ⊕ₗ Pts.{u} m} (hg : ∀ i, g i ∈ attFn M m n) :
    ∃ w ∈ attFn M m n, ∀ s a, (Fin.snoc (fun i => g i s) a : Fin (k+1) → Ω ⊕ₗ Pts.{u} m) ∈ R →
      (Fin.snoc (fun i => g i s) (w s) : Fin (k+1) → Ω ⊕ₗ Pts.{u} m) ∈ R := by
  classical
  obtain ⟨R', h', e⟩ := att_new hR hg
  obtain ⟨f, hf, c⟩ := ch h'
  let Q (s : Fin n → Ω) (i : Pts.{u} m) : Prop :=
    (Fin.snoc (fun i => g i s) (Sum.inrₗ i) : Fin (k+1) → Ω ⊕ₗ Pts.{u} m) ∈ R
  have hQ (i) : {s | Q s i} ∈ M.rel n := att_point ch hR hg i
  let w (s : Fin n → Ω) : Ω ⊕ₗ Pts.{u} m := if ∃ x, sn s x ∈ R' then Sum.inlₗ (f s) else
    if h : ∃ i, Q s i then Sum.inrₗ (wellFounded_lt.min {i | Q s i} h) else Sum.inlₗ (f s)
  refine ⟨w, ⟨fun i => ?_, f, hf, fun s x e => ?_⟩, fun s a ha => ?_⟩
  · convert M.inter (M.compl (Measured.rel_ex ch h')) (M.inter (hQ i)
      (M.rel_all (fun j : Pts.{u} m => {s | j < i → ¬ Q s j}) fun j => by
        by_cases l : j < i
        · simp only [l, true_implies]; exact M.compl (hQ j)
        · simp only [l, false_implies]; exact M.rel_const True)) using 1
    ext s
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
    by_cases h1 : ∃ x, sn s x ∈ R'
    · simp only [w, if_pos h1]
      exact iff_of_false (inl_ne_inr _ _) fun h => h.1 h1
    · by_cases h2 : ∃ i, Q s i
      · simp only [w, if_neg h1, dif_pos h2]
        constructor
        · intro e
          have e := inrL_inj e
          refine ⟨h1, ?_, fun j hj hj' => ?_⟩
          · have := wellFounded_lt.min_mem {i | Q s i} h2
            rwa [e] at this
          · have := wellFounded_lt.not_lt_min {i | Q s i} hj'
            rw [e] at this
            exact this hj
        · rintro ⟨-, h3, h4⟩
          congr 1
          refine le_antisymm (not_lt.mp (wellFounded_lt.not_lt_min {i | Q s i} h3)) (not_lt.mp fun l => ?_)
          exact h4 _ l (wellFounded_lt.min_mem {i | Q s i} h2)
      · simp only [w, if_neg h1, dif_neg h2]
        exact iff_of_false (inl_ne_inr _ _) fun h => h2 ⟨i, h.2.1⟩
  · by_cases h1 : ∃ x, sn s x ∈ R'
    · simp only [w, if_pos h1] at e; exact inlL_inj e
    · by_cases h2 : ∃ i, Q s i
      · simp only [w, if_neg h1, dif_pos h2] at e
        exact absurd e.symm (inl_ne_inr _ _)
      · simp only [w, if_neg h1, dif_neg h2] at e; exact inlL_inj e
  · by_cases h1 : ∃ x, sn s x ∈ R'
    · obtain ⟨x, hx⟩ := id h1
      simp only [w, if_pos h1]
      exact (e _ _).mp (c s x hx)
    · have h2 : ∃ i, Q s i := by
        rcases lex_cases a with ⟨x, rfl⟩ | ⟨i, rfl⟩
        · exact absurd ⟨x, (e _ _).mpr ha⟩ h1
        · exact ⟨i, ha⟩
      simp only [w, if_neg h1, dif_pos h2]
      exact wellFounded_lt.min_mem {i | Q s i} h2

theorem att_inter {R S : Set (Fin k → Ω ⊕ₗ Pts.{u} m)} (hR : AttRel M m k R) (hS : AttRel M m k S) :
    AttRel M m k (R ∩ S) := fun n g hg => M.inter (hR n g hg) (hS n g hg)

/-- More new points. -/
def upP {K : ℕ} (hK : m ≤ K) (z : Ω ⊕ₗ Pts.{u} m) : Ω ⊕ₗ Pts.{u} K :=
  Sum.elim (fun x => Sum.inlₗ x) (fun i : Pts.{u} m => Sum.inrₗ ⟨Fin.castLE hK i.down⟩) (ofLex z)

theorem att_up {K : ℕ} (hK : m ≤ K) {f : (Fin n → Ω) → Ω ⊕ₗ Pts.{u} m} (hf : f ∈ attFn M m n) :
    (fun s => upP hK (f s)) ∈ attFn M K n := by
  obtain ⟨h1, g, hg, h2⟩ := hf
  refine ⟨fun i => ?_, g, hg, fun s x e => ?_⟩
  · convert M.rel_some (fun j : Pts.{u} m => {_s : Fin n → Ω | (j.down : ℕ) = i.down} ∩ {s | f s = Sum.inrₗ j})
      (fun j => M.inter (M.rel_const _) (h1 j)) using 1
    ext s
    simp only [mem_setOf_eq, mem_inter_iff]
    rcases lex_cases (f s) with ⟨x, hx⟩ | ⟨j, hj⟩
    · rw [hx]
      exact iff_of_false (inl_ne_inr _ _) fun ⟨j, _, e⟩ => inl_ne_inr _ _ e
    · rw [hj]
      constructor
      · intro e
        have e : (⟨Fin.castLE hK j.down⟩ : Pts.{u} K) = i := inrL_inj e
        exact ⟨j, congrArg (fun z : Pts.{u} K => (z.down : ℕ)) e, rfl⟩
      · rintro ⟨j', e, e'⟩
        obtain rfl := inrL_inj e'
        change Sum.inrₗ _ = Sum.inrₗ i
        exact congrArg _ (ULift.ext _ _ (Fin.ext e))
  · rcases lex_cases (f s) with ⟨y, hy⟩ | ⟨j, hj⟩
    · simp only [hy] at e
      obtain rfl : y = x := inlL_inj e
      exact h2 s y hy
    · simp only [hj] at e
      exact absurd e.symm (inl_ne_inr _ _)

end Witness

/-! ### The orders -/

/-- m further points, m ≤ ω. -/
abbrev Pe (m : ℕ∞) : Type u := ULift.{u} {i : ℕ // (i : ℕ∞) < m}

/-- The ordinals below θ and m further points. -/
abbrev Lad (θ : Cardinal.{u}) (m : ℕ∞) : Type (u+1) := Pt θ ⊕ₗ Pe.{u+1} m

instance (m : ℕ∞) : WellFoundedLT (Pe.{v} m) := ⟨InvImage.wf (fun i : Pe.{v} m => i.down.1) wellFounded_lt⟩

instance (θ : Cardinal.{u}) (m : ℕ∞) : WellFoundedLT (Lad θ m) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩

section Orders
variable {θ : Cardinal.{u}} {m : ℕ∞} {k : ℕ}

/-- The ordinal of a point. -/
noncomputable def ord' (z : Lad θ m) : Ordinal.{u} := Sum.elim (fun x : Pt θ => x.1) (fun i : Pe m => θ.ord + i.down.1) (ofLex z)

/-- The ordinal of a point of θ + k, k finite. -/
noncomputable def ordF (z : Pt θ ⊕ₗ Pts.{u+1} k) : Ordinal.{u} :=
  Sum.elim (fun x : Pt θ => x.1) (fun i : Pts k => θ.ord + (i.down : ℕ)) (ofLex z)

/-- θ + k in θ + m. -/
def emb (hk : (k : ℕ∞) ≤ m) (z : Pt θ ⊕ₗ Pts.{u+1} k) : Lad θ m :=
  Sum.elim (fun x => Sum.inlₗ x)
    (fun i : Pts k => Sum.inrₗ ⟨⟨i.down, lt_of_lt_of_le (by exact_mod_cast i.down.2) hk⟩⟩) (ofLex z)

theorem ord_emb (hk : (k : ℕ∞) ≤ m) (z : Pt θ ⊕ₗ Pts.{u+1} k) : ord' (emb hk z) = ordF z := by
  rcases lex_cases z with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> rfl

theorem add_nat_lt {i j : ℕ} : θ.ord + (i : Ordinal.{u}) < θ.ord + j ↔ i < j := by
  rw [add_lt_add_iff_left]; exact_mod_cast Iff.rfl

theorem ord_strict : StrictMono (ord' (θ := θ) (m := m)) := by
  intro a b h
  rcases lex_cases a with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> rcases lex_cases b with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · have h' : x < y := lexl_lt.mp h
    exact h'
  · exact lt_of_lt_of_le x.2 le_self_add
  · exact absurd h Sum.Lex.not_inr_lt_inl
  · have h' : i < j := lexr_lt.mp h
    exact add_nat_lt.mpr h'

theorem ord_init (a : Lad θ m) (o : Ordinal.{u}) (h : o < ord' a) : ∃ a' : Lad θ m, o = ord' a' := by
  rcases lt_or_ge o θ.ord with l | l
  · exact ⟨Sum.inlₗ ⟨o, l⟩, rfl⟩
  · obtain ⟨c, rfl⟩ := le_iff_exists_add.mp l
    rcases lex_cases a with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · exact absurd (lt_of_le_of_lt l h) (not_lt.mpr x.2.le)
    · have h : θ.ord + c < θ.ord + i.down.1 := h
      have hc := (add_lt_add_iff_left _).mp h
      obtain ⟨n, rfl⟩ := lt_omega0.mp (hc.trans (natCast_lt_omega0 _))
      have hn : n < i.down.1 := by exact_mod_cast hc
      exact ⟨Sum.inrₗ ⟨⟨n, lt_trans (by exact_mod_cast hn) i.down.2⟩⟩, rfl⟩

theorem emb_lt (hk : (k : ℕ∞) ≤ m) {a b : Pt θ ⊕ₗ Pts.{u+1} k} : emb hk a < emb hk b ↔ a < b := by
  rcases lex_cases a with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> rcases lex_cases b with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · exact lexl_lt.trans inlL_lt.symm
  · exact iff_of_true (Sum.Lex.inl_lt_inr _ _) (Sum.Lex.inl_lt_inr _ _)
  · exact iff_of_false Sum.Lex.not_inr_lt_inl Sum.Lex.not_inr_lt_inl
  · exact lexr_lt.trans inrL_lt.symm

theorem emb_strict (hk : (k : ℕ∞) ≤ m) : StrictMono (emb (θ := θ) hk) := fun _ _ h => (emb_lt hk).mpr h

theorem emb_init (hk : (k : ℕ∞) ≤ m) (a : Pt θ ⊕ₗ Pts.{u+1} k) (b : Lad θ m) (h : b < emb hk a) :
    ∃ a', b = emb hk a' := by
  rcases lex_cases b with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨Sum.inlₗ y, rfl⟩
  · rcases lex_cases a with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · exact absurd h Sum.Lex.not_inr_lt_inl
    · have h' : j < (⟨⟨i.down, lt_of_lt_of_le (by exact_mod_cast i.down.2) hk⟩⟩ : Pe.{u+1} m) := lexr_lt.mp h
      have l : j.down.1 < (i.down : ℕ) := h'
      exact ⟨Sum.inrₗ ⟨⟨j.down.1, l.trans i.down.2⟩⟩, rfl⟩

theorem emb_up {K : ℕ} (hk : k ≤ K) (hK : (K : ℕ∞) ≤ m) (z : Pt θ ⊕ₗ Pts.{u+1} k) :
    emb hK (upP hk z) = emb (le_trans (by exact_mod_cast hk) hK) z := by
  rcases lex_cases z with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> rfl

end Orders

/-! ### The structure -/

section Ladder
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {m : ℕ∞} {k n : ℕ}

/-- The sets of the hierarchy. -/
def ladC (θ : Cardinal.{u}) (m : ℕ∞) (a b : Lad θ m) : Prop := ord' a ∈ H θ (ord' b)

theorem ord_bound (b : Lad θ m) : ∃ j : ℕ, ord' b < θ.ord + j := by
  rcases lex_cases b with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨0, lt_of_lt_of_le y.2 le_self_add⟩
  · exact ⟨j.down.1 + 1, add_nat_lt.mpr (Nat.lt_succ_self _)⟩

/-- The large sets are those with new numbers. -/
theorem lad_large (b : Lad θ m) : {x : Pt θ | ladC θ m (Sum.inlₗ x) b} ∈ (order r h).D ↔ ∃ j, b = Sum.inrₗ j := by
  obtain ⟨j, hj⟩ := ord_bound b
  refine (club_iff r h (H θ (ord' b))).trans ((H_large_iff r h hj).trans ?_)
  rcases lex_cases b with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · exact iff_of_false (not_le.mpr y.2) fun ⟨j, e⟩ => by
      exact Sum.inl_ne_inr (toLex.injective e)
  · exact iff_of_true le_self_add ⟨j, rfl⟩

/-- Membership in the finite parts. -/
def finC (θ : Cardinal.{u}) (k : ℕ) (a b : Pt θ ⊕ₗ Pts.{u+1} k) : Prop := ordF a ∈ H θ (ordF b)

def finP (b : Pt θ ⊕ₗ Pts.{u+1} k) : Prop := ∃ j, b = Sum.inrₗ j

theorem ordF_eq (z : Pt θ ⊕ₗ Pts.{u+1} k) : ordF z = ord' (emb (le_refl (k : ℕ∞)) z) := (ord_emb _ z).symm

theorem der_fin (j : ℕ) (a : Pt θ ⊕ₗ Pts.{u+1} k) : Der j a ↔ Der j (ordF a) := by
  rw [ordF_eq, der_initial (emb_strict (θ := θ) (le_refl (k : ℕ∞))) (emb_init _) j a]
  have e : StrictMono (fun z : Lad θ (k : ℕ∞) => ord' z) := ord_strict
  exact der_initial e ord_init j _

include r h in
theorem finC_iff (a b : Pt θ ⊕ₗ Pts.{u+1} k) :
    finC θ k a b ↔ a < b ∧ Der 1 a ∧ ∀ j : Pts k, b = Sum.inrₗ j → Der (j.down + 1) a := by
  have l : ordF a < ordF b ↔ a < b := by
    rw [ordF_eq, ordF_eq, ord_strict.lt_iff_lt, emb_lt]
  rcases lex_cases b with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · refine (H_low r h y.2.le _).trans ?_
    rw [← der_fin]
    refine and_congr l ⟨fun d => ⟨d, fun j e => absurd e (inl_ne_inr _ _)⟩, fun d => d.1⟩
  · refine (H_high r h j.down _).trans ?_
    rw [← der_fin]
    refine and_congr l ⟨fun d => ⟨?_, fun i e => inrL_inj e ▸ d⟩, fun d => d.2 j rfl⟩
    rw [der_fin] at d ⊢
    exact d.down (Nat.succ_le_succ (Nat.zero_le _))

theorem der_rel (j : ℕ) (i : Fin n) : AttRel (order r h) k n {v | Der j (v i)} := by
  have := att_formula (M := order r h) (m := k) (order_choice r h) (C := fun _ _ => False) (P := fun _ => False)
    (fun n g _ => (order r h).empty_mem n) (fun n g _ => (order r h).empty_mem n) n (derF j i)
  simpa only [sat_derF] using this

theorem finC_rel : AttRel (order r h) k 2 {v | finC θ k (v 0) (v 1)} := by
  intro n g hg
  convert (order r h).inter (att_lt (hg 0) (hg 1)) ((order r h).inter (der_rel r h (n := 2) 1 0 n g hg)
    ((order r h).rel_all (fun j : Pts k => {s | g 1 s = Sum.inrₗ j}ᶜ ∪ {s | Der (j.down + 1) (g 0 s)})
      fun j => (order r h).rel_union ((order r h).compl ((hg 1).1 j)) (der_rel r h (n := 2) (j.down + 1) 0 n g hg))) using 1
  ext s
  refine (finC_iff r h _ _).trans ?_
  simp only [mem_inter_iff, mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]

theorem finP_rel : AttRel (order r h) k 1 {v | finP (v 0)} := by
  intro n g hg
  exact (order r h).rel_some _ (hg 0).1

/-- The functions into θ + m: finitely many new values. -/
def ladFn (m : ℕ∞) (n : ℕ) : Set ((Fin n → Pt θ) → Lad θ m) :=
  {f | ∃ (k : ℕ) (hk : (k : ℕ∞) ≤ m), ∃ f' ∈ attFn (order r h) k n, f = fun s => emb hk (f' s)}

/-- Finitely many functions have values in one finite part. -/
theorem lad_common {l : ℕ} {g : Fin l → (Fin n → Pt θ) → Lad θ m} (hg : ∀ i, g i ∈ ladFn r h m n) :
    ∃ (k : ℕ) (hk : (k : ℕ∞) ≤ m) (g' : Fin l → (Fin n → Pt θ) → Pt θ ⊕ₗ Pts.{u+1} k),
      (∀ i, g' i ∈ attFn (order r h) k n) ∧ ∀ i, g i = fun s => emb hk (g' i s) := by
  choose K hK f hf e using hg
  have hk : ((Finset.univ.sup K : ℕ) : ℕ∞) ≤ m := by
    refine Finset.sup_induction (p := fun k : ℕ => (k : ℕ∞) ≤ m) (by simp) ?_ fun i _ => hK i
    intro a ha b hb
    rcases le_total a b with l | l
    · simpa [sup_eq_right.mpr l] using hb
    · simpa [sup_eq_left.mpr l] using ha
  have le (i) : K i ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ i)
  refine ⟨_, hk, fun i s => upP (le i) (f i s), fun i => att_up (le i) (hf i), fun i => ?_⟩
  rw [e i]; funext s; exact (emb_up _ _ _).symm

/-- **The structure θ + m.** -/
def ladder (m : ℕ∞) : Short (order r h) (Lad θ m) where
  inc := Sum.inlₗ
  inc_strict := Sum.Lex.inl_strictMono
  initial a x l := (lex_cases a).resolve_right fun ⟨_, e⟩ => Sum.Lex.not_inr_lt_inl (e ▸ l)
  fn := ladFn r h m
  comp := by
    rintro n l _ g ⟨k, hk, f', hf, rfl⟩ hg
    exact ⟨k, hk, _, att_comp hf hg, rfl⟩
  inc_fn hf := ⟨0, by simp, _, att_inl hf, rfl⟩
  back := by
    rintro n _ ⟨k, hk, f', hf, rfl⟩
    obtain ⟨g, hg, c⟩ := hf.2
    refine ⟨g, hg, fun s x e => c s x ?_⟩
    exact (emb_strict hk).injective (e.trans rfl)
  C := ladC θ m
  lt := by
    intro n f g hf hg
    obtain ⟨k, hk, F, hF, e⟩ := lad_common r h (g := ![f, g]) (by intro i; fin_cases i; exacts [hf, hg])
    have e0 : f = _ := e 0
    have e1 : g = _ := e 1
    rw [e0, e1]
    simp only [emb_lt]
    exact att_lt (hF 0) (hF 1)
  mem := by
    intro n f g hf hg
    obtain ⟨k, hk, F, hF, e⟩ := lad_common r h (g := ![f, g]) (by intro i; fin_cases i; exacts [hf, hg])
    have e0 : f = _ := e 0
    have e1 : g = _ := e 1
    rw [e0, e1]
    simp only [ladC, ord_emb]
    exact finC_rel r h n F hF
  witness := by
    intro n l φ hφ g hg j
    obtain ⟨k, hk, F, hF, e⟩ := lad_common r h hg
    have abs (v : Fin (l+1) → Pt θ ⊕ₗ Pts.{u+1} k) : Sat (finC θ k) finP φ v ↔
        Sat (ladC θ m) (fun b => {x : Pt θ | ladC θ m (Sum.inlₗ x) b} ∈ (order r h).D) φ (emb hk ∘ v) := by
      refine bdd_initial (emb_strict hk) (emb_init hk) (fun a b => ?_) (fun b => ?_) hφ v
      · simp only [finC, ladC, ord_emb]
      · rw [lad_large]
        rcases lex_cases b with ⟨y, rfl⟩ | ⟨i, rfl⟩
        · exact iff_of_false (fun ⟨j, e⟩ => inl_ne_inr _ _ e) fun ⟨j, e⟩ => Sum.inl_ne_inr (toLex.injective e)
        · exact iff_of_true ⟨i, rfl⟩ ⟨_, rfl⟩
    have R1 := att_formula (order_choice r h) (finC_rel r h (k := k)) (finP_rel r h) (l+1)
      (andF (ltF (Fin.last l) j.castSucc) φ)
    obtain ⟨w, hw, c⟩ := att_witness (order_choice r h) R1 hF
    refine ⟨fun s => emb hk (w s), ⟨k, hk, w, hw, rfl⟩, fun s a la sa => ?_⟩
    have ej : g j s = emb hk (F j s) := congrFun (e j) s
    have es : (fun i => g i s) = emb hk ∘ fun i => F i s := funext fun i => congrFun (e i) s
    rw [ej] at la ⊢
    obtain ⟨a, rfl⟩ := emb_init hk _ _ la
    rw [es, ← Fin.comp_snoc, ← abs] at sa
    have := c s a ((sat_andF _ _ _ _ _).mpr ⟨by
      simpa only [sat_lt, Fin.snoc_last, Fin.snoc_castSucc] using (emb_lt hk).mp la, sa⟩)
    obtain ⟨t1, t2⟩ := (sat_andF _ _ _ _ _).mp this
    rw [es, ← Fin.comp_snoc, ← abs]
    refine ⟨(emb_lt hk).mpr ?_, t2⟩
    simpa only [sat_lt, Fin.snoc_last, Fin.snoc_castSucc] using t1

theorem ladder_P (b : Lad θ m) : (ladder r h m).P b ↔ H θ (ord' b) ∈ clubs θ := club_iff r h (H θ (ord' b))

/-- The part below b as a set of ordinals. -/
noncomputable def ladBelow (b : Lad θ m) : Iio b ≃o Iio (ord' b) :=
  StrictMono.orderIsoOfSurjective (fun a => ⟨ord' a.1, ord_strict a.2⟩) (fun _ _ l => ord_strict l) fun o => by
    obtain ⟨a, ha⟩ := ord_init b o.1 o.2
    exact ⟨⟨a, ord_strict.lt_iff_lt.mp (ha ▸ o.2)⟩, Subtype.ext ha.symm⟩

/-- **It obeys the rule of limits.** -/
theorem ladder_obeys : Obeys (ladder r h m).C (ladder r h m).P derRule := by
  intro b a
  refine (hier_obeys derRule (clubs θ) (ord' b) (ord' a)).trans ?_
  have key (l : a < b) : SatBelow (ladder r h m).C (ladder r h m).P b derRule (fun _ => ⟨a, l⟩) ↔
      SatBelow (fun x y => x ∈ hier derRule (clubs θ) y) (fun x => hier derRule (clubs θ) x ∈ clubs θ) (ord' b)
        derRule fun _ => ⟨ord' a, ord_strict l⟩ :=
    sat_iso (A := Iio b) (B := Iio (ord' b)) (ladBelow b) (C := fun x y => (ladder r h m).C x.1 y.1)
      (P := fun x => (ladder r h m).P x.1) (C' := fun x y => x.1 ∈ hier derRule (clubs θ) y.1)
      (P' := fun x => hier derRule (clubs θ) x.1 ∈ clubs θ) (fun _ _ => Iff.rfl) (fun x => ladder_P r h x.1)
      1 derRule fun _ => ⟨a, l⟩
  exact ⟨fun ⟨l, s⟩ => ⟨ord_strict.lt_iff_lt.mp l, (key _).mpr s⟩, fun ⟨l, s⟩ => ⟨ord_strict l, (key l).mp s⟩⟩

/-- For m = ω the functions are bounded and the constants are among them. -/
theorem ladder_tight : (ladder r h ⊤).Tight := by
  constructor
  · intro c n
    rcases lex_cases c with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · refine (ladder r h ⊤).inc_fn (f := fun _ => x) ?_
      exact (order r h).comp (g := Fin.elim0) (order_constants r h x) fun k => k.elim0
    · exact ⟨j.down.1 + 1, le_top, _, att_inr (order_choice r h) ⟨⟨j.down.1, Nat.lt_succ_self _⟩⟩, rfl⟩
  · rintro n _ ⟨k, hk, f', hf, rfl⟩
    refine ⟨Sum.inrₗ ⟨⟨k, ENat.coe_lt_top k⟩⟩, fun s => ?_⟩
    change emb hk (f' s) < _
    rcases lex_cases (f' s) with ⟨x, hx⟩ | ⟨i, hi⟩
    · rw [hx]; exact Sum.Lex.inl_lt_inr _ _
    · rw [hi]; exact lexr_lt.mpr i.down.2

/-! ### The full version does not apply -/

/-- The multiples of ω^ω are not definable in the order. -/
theorem omega_not_rel : {s : Fin 1 → Pt θ | ∀ k, W k ∣ (s 0 : Ordinal.{u})} ∉ (order r h).rel 1 := by
  rintro ⟨k, A, hR⟩
  obtain ⟨x, hx⟩ := order_common r h _ fun l => most r h l A (Fin.elim0 : Fin 0 → Pt θ)
  have hx := mem_iInter.mp hx
  have lx : (x : Ordinal.{u}) + W k < θ.ord := isPrincipal_add_ord h.le x.2 (W_lt h k)
  let x' : Pt θ := ⟨_, lx⟩
  have near : Near k A (sn Fin.elim0 x) (sn Fin.elim0 x') :=
    (Near.refl k A (Fin.elim0 : Fin 0 → Pt θ)).snoc fun i => generic (hx k).1
      ((hx k).1.add (dvd_refl _)) (hx k).2 (fun i => ((hx k).2 i).trans_le le_self_add) i
  have s0 (y : Pt θ) : (sn Fin.elim0 y : Fin 1 → Pt θ) 0 = y := by
    change (Fin.snoc (α := fun _ => Pt θ) Fin.elim0 y : Fin 1 → Pt θ) (Fin.last 0) = y
    exact Fin.snoc_last (α := fun _ => Pt θ) _ _
  have m1 := hR _ _ near (by simp only [mem_setOf_eq, s0]; exact fun l => (hx l).1)
  simp only [mem_setOf_eq, s0] at m1
  obtain ⟨c, hc⟩ := m1 (k+1)
  obtain ⟨d, hd⟩ := (hx (k+1)).1
  have hc : (x : Ordinal.{u}) + W k = W (k+1) * c := hc
  have l1 : W (k+1) * d < W (k+1) * c := by
    rw [← hc, ← hd]; exact lt_add_of_pos_right _ (W_pos k)
  have l2 := Order.succ_le_of_lt ((mul_lt_mul_iff_right₀ (W_pos (k+1))).mp l1)
  have l3 : W (k+1) * d + W (k+1) ≤ W (k+1) * d + W k := by
    rw [← mul_succ, ← hd, hc]; exact mul_le_mul_right l2 _
  have l4 := (add_le_add_iff_left _).mp l3
  have : W.{u} k < W (k+1) := by
    rw [W_succ]; exact lt_mul_of_one_lt_right (W_pos k) one_lt_omega0
  exact absurd l4 (not_le.mpr this)

/-- **The full version does not apply.** There is no structure `Long` over the order structure with these sets,
with any choice of functions. -/
theorem ladder_not_long : ¬ ∃ L : Long (order r h) (Lad θ ⊤), L.inc = Sum.inlₗ ∧ L.C = ladC θ ⊤ := by
  rintro ⟨L, e, c⟩
  have d := L.define (n := 1) (k := 1) (.all (.imp (bigF (Fin.last 1)) (memF (0 : Fin 1).castSucc (Fin.last 1))))
    (g := fun _ s => L.inc (s 0)) fun _ => L.inc_fn ((order r h).coord 0)
  have pos : {s : Fin 1 → Pt θ | ∃ y, y < s 0} ∈ (order r h).rel 1 := by
    have := der_rel r h (k := 0) 0 (0 : Fin 1) 1 (fun _ s => Sum.inlₗ (s 0)) fun _ => att_inl ((order r h).coord 0)
    convert this using 1
    ext s
    have : Der 0 (s 0) ↔ Der 0 (Sum.inlₗ (s 0) : Pt θ ⊕ₗ Pts.{u+1} 0) :=
      der_initial (e := fun x : Pt θ => (Sum.inlₗ x : Pt θ ⊕ₗ Pts.{u+1} 0)) Sum.Lex.inl_strictMono
        (fun a b l => (lex_cases b).resolve_right fun ⟨_, e⟩ => Sum.Lex.not_inr_lt_inl (e ▸ l)) 0 _
    exact this
  refine omega_not_rel r h ?_
  convert (order r h).rel_union d ((order r h).compl pos) using 1
  ext s
  have large (b) : {x | L.C (L.inc x) b} ∈ (order r h).D ↔ ∃ j, b = Sum.inrₗ j := by rw [e, c]; exact lad_large r h b
  simp only [mem_setOf_eq, mem_union, mem_compl_iff, sat_all, sat_imp, sat_big, sat_mem, Fin.snoc_last,
    Fin.snoc_castSucc, large]
  rw [e, c]
  have dz : (∃ y, y < s 0) ↔ (s 0 : Ordinal.{u}) ≠ 0 := by
    constructor
    · rintro ⟨y, hy⟩ z
      have hy : (y : Ordinal.{u}) < s 0 := hy
      rw [z] at hy; exact not_lt_zero hy
    · intro z
      have p : (0 : Ordinal.{u}) < s 0 := pos_iff_ne_zero.mpr z
      exact ⟨⟨0, show (0 : Ordinal.{u}) < θ.ord from p.trans (s 0).2⟩, p⟩
  have hi (j : Pe.{u+1} ⊤) : ladC θ ⊤ (Sum.inlₗ (s 0)) (Sum.inrₗ j) ↔ Der (j.down.1 + 1) (s 0 : Ordinal.{u}) :=
    (H_high r h j.down.1 _).trans (and_iff_right (lt_of_lt_of_le (s 0).2 le_self_add))
  rw [dz]
  constructor
  · intro a
    by_cases z : (s 0 : Ordinal.{u}) = 0
    · exact .inr (not_not.mpr z)
    · left
      rintro _ ⟨j, rfl⟩
      exact (hi j).mpr ((der_iff _ _).mpr ⟨z, a _⟩)
  · rintro (a | z) l
    · have := (hi ⟨⟨l, ENat.coe_lt_top l⟩⟩).mp (a _ ⟨_, rfl⟩)
      exact (W_dvd (Nat.le_succ l)).trans ((der_iff _ _).mp this).2
    · rw [not_not.mp z]; exact dvd_zero _

/-! ### The iterates -/

section Iterates
variable {I : Type (u+1)} [LinearOrder I]

theorem lad_const (j : Pe.{u+1} m) (n : ℕ) : (fun _ => Sum.inrₗ j) ∈ (ladder r h m).fn n :=
  ⟨j.down.1 + 1, Order.add_one_le_of_lt j.down.2, _,
    att_inr (order_choice r h) ⟨⟨j.down.1, Nat.lt_succ_self _⟩⟩, rfl⟩

theorem lad_names (j : Pe.{u+1} m) : (fun _ => Sum.inrₗ j) ∈ (ladder r h m).names I :=
  ⟨0, _, Fin.elim0, lad_const r h j 0, rfl⟩

/-- The iterate of θ + m is the iterate of θ, followed by m points. -/
noncomputable def ladIso : (order r h).Iter I ⊕ₗ Pe.{u+1} m ≃o (ladder r h m).Iter I := by
  let L := ladder r h m
  let e (z : (order r h).Iter I ⊕ₗ Pe.{u+1} m) : L.Iter I :=
    Sum.elim L.inc' (fun j => L.el _ (lad_names r h j)) (ofLex z)
  refine StrictMono.orderIsoOfSurjective e ?_ ?_
  · intro a b l
    rcases lex_cases a with ⟨p, rfl⟩ | ⟨i, rfl⟩ <;> rcases lex_cases b with ⟨q, rfl⟩ | ⟨j, rfl⟩
    · exact L.inc'_strict (lexl_lt.mp l)
    · exact (L.el_lt (hf := L.inc_names ((order r h).nm_mem p)) (hg := lad_names r h j)).mpr
        (ae_of_forall _ fun s => Sum.Lex.inl_lt_inr _ _)
    · exact absurd l Sum.Lex.not_inr_lt_inl
    · exact (L.el_lt (hf := lad_names r h i) (hg := lad_names r h j)).mpr
        (ae_of_forall _ fun s => lexr_lt.mpr (lexr_lt.mp l))
  · intro q
    by_cases ex : ∃ j, (order r h).ae {s : I → Pt θ | L.nm q s = Sum.inrₗ j}
    · obtain ⟨j, hj⟩ := ex
      refine ⟨Sum.inrₗ j, ?_⟩
      change L.el _ (lad_names r h j) = q
      rw [← L.el_nm q]
      exact L.el_eq.mpr (AE.mono hj fun s m => Eq.symm m)
    · push Not at ex
      obtain ⟨n, f, a, ⟨k, hk, f', hf, rfl⟩, e⟩ := L.nm_mem q
      have all : (order r h).ae {s : I → Pt θ | ∀ i : Pts.{u+1} k, ¬ f' (s ∘ a) = Sum.inrₗ i} := by
        rw [← Measured.mem_prod]
        refine Filter.eventually_all.mpr fun i => ?_
        have t : (order r h).Tame {s : I → Pt θ | f' (s ∘ a) = Sum.inrₗ i} := ⟨n, _, a, hf.1 i, rfl⟩
        refine ((order r h).ae_compl t).mpr fun m => ?_
        refine ex ⟨⟨i.down, lt_of_lt_of_le (by exact_mod_cast i.down.2) hk⟩⟩ (AE.mono m fun s m => ?_)
        have m : f' (s ∘ a) = Sum.inrₗ i := m
        change L.nm q s = _
        rw [e]; change emb hk (f' (s ∘ a)) = _
        rw [m]; rfl
      obtain ⟨p, hp⟩ := L.inc'_range (q := q) (AE.mono all fun s m => by
        obtain ⟨y, hy⟩ := (lex_cases (f' (s ∘ a))).resolve_right fun ⟨i, e⟩ => m i e
        refine ⟨y, ?_⟩
        rw [e]; change emb hk (f' (s ∘ a)) = _
        rw [hy]; rfl)
      exact ⟨Sum.inlₗ p, hp.symm⟩

instance [WellFoundedLT I] : WellFoundedLT ((ladder r h m).Iter I) := (ladder r h m).wellFounded (order_common r h)

end Iterates

/-- **The order type of the iterate along κ is κ + m.** -/
theorem ladder_type {κ : Cardinal.{u+1}} (hκ : ℵ₀ < κ) (f : (order r h).size < κ) :
    typeLT ((ladder r h m).Iter (Stage κ)) = κ.ord + typeLT (Pe.{u+1} m) := by
  have w : WellFoundedLT ((order r h).Iter (Stage κ) ⊕ₗ Pe.{u+1} m) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  have e := (order r h).height_eq hκ f
  rw [← (ladIso r h (m := m) (I := Stage κ)).toRelIsoLT.ordinalType_congr]
  change Ordinal.type (Sum.Lex ((· < ·) : (order r h).Iter (Stage κ) → (order r h).Iter (Stage κ) → Prop)
    ((· < ·) : Pe.{u+1} m → Pe.{u+1} m → Prop)) = _
  rw [Ordinal.type_sum_lex]
  congr 1

theorem pe_lt {m m' : ℕ∞} (l : m < m') : typeLT (Pe.{v} m) < typeLT (Pe.{v} m') := by
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt l)
  refine PrincipalSeg.ordinal_type_lt ⟨⟨⟨fun i => ⟨⟨i.down.1, i.down.2.trans l⟩⟩, ?_⟩, Iff.rfl⟩, ⟨⟨n, l⟩⟩, ?_⟩
  · intro i j e
    exact ULift.ext _ _ (Subtype.ext (congrArg (fun z : Pe.{v} m' => z.down.1) e))
  · intro j
    constructor
    · rintro ⟨i, rfl⟩
      have := i.down.2
      exact (by exact_mod_cast this : i.down.1 < n)
    · intro hj
      have hj : j.down.1 < n := hj
      exact ⟨⟨⟨j.down.1, by exact_mod_cast hj⟩⟩, ULift.ext _ _ (Subtype.ext rfl)⟩

/-- **The bounded theorem applies, and the initial part is proper**, also for m' = ω, where the full version
does not apply. -/
theorem ladder_initial {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {κ : Cardinal.{u+1}}
    (rκ : κ.IsRegular) (hκ : ℵ₀ < κ) (f : (order r h).size < κ) (g : (order r' h').size < κ) {m m' : ℕ∞}
    (l : m < m') :
    ∃ e : InitialSeg ((· < ·) : (ladder r h m).Iter (Stage κ) → (ladder r h m).Iter (Stage κ) → Prop)
        ((· < ·) : (ladder r' h' m').Iter (Stage κ) → (ladder r' h' m').Iter (Stage κ) → Prop),
      ¬ Function.Surjective e ∧
      (∀ p q, (ladder r h m).C' p q ↔ (ladder r' h' m').C' (e p) (e q)) ∧
      ∀ q, (ladder r h m).P' q ↔ (ladder r' h' m').P' (e q) := by
  have t1 := ladder_type r h (m := m) hκ f
  have t2 := ladder_type r' h' (m := m') hκ g
  have lt : κ.ord + typeLT (Pe.{u+1} m) < κ.ord + typeLT (Pe.{u+1} m') := (add_lt_add_iff_left _).mpr (pe_lt l)
  obtain ⟨e, pl, c, p⟩ := (ladder r h m).initial_part (ladder r' h' m') rκ hκ f g (ladder_obeys r h)
    (ladder_obeys r' h') (by rw [t1, t2]; exact lt.le)
  refine ⟨e, fun s => ?_, c, p⟩
  obtain ⟨q, hq⟩ := place_onto (A := (ladder r' h' m').Iter (Stage κ)) (o := κ.ord + typeLT (Pe.{u+1} m))
    (by rw [t2]; exact lt)
  obtain ⟨x, rfl⟩ := s q
  rw [pl] at hq
  have : place x < typeLT ((ladder r h m).Iter (Stage κ)) := typein_lt_type _ _
  rw [hq, t1] at this
  exact lt_irrefl _ this

end Ladder
end LogicUnity.CrossRepo.MainCoitPart

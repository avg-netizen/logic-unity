import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpMin
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpPow

/-!
# Tables for patterns with the maps x ↦ x·ω^(ω^j)

A table gives names to n points (`MeasPatPt`). `tab_mul`: the fact x a·ω^(ω^j) = x b in terms of the table: only the first row that a uses
and the rows that b uses count. `thin_head`: the thinning of `MeasPatTab` keeps the first row of every point.
`same_map`: if the exponents of the rows that are kept are replaced so that order, kinds and the relations between exponents
stay, then all facts stay.

`Alk S x y`: the tuples x and y have the same facts, where of the maps only those with j in S are looked at.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec val_norm val_inj Nm nf nf_idem nlt ren ltL_iff)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Thinning keeps the first rows -/

section
variable {ε : Type v} {n : ℕ}

/-- The first row that a uses. -/
def hd (T : List (ε × (Fin n → ℕ))) (a : Fin n) : Option (ε × (Fin n → ℕ)) := T.find? fun x => decide (x.2 a ≠ 0)

theorem thin_gen : ∀ (T : List (ε × (Fin n → ℕ))) (q : Pl n → ℕ), (∀ p, q p ≤ 2) →
    ∃ T' : List (ε × (Fin n → ℕ)), T'.Sublist T ∧ (∀ p, run p (q p) T' = run p (q p) T) ∧
      T'.length + ∑ p, q p ≤ ∑ p, run p (q p) T ∧ ∀ a, q (.inr (.inr a)) = 0 → hd T' a = hd T a
  | [], q, _ => ⟨[], List.Sublist.refl _, fun _ => rfl, by simp, fun _ _ => rfl⟩
  | r :: T, q, h => by
    obtain ⟨T', h1, h2, h3, h4⟩ := thin_gen T (fun p => stp p (q p) r.2) fun p => stp_le p _ _ (h p)
    have st (a : Fin n) (z : q (.inr (.inr a)) = 0) (z' : r.2 a = 0) : stp (.inr (.inr a)) (q (.inr (.inr a))) r.2 = 0 := by
      simp only [stp, z, z']; rfl
    by_cases e : ∀ p, stp p (q p) r.2 = q p
    · refine ⟨T', h1.cons r, fun p => ?_, ?_, fun a z => ?_⟩
      · have := h2 p; simp only [e] at this; rw [run_cons, e, this]
      · simp only [run_cons, e] at h3 ⊢; exact h3
      · have za : r.2 a = 0 := by
          have := e (.inr (.inr a))
          rw [z] at this
          simp only [stp] at this
          omega
        rw [h4 a (st a z za)]
        simp [hd, za]
    · push Not at e
      obtain ⟨p₀, hp⟩ := e
      refine ⟨r :: T', h1.cons_cons r, fun p => h2 p, ?_, fun a z => ?_⟩
      · have : ∑ p, q p < ∑ p, stp p (q p) r.2 := Finset.sum_lt_sum (fun p _ => le_stp p _ _ (h p))
          ⟨p₀, Finset.mem_univ _, lt_of_le_of_ne (le_stp p₀ _ _ (h p₀)) (Ne.symm hp)⟩
        simp only [run_cons, List.length_cons] at h3 ⊢
        omega
      · by_cases za : r.2 a = 0
        · have := h4 a (st a z za)
          simpa [hd, za] using this
        · simp [hd, za]

theorem thin_head (T : List (ε × (Fin n → ℕ))) : ∃ T' : List (ε × (Fin n → ℕ)), T'.Sublist T ∧
    (∀ p, run p 0 T' = run p 0 T) ∧ T'.length ≤ rb n ∧ ∀ a, hd T' a = hd T a := by
  obtain ⟨T', h1, h2, h3, h4⟩ := thin_gen T (fun _ => 0) fun _ => by omega
  refine ⟨T', h1, h2, ?_, fun a => h4 a rfl⟩
  have : ∑ p : Pl n, run p 0 T ≤ ∑ _p : Pl n, 2 := Finset.sum_le_sum fun p _ => run_le p T 0 (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, _root_.smul_eq_mul] at this
  simp only [rb]
  omega

end

/-! ### Exponents -/

section
variable {I : Type v} [LinearOrder I]

/-- The exponent of the product. -/
def mj (j : ℕ) (t : Nm I) : Nm I := nf (t.1, t.2 ++ [j])

theorem norm_eq {l l' : List ℕ} : norm l = norm l' ↔ val.{0} l = val l' := by
  constructor
  · intro e; rw [← val_norm l, e, val_norm]
  · intro e; exact val_inj (norm_dec l) (norm_dec l') (by rw [val_norm, val_norm]; exact e)

theorem mj_iff {j : ℕ} {t t' : Nm I} (n' : nf t' = t') : t' = mj j t ↔ t'.1 = t.1 ∧ val.{0} t.2 + W j = val t'.2 := by
  have e2 : norm t'.2 = t'.2 := congrArg Prod.snd n'
  have ap : val.{0} (t.2 ++ [j]) = val t.2 + W j := by rw [val_append, val, val, add_zero]
  constructor
  · intro e
    refine ⟨(congrArg Prod.fst e : t'.1 = (mj j t).1), ?_⟩
    have : t'.2 = norm (t.2 ++ [j]) := congrArg Prod.snd e
    rw [this, val_norm, ap]
  · rintro ⟨h1, h2⟩
    refine Prod.ext h1 ?_
    change t'.2 = norm (t.2 ++ [j])
    rw [← e2, norm_eq, ap, h2]

/-- The order of exponents: first the seeds, then the values. -/
theorem nlt_iff (t t' : Nm I) : nlt t t' = true ↔ (match t.1, t'.1 with
    | none, none => val.{0} t.2 < val t'.2
    | none, some _ => True
    | some _, none => False
    | some i, some i' => i < i' ∨ (i = i' ∧ val.{0} t.2 < val t'.2)) := by
  have key (l l' : List ℕ) : MainMeasCalc.ltL (norm l) (norm l') = true ↔ val.{0} l < val l' := by
    rw [ltL_iff (norm_dec l) (norm_dec l'), val_norm, val_norm]
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | i', l'⟩ := t'
  · exact key l l'
  · exact iff_of_true rfl trivial
  · exact iff_of_false (by simp [nlt]) id
  · simp only [nlt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, key]

end

/-! ### Facts of a table -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

theorem tab_term {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a : Fin n) {e : Nm I} (he : nf e = e) :
    ptT r h T a = pt r h [e] ↔ run (.inr (.inr a)) 0 T = 1 ∧ ∀ x ∈ T, x.2 a ≠ 0 → x.1 = e := by
  let F := suppT T ∪ supp [e]
  obtain ⟨s, g⟩ := fine_nonempty r h F
  have sub : suppT T ⊆ F := Finset.subset_union_left
  have ho : ∀ t ∈ [e], Over F t := fun t ht i hi => Finset.mem_union_right _ (over_supp _ ht i hi)
  obtain ⟨s0, s1, s2⟩ := size_run (φ := ex s) a (t.dec h sub g)
  have e1 : ev s [e] = ω ^ ex s e := by rw [ev_sm h g ho]; exact add_zero _
  rw [ptT, eq_at r h g (over_nmT sub a) ho, ev_nmT h sub g, e1]
  have le := run_le (.inr (.inr a)) T 0 (by omega)
  constructor
  · intro e'
    have h1 : run (.inr (.inr a)) 0 T = 1 := by
      have n0 : run (.inr (.inr a)) 0 T ≠ 0 := fun z => (pw_pos _).ne' (e'.symm.trans (s0.mp z))
      have n2 : run (.inr (.inr a)) 0 T ≠ 2 := fun z => s2 z _ e'
      omega
    obtain ⟨x, hx, -, un, vx⟩ := s1 h1
    refine ⟨h1, fun y hy h2 => ?_⟩
    rw [un y hy h2]
    have := (opow_right_inj one_lt_omega0).mp (vx.symm.trans e')
    have := ex_inj h g (over_T sub hx) (ho _ List.mem_cons_self) (by rw [t.1 x hx, he]; exact this)
    rwa [t.1 x hx, he] at this
  · rintro ⟨h1, H⟩
    obtain ⟨x, hx, h2, -, vx⟩ := s1 h1
    rw [vx, H x hx h2]

theorem tab_ind {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a : Fin n) : Ind r h (ptT r h T a) ↔ run (.inr (.inr a)) 0 T = 1 := by
  constructor
  · intro i
    obtain ⟨e, he⟩ := (ind_iff r h _).mp i
    have : pt r h [e] = pt r h [nf e] := by rw [pt_eq_iff]; simp [nrm, nf_idem]
    rw [this] at he
    exact ((tab_term r h t a (nf_idem e)).mp he).1
  · intro h1
    obtain ⟨s, g⟩ := fine_nonempty r h (suppT T)
    obtain ⟨x, hx, -, un, -⟩ := (size_run (φ := ex s) a (t.dec h (Finset.Subset.refl _) g)).2.1 h1
    rw [(tab_term r h t a (t.1 x hx)).mpr ⟨h1, fun y hy h2 => by rw [un y hy h2]⟩]
    exact ind_pt r h _

theorem hd_none {ε : Type w} {T : List (ε × (Fin n → ℕ))} {a : Fin n} (e : hd T a = none) : ∀ x ∈ T, x.2 a = 0 := fun x hx => by
  have := List.find?_eq_none.mp e x hx
  simpa using this

theorem hd_some {ε : Type w} {T : List (ε × (Fin n → ℕ))} {a : Fin n} {x : ε × (Fin n → ℕ)} (e : hd T a = some x) : x ∈ T ∧ x.2 a ≠ 0 :=
  ⟨List.mem_of_find?_eq_some e, by have := List.find?_some e; simpa using this⟩

theorem nmT_down : ∀ {T : List (Nm I × (Fin n → ℕ))}, Tab T → ∀ a, Down nlt (nmT T a)
  | [], _, _ => List.Pairwise.nil
  | x :: T, t, a => by
    have p := List.pairwise_cons.mp t.2
    have t' : Tab T := ⟨fun y hy => t.1 y (List.mem_cons_of_mem _ hy), p.2⟩
    have e : nmT (x :: T) a = List.replicate (x.2 a) x.1 ++ nmT T a := List.flatMap_cons
    have irr (t : Nm I) : nlt t t = false := by
      rw [← Bool.not_eq_true, nlt_iff]
      obtain ⟨_ | i, l⟩ := t <;> simp
    rw [e]
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr (irr _)), nmT_down t' a, fun c hc d hd => ?_⟩
    rw [List.eq_of_mem_replicate hc]
    obtain ⟨y, hy, rfl, -⟩ := mem_nmT hd
    have l := p.1 y hy
    rw [← Bool.not_eq_true]
    intro l'
    obtain ⟨s, g⟩ := fine_nonempty (I := I) isRegular_aleph_one.{0} aleph0_lt_aleph_one (supp [x.1, y.1])
    have R := ex_right aleph0_lt_aleph_one g
    have o1 : Over (supp [x.1, y.1]) x.1 := over_supp _ (by simp)
    have o2 : Over (supp [x.1, y.1]) y.1 := over_supp _ (by simp)
    exact lt_asymm ((R _ _ o2 o1).mp l) ((R _ _ o1 o2).mp l')

/-- The first row gives the first term. -/
theorem nmT_head {a : Fin n} {x : Nm I × (Fin n → ℕ)} : ∀ {T : List (Nm I × (Fin n → ℕ))}, hd T a = some x → ∃ N, nmT T a = x.1 :: N
  | [], e => absurd e (by simp [hd])
  | y :: T, e => by
    have c : nmT (y :: T) a = List.replicate (y.2 a) y.1 ++ nmT T a := List.flatMap_cons
    by_cases z : y.2 a = 0
    · obtain ⟨N, eN⟩ := nmT_head (T := T) (a := a) (x := x) (by simpa [hd, z] using e)
      exact ⟨N, by rw [c, z, eN]; rfl⟩
    · have : y = x := by simpa [hd, z] using e
      subst this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero z
      exact ⟨List.replicate k y.1 ++ nmT T a, by rw [c, hk, List.replicate_succ, List.cons_append]⟩

theorem nmT_nil {T : List (Nm I × (Fin n → ℕ))} {a : Fin n} (e : hd T a = none) : nmT T a = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_
  obtain ⟨x, hx, -, z⟩ := mem_nmT ht
  exact z (hd_none e x hx)

/-- **The product in terms of the table.** -/
theorem tab_mul {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (j : ℕ) (a b : Fin n) :
    imul r h j (ptT r h T a) = ptT r h T b ↔ (hd T a = none ∧ run (.inr (.inr b)) 0 T = 0) ∨
      ∃ x, hd T a = some x ∧ run (.inr (.inr b)) 0 T = 1 ∧ ∀ y ∈ T, y.2 b ≠ 0 → y.1 = mj j x.1 := by
  cases e : hd T a with
  | none =>
    rw [ptT, nmT_nil e, mul_zero', eq_comm, tab_zero r h t]
    simp
  | some x =>
    obtain ⟨N, eN⟩ := nmT_head e
    have d := nmT_down t a
    rw [eN] at d
    have : pt r h [((x.1.1, x.1.2 ++ [j]) : Nm I)] = pt r h [mj j x.1] := by rw [pt_eq_iff]; simp [nrm, mj, nf_idem]
    rw [ptT, eN, imul_head r h j x.1.1 x.1.2 N d, this, eq_comm, tab_term r h t b (e := mj j x.1) (nf_idem _)]
    simp

end

/-! ### The same facts -/

/-- Only maps with j in S occur in the fact. -/
def Fx.In {n : ℕ} (S : ℕ → Prop) : Fx n → Prop
  | .mul j _ _ => S j
  | _ => True

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {n : ℕ}

/-- The tuples have the same facts, for the maps with j in S. -/
def Alk (S : ℕ → Prop) (x : Fin n → (plus r h).Iter I) (y : Fin n → (plus r' h').Iter J) : Prop :=
  ∀ f : Fx n, f.In S → (fholds r h x f ↔ fholds r' h' y f)

/-- **Rows may be dropped and exponents replaced.** T2 is a thinned table; the exponents are replaced by g, the entries by f. -/
theorem same_map {S : ℕ → Prop} {T T2 : List (Nm I × (Fin n → ℕ))} (t : Tab T) (sub : T2.Sublist T)
    (run2 : ∀ p, run p 0 T2 = run p 0 T) (hd2 : ∀ a, hd T2 a = hd T a) (g : Nm I → Nm J) (f : (Fin n → ℕ) → Fin n → ℕ)
    (hf : ∀ v, Alike (ext0 (f v)) (ext0 v)) (g1 : ∀ x ∈ T2, nf (g x.1) = g x.1) (g2 : ∀ x ∈ T2, kind (g x.1) = kind x.1)
    (g3 : ∀ x ∈ T2, ∀ y ∈ T2, nlt x.1 y.1 = true → nlt (g x.1) (g y.1) = true)
    (g4 : ∀ x ∈ T2, ∀ y ∈ T2, ∀ j, S j → (y.1 = mj j x.1 ↔ g y.1 = mj j (g x.1))) :
    Tab (T2.map fun x => (g x.1, f x.2)) ∧ Alk r h r' h' S (ptT r h T) (ptT r' h' (T2.map fun x => (g x.1, f x.2))) := by
  set T' := T2.map fun x => (g x.1, f x.2) with hT'
  have z (v : Fin n → ℕ) (a : Fin n) : f v a = 0 ↔ v a = 0 := by simpa [ext0] using ((hf v) (some (some a)) none none).2
  have t' : Tab T' := by
    refine ⟨fun y hy => ?_, List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy l => g3 y hy x hx l) (t.2.sublist sub))⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact g1 x hx
  have run' (p) : run p 0 T' = run p 0 T := by
    rw [← run2 p]
    refine run_forall₂ p ?_ 0
    rw [hT', List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr fun x _ => hf x.2
  have hd' (a) : hd T' a = (hd T a).map fun x => (g x.1, f x.2) := by
    rw [← hd2 a, hd, hT', List.find?_map, hd]
    congr 1
    refine congrArg (fun p => List.find? p T2) (funext fun x => ?_)
    simp only [Function.comp, ne_eq, z]
  obtain ⟨s, gs⟩ := fine_nonempty r h (suppT T)
  have uniq {a : Fin n} (h1 : run (.inr (.inr a)) 0 T = 1) : ∃ x ∈ T2, x.2 a ≠ 0 ∧ ∀ y ∈ T, y.2 a ≠ 0 → y = x := by
    have dT := t.dec h (Finset.Subset.refl _) gs
    obtain ⟨x, hx, h2, -, -⟩ := (size_run (φ := ex s) a (List.Pairwise.sublist sub dT)).2.1 ((run2 _).trans h1)
    obtain ⟨x0, -, -, un, -⟩ := (size_run (φ := ex s) a dT).2.1 h1
    exact ⟨x, hx, h2, fun y hy h3 => (un y hy h3).trans (un x (sub.subset hx) h2).symm⟩
  have base := same_tab r h r' h' t t' (fun p => (run' p).symm) fun a h1 x hx y hy h2 h3 => by
    obtain ⟨x0, hx0, -, un⟩ := uniq h1
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
    rw [un x hx h2, ← un y0 (sub.subset hy0) (fun c => h3 ((z _ _).mpr c))]
    exact (g2 y0 hy0).symm
  refine ⟨t', ?_⟩
  rintro (f0 | a | ⟨j, a, b⟩) hS
  · exact base f0
  · change Ind r h _ ↔ Ind r' h' _
    rw [tab_ind r h t, tab_ind r' h' t', run']
  · change imul r h j _ = _ ↔ imul r' h' j _ = _
    rw [tab_mul r h t, tab_mul r' h' t', run', hd' a]
    refine or_congr (and_congr_left fun _ => by simp) ?_
    constructor
    · rintro ⟨x, e, h1, H⟩
      have hx : x ∈ T2 := (hd_some ((hd2 a).trans e)).1
      refine ⟨_, by rw [e]; rfl, h1, fun y hy h2 => ?_⟩
      obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
      exact (g4 x hx y0 hy0 j hS).mp (H y0 (sub.subset hy0) fun c => h2 ((z _ _).mpr c))
    · rintro ⟨x', e, h1, H⟩
      obtain ⟨x, e0, rfl⟩ := Option.map_eq_some_iff.mp e
      have hx : x ∈ T2 := (hd_some ((hd2 a).trans e0)).1
      refine ⟨x, e0, h1, fun y hy h2 => ?_⟩
      obtain ⟨y0, hy0, h3, un⟩ := uniq h1
      rw [un y hy h2]
      exact (g4 x hx y0 hy0 j hS).mpr (H _ (List.mem_map_of_mem hy0) fun c => h3 ((z _ _).mp c))

theorem Alk.trans {S : ℕ → Prop} {θ'' : Cardinal.{u}} {r : θ.IsRegular} {h : ℵ₀ < θ} {r' : θ'.IsRegular} {h' : ℵ₀ < θ'}
    {r'' : θ''.IsRegular} {h'' : ℵ₀ < θ''} {K : Type*} [LinearOrder K] {x : Fin n → (plus r h).Iter I}
    {y : Fin n → (plus r' h').Iter J} {z : Fin n → (plus r'' h'').Iter K} (a : Alk r h r' h' S x y) (b : Alk r' h' r'' h'' S y z) :
    Alk r h r'' h'' S x z := fun f hf => (a f hf).trans (b f hf)

theorem Alk.symm {S : ℕ → Prop} {r : θ.IsRegular} {h : ℵ₀ < θ} {r' : θ'.IsRegular} {h' : ℵ₀ < θ'} {x : Fin n → (plus r h).Iter I}
    {y : Fin n → (plus r' h').Iter J} (a : Alk r h r' h' S x y) : Alk r' h' r h S y x := fun f hf => (a f hf).symm

theorem Alk.copy {S : ℕ → Prop} {r : θ.IsRegular} {h : ℵ₀ < θ} {r' : θ'.IsRegular} {h' : ℵ₀ < θ'} {x : Fin n → (plus r h).Iter I}
    {y : Fin n → (plus r' h').Iter J} (a : Alk r h r' h' S x y) {P : List (Fx n × Bool)} (hP : ∀ f ∈ P, f.1.In S) (H : Cop r h P x) :
    Cop r' h' P y := fun f hf => (a f.1 (hP f hf)).symm.trans (H f hf)

/-- **Renaming the seeds keeps all facts**, for all j, if it keeps the order of the seeds that occur. -/
theorem alk_ren {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (f : I → J) (hf : ∀ i ∈ suppT T, ∀ j ∈ suppT T, i < j → f i < f j) :
    Tab (T.map fun x => (ren f x.1, x.2)) ∧ Alk r h r' h' (fun _ => True) (ptT r h T) (ptT r' h' (T.map fun x => (ren f x.1, x.2))) := by
  have inj : ∀ i ∈ suppT T, ∀ j ∈ suppT T, f i = f j → i = j := fun i hi j hj e => by
    rcases lt_trichotomy i j with c | c | c
    · exact absurd e (hf i hi j hj c).ne
    · exact c
    · exact absurd e (hf j hj i hi c).ne'
  have ov {x} (hx : x ∈ T) := over_T (Finset.Subset.refl (suppT T)) hx
  have nn {x} (hx : x ∈ T) : nf (ren f x.1) = ren f x.1 := Prod.ext rfl (congrArg Prod.snd (t.1 x hx) : norm x.1.2 = x.1.2)
  refine same_map r h r' h' t (List.Sublist.refl T) (fun _ => rfl) (fun _ => rfl) (ren f) id (fun v => alike_refl _) (fun x hx => nn hx)
    (fun x _ => kind_ren f x.1) (fun x hx y hy l => ?_) fun x hx y hy j _ => ?_
  · have ox := ov hx
    have oy := ov hy
    rw [nlt_iff] at l ⊢
    obtain ⟨⟨_ | i, l1⟩, v1⟩ := x <;> obtain ⟨⟨_ | i', l2⟩, v2⟩ := y
    · exact l
    · trivial
    · exact absurd l id
    · rcases l with l | ⟨rfl, l⟩
      · exact .inl (hf i (ox i rfl) i' (oy i' rfl) l)
      · exact .inr ⟨rfl, l⟩
  · rw [mj_iff (t.1 y hy), mj_iff (nn hy)]
    refine and_congr_left fun _ => ?_
    have ox := ov hx
    have oy := ov hy
    obtain ⟨⟨_ | i, l1⟩, v1⟩ := x <;> obtain ⟨⟨_ | i', l2⟩, v2⟩ := y
    · exact iff_of_true rfl rfl
    · exact iff_of_false (by simp) (by simp [ren])
    · exact iff_of_false (by simp) (by simp [ren])
    · simp only [ren, Option.map_some, Option.some.injEq]
      exact ⟨fun e => by rw [e], fun e => inj _ (oy _ rfl) _ (ox _ rfl) e⟩

end

end LogicUnity.CrossRepo.MainMeasExp

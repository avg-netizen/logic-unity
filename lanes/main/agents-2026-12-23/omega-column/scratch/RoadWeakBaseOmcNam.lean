import RoadWeakBaseOmcDat
import LogicUnity.CrossRepo.RoadWeakBaseHndNam

/-!
# WEAK BASE: the level with the map ω·ξ over ω + Y in every model of RCA₀

For every well-order Y of the model, on the names over ω + Y:

* `sup_ex`: each finite set of names has a least finite closed superset (for linear Y).
* **`lea_mul`**: each closed tuple has a least copy: the finite exponents are forced, and the exponents of Y are its first r elements.
* **`cmp_mul`, `occ_mul`, `cmpP_mul`**: one set compares the least copies of all closed tuples; one set decides which data occur; one set compares the least copies of all data.
* More holds: **`cmp_all`: one set, the same for all well-orders Y, compares the least copies of all data; `occ_all`: one set O and one function ρ, the same for all linear orders Y, decide occurrence: P occurs over Y iff P is in O and Y has ρ(P) elements.** So comparing least copies does not depend on Y, and occurrence depends only on the number of elements of Y.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omc
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The statements -/

/-- c is the least copy of y, place by place. -/
def LeastM (D L : Set 𝔐.N) (y c : 𝔐.N) : Prop := CopM D L y c ∧ ∀ c', CopM D L y c' → ∀ p, p < len y → ¬ LexS (FL L) (ent c' p) (ent c p)
/-- The datum P occurs over ω + Y. -/
def OccM (D L : Set 𝔐.N) (P : 𝔐.N) : Prop := ∃ y, ClosedM D L y ∧ DatM D L P y
/-- c is the least closed tuple with the datum P. -/
def LeaPM (D L : Set 𝔐.N) (P c : 𝔐.N) : Prop := (ClosedM D L c ∧ DatM D L P c) ∧ ∀ c', ClosedM D L c' → DatM D L P c' → ∀ p, p < len c → ¬ LexS (FL L) (ent c' p) (ent c p)
/-- Every closed tuple has a least copy. -/
def LeaAtM (D L : Set 𝔐.N) : Prop := ∀ y, ClosedM D L y → ∃ c, LeastM D L y c
/-- One set compares the least copies of all closed tuples. -/
def CmpAtM (D L : Set 𝔐.N) : Prop := ∃ F, F ∈ 𝔐.sets ∧ ∀ y y', ClosedM D L y → ClosedM D L y' → ∀ c c', LeastM D L y c → LeastM D L y' c' →
  ∀ p, p < len y → ∀ q, q < len y' → (pair (pair y p) (pair y' q) ∈ F ↔ LexS (FL L) (ent c p) (ent c' q))
/-- One set decides which data occur. -/
def OccAtM (D L : Set 𝔐.N) : Prop := ∃ F, F ∈ 𝔐.sets ∧ ∀ P, P ∈ F ↔ OccM D L P
/-- One set compares the least copies of all data. -/
def CmpPAtM (D L : Set 𝔐.N) : Prop := ∃ F, F ∈ 𝔐.sets ∧ ∀ P Q p q, pair (pair P p) (pair Q q) ∈ F ↔
  ∃ c c', (LeaPM D L P c ∧ LeaPM D L Q c') ∧ (p < len c ∧ q < len c') ∧ ¬ LexS (FL L) (ent c' q) (ent c p)

/-! ### Least closed supersets -/

/-- **Each finite set of names has a least finite closed superset**, for every linear order Y. -/
theorem sup_ex {D L : Set 𝔐.N} (l : Lin D L) {s : 𝔐.N} (hs : ∀ i, i < len s → ent s i ∈ Pw (FD D) (FL L)) : ∃ y, HullM D L s y := by
  obtain ⟨t, t1, t2, t3⟩ := seq_fn (g := fun i => ent s i) (.ent (.const _) (.var 0)) (len s)
  obtain ⟨y, h1, h2, h3⟩ := ownM_ex l (m := len s) (s := t) ⟨t1, t2, fun i hi => by rw [t3 i hi]; exact hs i hi⟩
  have e (y : 𝔐.N) : Has y t ↔ Has y s := by
    unfold Has; rw [t2]; exact forall_congr' fun i => forall_congr' fun hi => by rw [t3 i hi]
  have H := own_hullM l h1 h2 h3
  exact ⟨y, ⟨h1, (e y).mp h2⟩, fun y' a b => H.2 y' a ((e y').mpr b)⟩

/-! ### Least copies -/

section
variable {D L : Set 𝔐.N} (l : Lin D L) {y c P r κ : 𝔐.N}
include l

theorem leaPM_iff (hy : ClosedM D L y) (h : DatM D L P y) : LeaPM D L P c ↔ LeastM D L y c := by
  constructor
  · rintro ⟨a, b⟩
    have k := (occ_copM l hy h).mp a
    exact ⟨k, fun c' h' p hp => by obtain ⟨a', b'⟩ := (occ_copM l hy h).mpr h'; exact b c' a' b' p (k.cop.tup.len.symm ▸ hp)⟩
  · rintro ⟨a, b⟩
    exact ⟨(occ_copM l hy h).mpr a, fun c' a' b' p hp => b c' ((occ_copM l hy h).mp ⟨a', b'⟩) p (a.cop.tup.len ▸ hp)⟩
theorem leaPM_uniq {c' : 𝔐.N} (h : LeaPM D L P c) (h' : LeaPM D L P c') : c = c' := by
  have n : len c = len c' := (DatM.len h.1.2).symm.trans (DatM.len h'.1.2)
  exact abv_anti (sum_lin l) (m := len c) ⟨h.1.1.1.tup.seq, rfl, h.1.1.1.tup.dom⟩ ⟨h'.1.1.1.tup.seq, n.symm, fun i hi => h'.1.1.1.tup.dom i (n ▸ hi)⟩ (h.2 c' h'.1.1 h'.1.2) (n ▸ h'.2 c h.1.1 h.1.2)

/-- **The canonical tuple with the first r elements of Y is the least copy.** -/
theorem img_least {u : 𝔐.N} (C : CanP P r κ) (hu : LeastTup D L r u) (hc : Pts (FD D) (FL L) (len κ) c) (i : ImgM (len κ) u κ c) : LeaPM D L P c := by
  refine ⟨(cop_iff l C).mpr ⟨u, hu.1, hc, i⟩, fun c' h d p hp => ?_⟩
  obtain ⟨e, e1, -, i'⟩ := (cop_iff l C).mp ⟨h, d⟩
  exact img_le (fun x hx _ => hu.2 e e1 x (hu.1.len ▸ hx)) i i' p (hc.2.1 ▸ hp)
end

section
variable {D L : Set 𝔐.N} (w : WO D L) {c P r κ : 𝔐.N}
include w
theorem leaPM_ex (C : CanP P r κ) {e : 𝔐.N} (he : Tup D L r e) : ∃ c, LeaPM D L P c := by
  obtain ⟨u, hu⟩ := first_tuple w he
  obtain ⟨c, h1, h2⟩ := img_ex' w.toLin C hu.1
  exact ⟨c, img_least w.toLin C hu h1 h2⟩
/-- Every least copy has this form. -/
theorem leaPM_form (C : CanP P r κ) (h : LeaPM D L P c) : ∃ u, LeastTup D L r u ∧ Pts (FD D) (FL L) (len κ) c ∧ ImgM (len κ) u κ c := by
  have l := w.toLin
  obtain ⟨e, e1, -⟩ := (cop_iff l C).mp h.1
  obtain ⟨u, hu⟩ := first_tuple w e1
  obtain ⟨c', h1, h2⟩ := img_ex' l C hu.1
  obtain rfl := leaPM_uniq l h (img_least l C hu h1 h2)
  exact ⟨u, hu, h1, h2⟩

/-- **Least copies for ω·ξ**, over every well-order Y. -/
theorem lea_mul : LeaAtM D L := fun y hy => by
  have l := w.toLin
  obtain ⟨P, d⟩ := datM_ex l hy.1.tup.dom
  obtain ⟨e, κ, e1, C, -⟩ := form_ex l hy d
  obtain ⟨c, h⟩ := leaPM_ex w C e1
  exact ⟨c, (leaPM_iff l hy d).mp h⟩
end

/-! ### Comparison does not depend on Y -/

theorem img_up {D L : Set 𝔐.N} (l : Lin D L) {r r' u u' n κ c : 𝔐.N} (hu : LeastTup D L r u) (hu' : LeastTup D L r' u') (h : r ≤ r') (i : ImgM n u κ c) : ImgM n u' κ c := fun p hp => by
  obtain ⟨a1, a2, a3, a4⟩ := i p hp
  refine ⟨a1, a2, a3, fun j hj => ?_⟩
  rcases (a4 j hj).cases with ⟨m, e, e'⟩ | ⟨v, x, e, e', b1, b2⟩ <;> rw [e, e']
  · exact rm0 m
  · have b1 := hu.1.len ▸ b1
    exact rm1 ⟨hu'.1.len.symm ▸ b1.trans_le h, (Hnd.least_begin l hu' hu h v b1).trans b2⟩

/-- **The members of least copies are ordered as those of the canonical tuples.** -/
theorem lex_can {D L : Set 𝔐.N} (l : Lin D L) {r r' u u' n n' κ κ' c c' p q : 𝔐.N} (hu : LeastTup D L r u) (hu' : LeastTup D L r' u') (i : ImgM n u κ c) (i' : ImgM n' u' κ' c') (hp : p < n) (hq : q < n') :
    LexS (FL L) (ent c p) (ent c' q) ↔ LexS (FL (NLt 𝔐)) (ent κ p) (ent κ' q) := by
  have key {r u : 𝔐.N} (h : LeastTup D L r u) (i : ImgM n u κ c) (i' : ImgM n' u κ' c') : LexS (FL L) (ent c p) (ent c' q) ↔ LexS (FL (NLt 𝔐)) (ent κ p) (ent κ' q) := by
    have P := rm_PI (at_PI l (LeastTup.self h))
    exact ⟨P.symm.lex (i p hp).symm (i' q hq).symm, P.lex (i p hp) (i' q hq)⟩
  rcases le_total r r' with h | h
  · exact key hu' (img_up l hu hu' h i) i'
  · exact key hu i (img_up l hu' hu h i')

theorem lex_sig : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => LexS (FL (NLt 𝔐)) (v 0) (v 1) := Fn0.lexS (sum_lin (nlt_lin (𝔐 := 𝔐))).graph (.var 0) (.var 1)

/-- **One set of the model compares the least copies of all data, over all well-orders Y at once.** -/
theorem cmp_all : ∃ F, F ∈ 𝔐.sets ∧ ∀ D L : Set 𝔐.N, WO D L → ∀ P Q c c', LeaPM D L P c → LeaPM D L Q c' → ∀ p, p < len c → ∀ q, q < len c' → (pair (pair P p) (pair Q q) ∈ F ↔ LexS (FL L) (ent c p) (ent c' q)) := by
  obtain ⟨O, hO, ρ, k, ⟨-, hk⟩, h1, h2⟩ := can_fn (𝔐 := 𝔐)
  have lx := lex_sig (𝔐 := 𝔐)
  refine ⟨{w | LexS (FL (NLt 𝔐)) (ent (k (fst (fst w))) (snd (fst w))) (ent (k (fst (snd w))) (snd (snd w)))}, set0 (by rdd [lx.ap2, hk.app1]), fun D L w P Q c c' h h' p hp q hq => ?_⟩
  have l := w.toLin
  have can {P c : 𝔐.N} (h : LeaPM D L P c) : CanP P (ρ P) (k P) := by
    obtain ⟨e, κ, -, C, -⟩ := form_ex l h.1.1 h.1.2; exact h2 P ((h1 P).mpr ⟨_, κ, C⟩)
  obtain ⟨u, a1, a2, a3⟩ := leaPM_form w (can h) h
  obtain ⟨u', b1, b2, b3⟩ := leaPM_form w (can h') h'
  simp only [Set.mem_setOf_eq, fst_pair, snd_pair]
  exact (lex_can l a1 b1 a3 b3 (a2.2.1 ▸ hp) (b2.2.1 ▸ hq)).symm

/-- **One comparing set for all closed tuples.** -/
theorem cmp_mul {D L : Set 𝔐.N} (w : WO D L) : CmpAtM D L := by
  have l := w.toLin
  have hD := (pw_lin (sum_lin l)).dom
  obtain ⟨F, hF, h⟩ := cmp_all (𝔐 := 𝔐)
  obtain ⟨T, hT, e⟩ := datM_sig l
  obtain ⟨d, hd, ds⟩ := fn_ch (R := fun y P => (∀ p, p < len y → ent y p ∈ Pw (FD D) (FL L)) → T P y) (by bdd [Fn0.memF hD, hT.app2, Fn0.len, Fn0.ent]) fun y => by
    by_cases hy : ∀ p, p < len y → ent y p ∈ Pw (FD D) (FL L)
    · obtain ⟨P, hP⟩ := datM_ex l hy; exact ⟨P, fun _ => (e y hy P).mp hP⟩
    · exact ⟨0, fun k => absurd k hy⟩
  have dt {y : 𝔐.N} (hy : ClosedM D L y) : DatM D L (d y) y := (e y hy.1.tup.dom _).mpr (ds y hy.1.tup.dom)
  refine ⟨{w | pair (pair (d (fst (fst w))) (snd (fst w))) (pair (d (fst (snd w))) (snd (snd w))) ∈ F}, set0 (by rdd [hd.app1, Fn.memF hF]), fun y y' hy hy' c c' hc hc' p hp q hq => ?_⟩
  simp only [Set.mem_setOf_eq, fst_pair, snd_pair]
  exact h D L w _ _ c c' ((leaPM_iff l hy (dt hy)).mpr hc) ((leaPM_iff l hy' (dt hy')).mpr hc') p (hc.1.cop.tup.len.symm ▸ hp) q (hc'.1.cop.tup.len.symm ▸ hq)

/-! ### Occurrence depends only on the number of elements of Y -/

/-- **One set and one function decide occurrence over all linear orders Y**: P occurs over ω + Y iff P is in O and Y has ρ(P) elements. -/
theorem occ_all : ∃ O, O ∈ 𝔐.sets ∧ ∃ ρ : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => ρ (v 0)) ∧ ∀ D L : Set 𝔐.N, Lin D L → ∀ P, OccM D L P ↔ P ∈ O ∧ ∃ e, Tup D L (ρ P) e := by
  obtain ⟨O, hO, ρ, k, ⟨hρ, -⟩, h1, h2⟩ := can_fn (𝔐 := 𝔐)
  refine ⟨O, hO, ρ, hρ, fun D L l P => ⟨?_, fun ⟨a, e, he⟩ => ?_⟩⟩
  · rintro ⟨y, hy, d⟩
    obtain ⟨e, κ, e1, C, -⟩ := form_ex l hy d
    have a := (h1 P).mpr ⟨_, κ, C⟩
    exact ⟨a, e, (canP_uniq C (h2 P a)).1 ▸ e1⟩
  · obtain ⟨c, c1, c2⟩ := img_ex' l (h2 P a) he
    exact ⟨c, (cop_iff l (h2 P a)).mpr ⟨e, he, c1, c2⟩⟩

/-- The set of the lengths of increasing tuples of a good order: all numbers, or those up to a number. -/
theorem siz_ex {D L : Set 𝔐.N} (w : WO D L) : {r | ∃ e, Tup D L r e} ∈ 𝔐.sets := by
  have l := w.toLin
  have dn {r m e : 𝔐.N} (h : Tup D L m e) (q : r ≤ m) : ∃ e', Tup D L r e' := by
    obtain ⟨e', h', -⟩ := tup_pre l (h.len.symm ▸ h) (h.len.symm ▸ q); exact ⟨e', h'⟩
  by_cases a : ∀ m, ∃ e, Tup D L m e
  · rw [show {r | ∃ e, Tup D L r e} = {r : 𝔐.N | r = r} from Set.ext fun r => iff_of_true (a r) rfl]; exact set0 (by bdd)
  · push Not at a
    obtain ⟨m, hm⟩ := a
    obtain ⟨M, t, h1, h2⟩ := Mif.top_tup l w.good m
    rw [show {r | ∃ e, Tup D L r e} = {r : 𝔐.N | r < M + 1} from Set.ext fun r => ⟨fun ⟨e, he⟩ => (lt_succ_le _ _).mpr (h2 r (not_lt.mp fun q => ?_) ⟨e, he⟩), fun h => dn h1.1 ((lt_succ_le _ _).mp h)⟩]
    · exact set0 (by bdd)
    · obtain ⟨e', h'⟩ := dn he q.le; exact hm e' h'

/-- **One deciding set.** -/
theorem occ_mul {D L : Set 𝔐.N} (w : WO D L) : OccAtM D L := by
  obtain ⟨O, hO, ρ, hρ, h⟩ := occ_all (𝔐 := 𝔐)
  exact ⟨{P | P ∈ O ∧ ρ P ∈ {r | ∃ e, Tup D L r e}}, set0 (by rdd [hρ.app1, Fn.memF hO, Fn.memF (siz_ex w)]), fun P => (h D L w.toLin P).symm⟩

/-- **One comparing set for data.** -/
theorem cmpP_mul {D L : Set 𝔐.N} (w : WO D L) : CmpPAtM D L := by
  have l := w.toLin
  obtain ⟨F, hF, h⟩ := cmp_all (𝔐 := 𝔐)
  obtain ⟨O, hO, o⟩ := occ_mul w
  have ln {P c : 𝔐.N} (h : LeaPM D L P c) : fst (fst P) = len c := DatM.len h.1.2
  have ex {P : 𝔐.N} (a : P ∈ O) : ∃ c, LeaPM D L P c := by
    obtain ⟨y, hy, d⟩ := (o P).mp a
    obtain ⟨c, hc⟩ := lea_mul w y hy
    exact ⟨c, (leaPM_iff l hy d).mpr hc⟩
  refine ⟨{w | ((fst (fst w) ∈ O ∧ fst (snd w) ∈ O) ∧ (snd (fst w) < fst (fst (fst (fst w))) ∧ snd (snd w) < fst (fst (fst (snd w))))) ∧ ¬ pair (snd w) (fst w) ∈ F}, set0 (by bdd [Fn0.memF hF, Fn0.memF hO, Fn0.fst, Fn0.snd]), fun P Q p q => ?_⟩
  simp only [Set.mem_setOf_eq, fst_pair, snd_pair]
  constructor
  · rintro ⟨⟨⟨a, a'⟩, b, b'⟩, n⟩
    obtain ⟨c, hc⟩ := ex a; obtain ⟨c', hc'⟩ := ex a'
    rw [ln hc] at b; rw [ln hc'] at b'
    exact ⟨c, c', ⟨hc, hc'⟩, ⟨b, b'⟩, fun k => n ((h D L w Q P c' c hc' hc q b' p b).mpr k)⟩
  · rintro ⟨c, c', ⟨hc, hc'⟩, ⟨b, b'⟩, n⟩
    exact ⟨⟨⟨(o P).mpr ⟨c, hc.1⟩, (o Q).mpr ⟨c', hc'.1⟩⟩, by rw [ln hc]; exact b, by rw [ln hc']; exact b'⟩, fun k => n ((h D L w Q P c' c hc' hc q b' p b).mp k)⟩

/-- **The level with ω·ξ over ω + Y in RCA₀**: least copies, one comparing set, one deciding set, one comparing set for data. -/
theorem all_mul {D L : Set 𝔐.N} (w : WO D L) : LeaAtM D L ∧ CmpAtM D L ∧ OccAtM D L ∧ CmpPAtM D L := ⟨lea_mul w, cmp_mul w, occ_mul w, cmpP_mul w⟩

end LogicUnity.CrossRepo.WeakBase.Omc
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.all_mul
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.sup_ex

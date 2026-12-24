import LogicUnity.CrossRepo.RoadCrossRootMainBenchFrlSub
import LogicUnity.CrossRepo.RoadCrossRootMainBenchForgetDef

/-!
# The patterns without a sign for ω: no least copies, but the second score

`fro`: worlds, points and embeddings of `frl`. The patterns are lists of facts of the six relations order, sum, product, "indecomposable for sums", "indecomposable for
products", powers by marks, such that every place is 0, 1, a letter, or a sum or product of earlier places (`ShR`). Nothing says which letter is ω, or that ω is a point.

* `raw_all`: all finite sets that are closed in the sense of `MainMeasPcl` are copies of such patterns, and so are the closed sets of `MainMeasFrlDef`; the pattern
  determines all facts of the six relations.
* `fro_not_least`: **the part "least" fails** in every world with two seeds.
* `fro_front`: **the second score**: every copy is above a minimal one, there are finitely many minimal copies, and their list is computed. The proof adds ω: each copy
  is a part of a copy of a pattern of `frl` with at most one more point.
* `fro_recover`: the maps that carry copies to copies are the same as for `frl`.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasFin (times pr_in pr_code p0 p1 p2 p3 ps)
open LogicUnity.CrossRepo.MainMeasExp (codes mem_codes codes_primrec)
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_all_lt pr_ex_lt pr_imp pr_lt pr_eq)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasPcl (px px_eq Tru Fu ptS Cl pr_tru)
open LogicUnity.CrossRepo.MainMeasFrl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### The patterns -/

/-- **The form of the raw patterns.** -/
def ShR (p : Dat) : Prop := (∀ f ∈ p.2, f.1.1 < 7 ∧ f.1.1 ≠ 5) ∧ (∀ a < p.1, ∀ b < a, Tru p (0, b, a, b)) ∧ (∃ a < p.1, Tru p (1, a, a, a)) ∧
  (∃ a < p.1, Tru p (2, a, a, a) ∧ Tru p (3, a, a, a)) ∧
  ∀ a < p.1, Tru p (1, a, a, a) ∨ (Tru p (2, a, a, a) ∧ Tru p (3, a, a, a)) ∨ Lt p a ∨ (∃ b < a, ∃ c < a, Tru p (1, b, c, a) ∧ Tru p (3, c, c, c)) ∨
    ∃ b < a, ∃ c < a, Tru p (2, b, c, a) ∧ Tru p (3, b, b, b) ∧ Tru p (3, c, c, c) ∧ Tru p (4, c, c, c)

instance (p : Dat) : Decidable (ShR p) := by unfold ShR; infer_instance

theorem shR_primrec : PrimrecPred ShR := by
  have kk {β : Type} [Primcodable β] (i : ℕ) : Primrec fun _ : β => i := Primrec.const i
  have D1 : Primrec fun x : Dat × ℕ => x.1 := Primrec.fst
  have a1 : Primrec fun x : Dat × ℕ => x.2 := Primrec.snd
  have D2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have a2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have b2 : Primrec fun x : (Dat × ℕ) × ℕ => x.2 := Primrec.snd
  have D3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.1 := D2.comp Primrec.fst
  have a3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.2 := a2.comp Primrec.fst
  have b3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.2 := b2.comp Primrec.fst
  have c3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.2 := Primrec.snd
  have n : Primrec fun D : Dat => D.1 := Primrec.fst
  have t1 (i : ℕ) := pr_tru D1 (kk i) a1 a1 a1
  have two {P : Dat → ℕ → ℕ → ℕ → Prop} (H : PrimrecPred fun x : ((Dat × ℕ) × ℕ) × ℕ => P x.1.1.1 x.1.1.2 x.1.2 x.2) :
      PrimrecPred fun x : Dat × ℕ => ∃ b < x.2, ∃ c < x.2, P x.1 x.2 b c :=
    pr_ex_lt (P := fun (x : Dat × ℕ) b => ∃ c < x.2, P x.1 x.2 b c) a1 (pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) c => P x.1.1 x.1.2 x.2 c) a2 H)
  have k0 : Primrec fun x : Dat × (Cd × Bool) => x.2.1.1 := p0 Primrec.snd
  refine PrimrecPred.and (pr_all (P := fun (_ : Dat) (f : Cd × Bool) => f.1.1 < 7 ∧ f.1.1 ≠ 5) Primrec.snd ((pr_lt k0 (kk 7)).and (pr_eq k0 (kk 5)).not))
    (PrimrecPred.and ?_ (PrimrecPred.and (pr_ex_lt (P := fun (D : Dat) a => Tru D (1, a, a, a)) n (t1 1))
      (PrimrecPred.and (pr_ex_lt (P := fun (D : Dat) a => Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) n ((t1 2).and (t1 3))) ?_)))
  · refine pr_all_lt (P := fun (D : Dat) a => ∀ b < a, Tru D (0, b, a, b)) n ?_
    exact pr_all_lt (P := fun (x : Dat × ℕ) b => Tru x.1 (0, b, x.2, b)) a1 (pr_tru D2 (kk 0) b2 a2 b2)
  · refine pr_all_lt (P := fun (D : Dat) a => Tru D (1, a, a, a) ∨ (Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∨ Lt D a ∨
      (∃ b < a, ∃ c < a, Tru D (1, b, c, a) ∧ Tru D (3, c, c, c)) ∨
      ∃ b < a, ∃ c < a, Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ Tru D (4, c, c, c)) n ?_
    refine (t1 1).or (((t1 2).and (t1 3)).or ((pr_let D1 a1).or (PrimrecPred.or ?_ ?_)))
    · exact two (P := fun D a b c => Tru D (1, b, c, a) ∧ Tru D (3, c, c, c)) ((pr_tru D3 (kk 1) b3 c3 a3).and (pr_tru D3 (kk 3) c3 c3 c3))
    · exact two (P := fun D a b c => Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ Tru D (4, c, c, c))
        ((pr_tru D3 (kk 2) b3 c3 a3).and ((pr_tru D3 (kk 3) b3 b3 b3).and ((pr_tru D3 (kk 3) c3 c3 c3).and (pr_tru D3 (kk 4) c3 c3 c3))))

/-- The raw patterns. -/
abbrev RPat : Type := {p : Dat // ShR p}

instance : Primcodable RPat := Primcodable.subtype shR_primrec

set_option linter.checkUnivs false in
/-- **The level without a sign for ω.** -/
noncomputable def fro : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := RPat
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (times w.reg w.unc).Iter w.I
  Copy D w x := CopF w.reg w.unc D.1 x
  Emb w w' g := Move w.reg w.unc w'.reg w'.unc g

/-! ### Copies and closed sets -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

/-- **A copy of a raw pattern is increasing, and with ω added it is closed.** -/
theorem raw_closed {p : Dat} (S : ShR p) {z : Fin p.1 → (times r h).Iter I} (H : CopF r h p z) :
    StrictMono z ∧ Cf r h (insert (ptx r h [[fn 0]]) (range z)) := by
  have T (c : Cd) (hc : In p.1 c) (t : Tru p c) : relf r h c.1 (px r h z c.2.1) (px r h z c.2.2.1) (px r h z c.2.2.2) := by
    rw [px_eq r h z hc.1, px_eq r h z hc.2.1, px_eq r h z hc.2.2]; exact (H _ t hc).mpr rfl
  have inc {a b : ℕ} (ha : a < p.1) (l : b < a) : px r h z b < px r h z a := T (0, b, a, b) ⟨l.trans ha, ha, l.trans ha⟩ (S.2.1 a ha b l)
  have t3 {a : ℕ} (ha : a < p.1) (t : Tru p (3, a, a, a)) : IndA r h (px r h z a) := T (3, a, a, a) ⟨ha, ha, ha⟩ t
  have t4 {a : ℕ} (ha : a < p.1) (t : Tru p (4, a, a, a)) : IndM r h (px r h z a) := T (4, a, a, a) ⟨ha, ha, ha⟩ t
  have mem {a : ℕ} (ha : a < p.1) : px r h z a ∈ insert (ptx r h [[fn 0]]) (range z) := .inr ⟨⟨a, ha⟩, (px_eq r h z ha).symm⟩
  have isz {a : ℕ} (ha : a < p.1) (t : Tru p (1, a, a, a)) : px r h z a = ptx r h [] := add_self r h (T (1, a, a, a) ⟨ha, ha, ha⟩ t)
  have iso1 {a : ℕ} (ha : a < p.1) (t : Tru p (2, a, a, a) ∧ Tru p (3, a, a, a)) : px r h z a = ptx r h [[]] :=
    one_word r h (t3 ha t.2) (T (2, a, a, a) ⟨ha, ha, ha⟩ t.1)
  refine ⟨fun a b l => ?_, ?_⟩
  · have := inc b.2 (show a.1 < b.1 from l)
    rwa [px_eq r h z a.2, px_eq r h z b.2] at this
  have z0 : ptx r h [] ∈ insert (ptx r h [[fn 0]]) (range z) := by
    obtain ⟨a, ha, t⟩ := S.2.2.1; rw [← isz ha t]; exact mem ha
  have z1 : ptx r h [[]] ∈ insert (ptx r h [[fn 0]]) (range z) := by
    obtain ⟨a, ha, t⟩ := S.2.2.2.1; rw [← iso1 ha t]; exact mem ha
  have z2 : ptx r h [[fn 0]] ∈ insert (ptx r h [[fn 0]]) (range z) := .inl rfl
  have w0 : Pf r h (insert (ptx r h [[fn 0]]) (range z)) (ptx r h [[fn 0]]) := by
    intro N n e K hK
    obtain rfl := MainMeasPcl.nf_inj r h n (MainMeasPcl.Nf.one (MainMeasClos.nrm_one (fn_nf 0))) e
    rcases pf_let (fn_nf 0) hK with rfl | rfl | rfl
    exacts [z0, z1, z2]
  refine cf_of_parts r h z0 z1 z2 ?_
  have key : ∀ a, a < p.1 → Pf r h (insert (ptx r h [[fn 0]]) (range z)) (px r h z a) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
    intro ha
    refine rf_part r h z0 z1 (mem ha) ?_ ?_
    · rintro _ (rfl | ⟨b, rfl⟩) l
      · exact w0
      rw [← px_eq r h z b.2] at l ⊢
      refine ih b ?_ b.2
      by_contra c
      rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | c
      · exact lt_asymm l (inc b.2 c)
      · rw [← c] at l; exact lt_irrefl _ l
    · rcases S.2.2.2.2 a ha with t | t | t | ⟨b, hb, c, hc, t, t'⟩ | ⟨b, hb, c, hc, t, k1, k2, k3⟩
      · exact .inl (isz ha t)
      · exact .inr (.inl (iso1 ha t))
      · exact .inr (.inr (.inl ⟨t3 ha t.1, t4 ha t.2⟩))
      · have hb' := hb.trans ha
        have hc' := hc.trans ha
        exact .inr (.inr (.inr (.inl ⟨_, mem hb', _, mem hc', inc ha hb, inc ha hc, t3 hc' t', T (1, b, c, a) ⟨hb', hc', ha⟩ t⟩)))
      · have hb' := hb.trans ha
        have hc' := hc.trans ha
        exact .inr (.inr (.inr (.inr ⟨_, mem hb', _, mem hc', inc ha hb, inc ha hc, t3 hb' k1, ⟨t3 hc' k2, t4 hc' k3⟩, T (2, b, c, a) ⟨hb', hc', ha⟩ t⟩)))
  rintro _ (rfl | ⟨a, rfl⟩)
  · exact w0
  · rw [← px_eq r h z a.2]; exact key a a.2

open Classical in
/-- All facts of the six relations between the points of a tuple. -/
noncomputable def rawOf {n : ℕ} (x : Fin n → (times r h).Iter I) : Dat :=
  (n, ((codes 2 n).filter fun c => c.1 ≠ 5).map fun c => (c, decide (relf r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2))))

theorem mem_rawOf {n : ℕ} {x : Fin n → (times r h).Iter I} {f : Cd × Bool} : f ∈ (rawOf r h x).2 ↔ ((f.1.1 < 7 ∧ In n f.1) ∧ f.1.1 ≠ 5) ∧
    (f.2 = true ↔ relf r h f.1.1 (px r h x f.1.2.1) (px r h x f.1.2.2.1) (px r h x f.1.2.2.2)) := by
  classical
  obtain ⟨c, s⟩ := f
  simp only [rawOf, List.mem_map, List.mem_filter, mem_codes, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨c', hc, rfl, rfl⟩
    exact ⟨hc, decide_eq_true_iff⟩
  · rintro ⟨hc, e⟩
    refine ⟨c, hc, rfl, ?_⟩
    cases s
    · exact decide_eq_false fun t => Bool.false_ne_true (e.mpr t)
    · exact decide_eq_true (e.mp rfl)

/-- **The copies of this list are the tuples with the same facts of the six relations.** -/
theorem rawOf_cop {n : ℕ} (x : Fin n → (times r h).Iter I) (y : Fin n → (times r' h').Iter J) : CopF r' h' (rawOf r h x) y ↔
    ∀ k < 7, k ≠ 5 → ∀ a b c, relf r h k (x a) (x b) (x c) ↔ relf r' h' k (y a) (y b) (y c) := by
  classical
  constructor
  · intro H k hk k5 a b c
    have e : relf r h k (px r h x a) (px r h x b) (px r h x c) ↔ relf r h k (x a) (x b) (x c) := by rw [px_eq r h x a.2, px_eq r h x b.2, px_eq r h x c.2]
    have m := (mem_rawOf r h (x := x) (f := ((k, a.1, b.1, c.1), decide (relf r h k (x a) (x b) (x c))))).mpr ⟨⟨⟨hk, a.2, b.2, c.2⟩, k5⟩, decide_eq_true_iff.trans e.symm⟩
    exact decide_eq_true_iff.symm.trans (H _ m ⟨a.2, b.2, c.2⟩).symm
  · intro H f hf hc
    obtain ⟨⟨⟨k7, -⟩, k5⟩, e⟩ := (mem_rawOf r h).mp hf
    have hc' : In n f.1 := hc
    rw [px_eq r h x hc'.1, px_eq r h x hc'.2.1, px_eq r h x hc'.2.2] at e
    exact (H f.1.1 k7 k5 ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ ⟨_, hc.2.2⟩).symm.trans e.symm

/-- The list is a raw pattern if 0 and 1 are points and every point is 0, 1, a letter, or a sum or product of smaller points. -/
theorem rawOf_sh {n : ℕ} {x : Fin n → (times r h).Iter I} (mx : StrictMono x) (z : ptx r h [] ∈ range x) (o : ptx r h [[]] ∈ range x)
    (R : ∀ p ∈ range x, Rf r h (range x) p) : ShR (rawOf r h x) := by
  have tr (k : ℕ) (hk : k < 7) (k5 : k ≠ 5) (a b c : Fin n) (H : relf r h k (x a) (x b) (x c)) : Tru (rawOf r h x) (k, a.1, b.1, c.1) :=
    (mem_rawOf r h).mpr ⟨⟨⟨hk, a.2, b.2, c.2⟩, k5⟩, by rw [px_eq r h x a.2, px_eq r h x b.2, px_eq r h x c.2]; exact iff_of_true rfl H⟩
  have is0 {a : Fin n} (e : x a = ptx r h []) : Tru (rawOf r h x) (1, a.1, a.1, a.1) := by
    refine tr 1 (by norm_num) (by norm_num) a a a ?_
    change Add r h (x a) (x a) (x a)
    rw [e]; exact (addx_iff r h _ _ _).mpr rfl
  have is1 {a : Fin n} (e : x a = ptx r h [[]]) : Tru (rawOf r h x) (2, a.1, a.1, a.1) ∧ Tru (rawOf r h x) (3, a.1, a.1, a.1) := by
    refine ⟨tr 2 (by norm_num) (by norm_num) a a a ?_, tr 3 (by norm_num) (by norm_num) a a a ?_⟩
    · change Mul r h (x a) (x a) (x a)
      rw [e]; exact (MainMeasPcl.mul_name r h [] [] _).mpr rfl
    · change IndA r h (x a)
      rw [e]; exact indA_one r h []
  refine ⟨fun f hf => ⟨((mem_rawOf r h).mp hf).1.1.1, ((mem_rawOf r h).mp hf).1.2⟩, fun a ha b l => ?_, ?_, ?_, fun a ha => ?_⟩
  · have ha : a < n := ha
    exact tr 0 (by norm_num) (by norm_num) ⟨b, l.trans ha⟩ ⟨a, ha⟩ ⟨b, l.trans ha⟩ (mx (show (⟨b, l.trans ha⟩ : Fin n) < ⟨a, ha⟩ from l))
  · obtain ⟨a, e⟩ := z; exact ⟨a, a.2, is0 e⟩
  · obtain ⟨a, e⟩ := o; exact ⟨a, a.2, is1 e⟩
  · have ha : a < n := ha
    rcases R _ ⟨⟨a, ha⟩, rfl⟩ with e | e | c | ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, l1, l2, i, k⟩ | ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, l1, l2, i, il, k⟩
    · exact .inl (is0 e)
    · exact .inr (.inl (is1 e))
    · exact .inr (.inr (.inl ⟨tr 3 (by norm_num) (by norm_num) ⟨a, ha⟩ ⟨a, ha⟩ ⟨a, ha⟩ c.1, tr 4 (by norm_num) (by norm_num) ⟨a, ha⟩ ⟨a, ha⟩ ⟨a, ha⟩ c.2⟩))
    · exact .inr (.inr (.inr (.inl ⟨b, mx.lt_iff_lt.mp l1, c, mx.lt_iff_lt.mp l2, tr 1 (by norm_num) (by norm_num) b c ⟨a, ha⟩ k, tr 3 (by norm_num) (by norm_num) c c c i⟩)))
    · exact .inr (.inr (.inr (.inr ⟨b, mx.lt_iff_lt.mp l1, c, mx.lt_iff_lt.mp l2, tr 2 (by norm_num) (by norm_num) b c ⟨a, ha⟩ k,
        tr 3 (by norm_num) (by norm_num) b b b i, tr 3 (by norm_num) (by norm_num) c c c il.1, tr 4 (by norm_num) (by norm_num) c c c il.2⟩)))

/-- A set that is closed in the sense of `MainMeasPcl` has this form: a power is a letter. -/
theorem _root_.LogicUnity.CrossRepo.MainMeasPcl.Cl.rf {S : Set ((times r h).Iter I)} (C : Cl r h S) {p : (times r h).Iter I} (hp : p ∈ S) : Rf r h S p := by
  rcases C.rd hp with e | e | ⟨i, i', -⟩ | k | k | ⟨x, -, m, -, -, -, ⟨t, j, -, -, rfl⟩⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl ⟨i, i'⟩))
  · exact .inr (.inr (.inr (.inl k)))
  · exact .inr (.inr (.inr (.inr k)))
  · exact .inr (.inr (.inl ⟨indA_one r h _, indM_let r h _⟩))

end

/-- **All finite closed sets are copies**, for both notions of "closed", and the pattern determines the facts of the six relations. -/
theorem raw_all (w : Iterate.{u, v}) {n : ℕ} {x : Fin n → (times w.reg w.unc).Iter w.I} (mx : StrictMono x) (C : Cl w.reg w.unc (range x) ∨ Cf w.reg w.unc (range x)) :
    ∃ (p : RPat) (e : p.1.1 = n), ∀ (w' : Iterate.{u, v}) (y : Fin n → (times w'.reg w'.unc).Iter w'.I), fro.Copy p w' (y ∘ Fin.cast e) ↔
      ∀ k < 7, k ≠ 5 → ∀ a b c, relf w.reg w.unc k (x a) (x b) (x c) ↔ relf w'.reg w'.unc k (y a) (y b) (y c) := by
  have S : ShR (rawOf w.reg w.unc x) := by
    rcases C with C | C
    · exact rawOf_sh w.reg w.unc mx C.zero C.one fun p hp => C.rf w.reg w.unc hp
    · exact rawOf_sh w.reg w.unc mx C.zero C.one fun p hp => C.rf hp
  exact ⟨⟨_, S⟩, rfl, fun w' y => rawOf_cop w.reg w.unc w'.reg w'.unc x y⟩

/-- **The part "least" fails** in every world with two seeds, at the closed set {0, 1, ω, κ, κ'}. -/
theorem fro_not_least (w : Iterate.{u, v}) {i j : w.I} (l : i < j) : ¬ fro.Least w := fun H => by
  obtain ⟨x, mx, C, -, no⟩ := no_least w.reg w.unc l
  obtain ⟨⟨p, S⟩, e, K⟩ := raw_all w mx (.inl C)
  obtain ⟨n, F⟩ := p
  have e : n = 5 := e
  subst e
  obtain ⟨z, hz, le⟩ := H ⟨(5, F), S⟩ ⟨x, (K w x).mpr fun _ _ _ _ _ _ => Iff.rfl⟩
  have s6 (y : Fin 5 → (times w.reg w.unc).Iter w.I) : Same6 w.reg w.unc w.reg w.unc x y ↔ fro.Copy ⟨(5, F), S⟩ w y := by
    refine Iff.trans ?_ (K w y).symm
    refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun k5 => forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
    rw [rel_relf _ _ k5, rel_relf _ _ k5]
  exact no ⟨z, (s6 z).mpr hz, fun y hy => le y ((s6 y).mp hy)⟩

/-- **The maps that carry copies to copies are the same.** -/
theorem fro_recover (w w' : Iterate.{u, v}) : fro.Recover w w' := by
  intro g
  constructor
  · intro H
    have key (k : ℕ) (hk : k < 7) (k5 : k ≠ 5) (p q t : (times w.reg w.unc).Iter w.I) (f : relf w.reg w.unc k p q t) : relf w'.reg w'.unc k (g p) (g q) (g t) := by
      obtain ⟨D, x, hx, s⟩ := in_copyF w {p, q, t} (by simp)
      obtain ⟨mx, C⟩ := copF_closed w.reg w.unc D.2.full D.2.2 hx
      obtain ⟨a, rfl⟩ := s (show p ∈ _ by simp)
      obtain ⟨b, rfl⟩ := s (show q ∈ _ by simp)
      obtain ⟨c, rfl⟩ := s (show t ∈ _ by simp)
      obtain ⟨P, e, K⟩ := raw_all w mx (.inr C)
      exact ((K w' (g ∘ x)).mp (H P _ ((K w x).mpr fun _ _ _ _ _ _ => Iff.rfl)) k hk k5 a b c).mp f
    exact (move_iff w.reg w.unc w'.reg w'.unc g).mp ⟨key 1 (by norm_num) (by norm_num), key 2 (by norm_num) (by norm_num), key 6 (by norm_num) (by norm_num)⟩
  · intro H D x hx f hf hc
    exact (move_relf w.reg w.unc w'.reg w'.unc H f.1.1 _ _ _).trans (hx f hf hc)

/-! ### The second score -/

/-- All lists of length k with entries from l. -/
def lsts {A : Type} (l : List A) : ℕ → List (List A)
  | 0 => [[]]
  | k+1 => (lsts l k).flatMap fun s => l.map fun a => a :: s

theorem mem_lsts {A : Type} {l : List A} : ∀ {k : ℕ} {s : List A}, s ∈ lsts l k ↔ s.length = k ∧ ∀ a ∈ s, a ∈ l
  | 0, s => by simp only [lsts, List.mem_singleton, List.length_eq_zero_iff]; exact ⟨fun e => ⟨e, by simp [e]⟩, fun e => e.1⟩
  | k+1, s => by
    simp only [lsts, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨s', h, a, ha, rfl⟩
      obtain ⟨e, h⟩ := mem_lsts.mp h
      exact ⟨by simp [e], fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ ha) (h b)⟩
    · rintro ⟨e, h⟩
      cases s with
      | nil => simp at e
      | cons a s => exact ⟨s, mem_lsts.mpr ⟨by simpa using e, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩, a, h a List.mem_cons_self, rfl⟩

theorem lsts_primrec {A : Type} [Primcodable A] : Primrec₂ (lsts : List A → ℕ → List (List A)) := by
  refine (Primrec.nat_rec (f := fun _ : List A => ([[]] : List (List A))) (g := fun l (x : ℕ × List (List A)) => x.2.flatMap fun s => l.map fun a => a :: s)
    (Primrec.const _) ?_).of_eq fun l k => ?_
  · refine Primrec.list_flatMap (g := fun (y : List A × (ℕ × List (List A))) s => y.1.map fun a => a :: s) (Primrec.snd.comp Primrec.snd) ?_
    exact Primrec.list_map (g := fun (z : (List A × (ℕ × List (List A))) × List A) a => a :: z.2) (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  · induction k with
    | zero => rfl
    | succ k ih => simp only [lsts, ← ih]

/-- The patterns of `frl` with the list D of facts: one or none. -/
def asF (D : Dat) : List FPat := (Encodable.decode (α := FPat) (Encodable.encode D)).toList

theorem mem_asF {D : Dat} {q : FPat} : q ∈ asF D ↔ q.1 = D := by
  rw [asF, Option.mem_toList]
  constructor
  · intro H
    have := Encodable.decode₂_eq_some.mp (Encodable.mem_decode₂.mpr ?_ : q ∈ Encodable.decode₂ FPat (Encodable.encode D))
    · exact Encodable.encode_injective this
    · have e := H
      change (Encodable.decode (α := Dat) (Encodable.encode D)).bind _ = some q at e
      rw [Encodable.encodek] at e
      simp only [Option.bind_some] at e
      split_ifs at e with c
      have : q.1 = D := congrArg Subtype.val (Option.some.inj e).symm
      change Encodable.encode q.1 = _
      rw [this]
  · rintro rfl
    exact Encodable.encodek q

/-- The facts of p hold in q at the places s. -/
def Holds (p : Dat) (q : Dat) (s : List ℕ) : Prop := ∀ f ∈ p.2, In p.1 f.1 → ((f.1.1, s.getD f.1.2.1 0, s.getD f.1.2.2.1 0, s.getD f.1.2.2.2 0), f.2) ∈ q.2

instance (p q : Dat) (s : List ℕ) : Decidable (Holds p q s) := by unfold Holds In; infer_instance

/-- The candidates for the pattern with m points. -/
def cands (m : ℕ) : List FPat := (lsts [true, false] (codes 2 m).length).flatMap fun g => asF (m, (codes 2 m).zip g)

/-- **The patterns with ω for a raw pattern**: at most one more point. -/
def refs (p : RPat) : List (FPat × List ℕ) := (List.range (p.1.1 + 2)).flatMap fun m => (cands m).flatMap fun q =>
  ((lsts (List.range m) p.1.1).filter fun s => decide (Holds p.1 q.1 s)).map fun s => (q, s)

theorem mem_cands {m : ℕ} {q : FPat} : q ∈ cands m ↔ q.1.1 = m := by
  simp only [cands, List.mem_flatMap, mem_asF]
  constructor
  · rintro ⟨g, -, e⟩; rw [e]
  · intro e
    subst e
    have k := q.2.1
    refine ⟨(codes 2 q.1.1).map fun c => decide (tsf c.1 (MainMeasPrd.E ((List.range q.1.1).map (nmF ℕ q.1)) c.2.1) (MainMeasPrd.E ((List.range q.1.1).map (nmF ℕ q.1)) c.2.2.1)
      (MainMeasPrd.E ((List.range q.1.1).map (nmF ℕ q.1)) c.2.2.2)), mem_lsts.mpr ⟨by simp, fun a _ => by cases a <;> simp⟩, ?_⟩
    rw [← List.map_prod_left_eq_zip]
    have l : ((List.range q.1.1).map (nmF ℕ q.1)).length = q.1.1 := by simp
    refine k.trans ?_
    unfold typF
    rw [l]

theorem mem_refs {p : RPat} {q : FPat} {s : List ℕ} : (q, s) ∈ refs p ↔ q.1.1 < p.1.1 + 2 ∧ (s.length = p.1.1 ∧ ∀ a ∈ s, a < q.1.1) ∧ Holds p.1 q.1 s := by
  simp only [refs, List.mem_flatMap, List.mem_map, List.mem_filter, mem_lsts, List.mem_range, mem_cands, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨m, hm, q', rfl, s', H, rfl, rfl⟩; exact ⟨hm, H⟩
  · rintro ⟨hm, H⟩; exact ⟨_, hm, q, rfl, s, H, rfl, rfl⟩

theorem holds_pr {α : Type} [Primcodable α] {p q : α → Dat} {s : α → List ℕ} (hp : Primrec p) (hq : Primrec q) (hs : Primrec s) :
    PrimrecPred fun x => Holds (p x) (q x) (s x) := by
  have f : Primrec fun y : α × (Cd × Bool) => y.2 := Primrec.snd
  have n : Primrec fun y : α × (Cd × Bool) => (p y.1).1 := Primrec.fst.comp (hp.comp Primrec.fst)
  have g {a : α × (Cd × Bool) → ℕ} (ha : Primrec a) : Primrec fun y : α × (Cd × Bool) => (s y.1).getD (a y) 0 := (Primrec.list_getD 0).comp (hs.comp Primrec.fst) ha
  refine pr_all (P := fun (x : α) (f : Cd × Bool) => In (p x).1 f.1 → ((f.1.1, (s x).getD f.1.2.1 0, (s x).getD f.1.2.2.1 0, (s x).getD f.1.2.2.2 0), f.2) ∈ (q x).2)
    (Primrec.snd.comp hp) (pr_imp ((pr_lt (p1 f) n).and ((pr_lt (p2 f) n).and (pr_lt (p3 f) n))) ?_)
  exact pr_in (((p0 f).pair ((g (p1 f)).pair ((g (p2 f)).pair (g (p3 f))))).pair (Primrec.snd.comp f)) (Primrec.snd.comp (hq.comp Primrec.fst))

theorem asF_primrec : Primrec asF := Primrec.optionToList.comp (Primrec.decode.comp Primrec.encode)

theorem zip_primrec {A B : Type} [Primcodable A] [Primcodable B] [Inhabited A] [Inhabited B] : Primrec₂ (List.zip : List A → List B → List (A × B)) := by
  refine (Primrec.list_map (f := fun x : List A × List B => List.range (min x.1.length x.2.length)) (g := fun x i => (x.1.getD i default, x.2.getD i default))
    (Primrec.list_range.comp (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    (((Primrec.list_getD default).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair ((Primrec.list_getD default).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq ?_
  rintro ⟨l, l'⟩
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h1 : i < l.length ∧ i < l'.length := by simpa using h1
  simp [List.getElem?_eq_getElem h1.1, List.getElem?_eq_getElem h1.2]

theorem cands_primrec : Primrec cands := by
  have c : Primrec fun m : ℕ => codes 2 m := codes_primrec.comp (Primrec.const 2) Primrec.id
  refine Primrec.list_flatMap (g := fun m g => asF (m, (codes 2 m).zip g)) (lsts_primrec.comp (Primrec.const _) (Primrec.list_length.comp c)) ?_
  exact asF_primrec.comp (Primrec.fst.pair (zip_primrec.comp (c.comp Primrec.fst) Primrec.snd))

/-- **They are listed by a primitive recursive function.** -/
theorem refs_primrec : Primrec refs := by
  have v : Primrec fun p : RPat => p.1 := Primrec.subtype_val (hp := shR_primrec)
  have v' : Primrec fun p : FPat => p.1 := Primrec.subtype_val (hp := cpf_primrec)
  have n : Primrec fun p : RPat => p.1.1 := Primrec.fst.comp v
  refine Primrec.list_flatMap (g := fun (p : RPat) m => (cands m).flatMap fun q => ((lsts (List.range m) p.1.1).filter fun s => decide (Holds p.1 q.1 s)).map fun s => (q, s))
    (Primrec.list_range.comp (Primrec.nat_add.comp n (Primrec.const 2))) ?_
  refine Primrec.list_flatMap (g := fun (y : RPat × ℕ) q => ((lsts (List.range y.2) y.1.1.1).filter fun s => decide (Holds y.1.1 q.1 s)).map fun s => (q, s))
    (cands_primrec.comp Primrec.snd) ?_
  refine Primrec.list_map (g := fun (z : (RPat × ℕ) × FPat) s => (z.2, s)) ?_ ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  refine MainMeasPrd.pr_filter (P := fun (z : (RPat × ℕ) × FPat) s => Holds z.1.1.1 z.2.1 s)
    (lsts_primrec.comp (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) (n.comp (Primrec.fst.comp Primrec.fst))) ?_
  exact holds_pr (v.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (v'.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

/-- **The patterns with ω refine the raw patterns.** -/
theorem fro_refines (w : Iterate.{u, v}) : Level.Refines (N := frl.{u, v}) (R := fro.{u, v}) refs w w (RelEmbedding.refl (α := (times w.reg w.unc).Iter w.I) (· ≤ ·)) := by
  refine ⟨fun p q hq => (mem_refs.mp hq).2.1, fun p q hq c d hc P => ?_, fun p (d : Fin p.1.1 → (times w.reg w.unc).Iter w.I) (hd : CopF w.reg w.unc p.1 d) => ?_⟩
  · obtain ⟨q, s⟩ := q
    obtain ⟨-, -, H⟩ := mem_refs.mp hq
    intro f hf hi
    have m := H f hf hi
    have hi' := (q.2.wf _ m).2
    have pl (a : ℕ) (ha : a < p.1.1) (hb : s.getD a 0 < q.1.1) : c ⟨s.getD a 0, hb⟩ = d ⟨a, ha⟩ := by
      obtain ⟨i, e, k⟩ := P.2 ⟨a, ha⟩
      have e : s.getD a 0 = i.1 := by rw [List.getD_eq_getElem?_getD, e]; rfl
      have e : (⟨s.getD a 0, hb⟩ : Fin q.1.1) = i := Fin.ext e
      rw [← k]; exact congrArg c e
    have : relf w.reg w.unc f.1.1 (c ⟨s.getD f.1.2.1 0, hi'.1⟩) (c ⟨s.getD f.1.2.2.1 0, hi'.2.1⟩) (c ⟨s.getD f.1.2.2.2 0, hi'.2.2⟩) ↔ f.2 = true := hc _ m hi'
    rw [pl _ hi.1 hi'.1, pl _ hi.2.1 hi'.2.1, pl _ hi.2.2 hi'.2.2] at this
    exact this
  · obtain ⟨md, C⟩ := raw_closed w.reg w.unc p.2 hd
    obtain ⟨D, P, x, hx, e⟩ := exists_patF w.reg w.unc ((finite_range d).insert _) C
    have mx := (copF_closed w.reg w.unc P.full P.2 hx).1
    have ex (a : Fin p.1.1) : ∃ i : Fin D.1, x i = d a := by
      have : d a ∈ range x := by rw [e]; exact .inr ⟨a, rfl⟩
      exact this
    choose ix hix using ex
    have gt (a : ℕ) (ha : a < p.1.1) : (List.ofFn fun a => (ix a).1).getD a 0 = (ix ⟨a, ha⟩).1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using ha)]; simp
    refine ⟨(⟨D, P⟩, List.ofFn fun a => (ix a).1), mem_refs.mpr ⟨?_, ⟨by simp, fun a ha => ?_⟩, fun f hf hi => ?_⟩, x, d, hx, ⟨by simp [fro], fun a => ⟨ix a, ?_, hix a⟩⟩, le_rfl⟩
    · have c1 : (range x).ncard = D.1 := by rw [← image_univ, ncard_image_of_injective _ mx.injective, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      have c2 : (range d).ncard = p.1.1 := by rw [← image_univ, ncard_image_of_injective _ md.injective, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      have := ncard_insert_le (ptx w.reg w.unc [[fn 0]]) (range d)
      rw [← e, c1, c2] at this
      change D.1 < p.1.1 + 2
      omega
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
      exact (ix i).2
    · rw [gt _ hi.1, gt _ hi.2.1, gt _ hi.2.2]
      have hc : In D.1 (f.1.1, (ix ⟨_, hi.1⟩).1, (ix ⟨_, hi.2.1⟩).1, (ix ⟨_, hi.2.2⟩).1) := ⟨(ix _).2, (ix _).2, (ix _).2⟩
      obtain ⟨σ, m⟩ := P.full (f.1.1, (ix ⟨_, hi.1⟩).1, (ix ⟨_, hi.2.1⟩).1, (ix ⟨_, hi.2.2⟩).1) (p.2.1 f hf).1 hc
      have k := hx _ m hc
      have k' := hd f hf hi
      rw [← hix, ← hix, ← hix] at k'
      have : σ = f.2 := Bool.eq_iff_iff.mpr (k.symm.trans k')
      rw [← this]; exact m
    · have ha : a.1 < p.1.1 := a.2
      rw [List.getElem?_eq_getElem (by simpa using ha)]; simp

/-- **The second score**, in every world: every copy is above a minimal copy, there are finitely many minimal copies, and names of them are computed from the pattern. -/
theorem fro_front (w : Iterate.{u, v}) : fro.Front w := (fro_refines w).front_passes refs_primrec.to_comp frl_passes

/-- **So this level does not pass the first score**, but it has the second score in every world and the part "recover". -/
theorem fro_not_passes : ¬ (fro.{u, v}).Passes := fun H => by
  let W : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, ULift.{v} (Fin 2)⟩
  exact fro_not_least W (i := ULift.up 0) (j := ULift.up 1) (show (0 : Fin 2) < 1 by decide) (H.2.1 W)

end LogicUnity.CrossRepo.MainBench

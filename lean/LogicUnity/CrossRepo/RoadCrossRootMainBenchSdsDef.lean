import LogicUnity.CrossRepo.RoadCrossRootMainMeasSdsProg
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFrlSub

/-!
# The level of closed sets with free letters and "same seed"

`sds`: points, worlds and embeddings are those of `frl`: the iterates of (order, +, ·) on a regular uncountable θ along all well-orders, and the maps `Move`. The patterns
are the patterns `CPs` of the finite closed sets, now with the relation 7, "x and y are letters with the same seed" (`Sm`, said on points through the powers by marks).

* `sds_occurs`: **a pattern occurs iff the world has infinitely many seeds or at least `nS D`.** `sds_count`: every number is the number of some pattern.
* `sds_passes`: **the first score**, for all worlds. `sds_rep`: the representation theorem. `sds_common`, `sds_lang`, `sds_few`, `sds_types`, `sds_lies`.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasPcl (px px_eq Tru Fu tup cr op cr_op G Mono G_nlt)
open LogicUnity.CrossRepo.MainMeasFrl
open LogicUnity.CrossRepo.MainMeasSds

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- The patterns of closed sets with free letters and "same seed". -/
abbrev SPat : Type := {D : Dat // CPs D}

instance : Primcodable SPat := Primcodable.subtype cps_primrec

set_option linter.checkUnivs false in
/-- **The level of closed sets with free letters and "same seed".** -/
noncomputable def sds : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := SPat
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (times w.reg w.unc).Iter w.I
  Copy D w x := CopS w.reg w.unc D.1 x
  Emb w w' g := Move w.reg w.unc w'.reg w'.unc g

/-! ### Occurrence -/

/-- **Every pattern has a copy in the world with the seeds ℕ.** -/
theorem cps_real {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {D : Dat} (P : CPs D) : ∃ y : Fin D.1 → (times r h).Iter ℕ, CopS r h D y := by
  have key : ∀ D' : Dat, D' = typS ((List.range D.1).map (nmS D)) → ∃ y : Fin D'.1 → (times r h).Iter ℕ, CopS r h D' y := by
    rintro _ rfl; exact ⟨_, tup_copS r h _⟩
  exact key D P.1

/-- **A pattern occurs iff the world has infinitely many seeds, or at least `nS D`.** -/
theorem sds_occurs (D : SPat) (w : Iterate.{u, v}) : sds.Occurs D w ↔ Infinite w.I ∨ nS D.1 ≤ Nat.card w.I := by
  obtain ⟨y, hy⟩ := cps_real w.reg w.unc D.2
  exact (occ_seeds w.reg w.unc w.reg w.unc D.2 hy).trans (sd_iff _)

theorem sds_occ (w : Iterate.{u, v}) : sds.Occ w := by
  classical
  by_cases i : Infinite w.I
  · exact computablePred_of (f := fun _ => true) (Computable.const true) fun D => iff_of_true rfl ((sds_occurs D w).mpr (.inl i))
  · refine computablePred_of (f := fun D : SPat => decide (nS D.1 < Nat.card w.I + 1)) ?_ fun D => decide_eq_true_iff.trans ?_
    · exact ((MainMeasMov.pr_lt (nS_primrec.comp (Primrec.subtype_val (hp := cps_primrec))) (Primrec.const (Nat.card w.I + 1))).decide).to_comp
    · rw [sds_occurs, Nat.lt_succ_iff]; exact (or_iff_right i).symm

/-! ### Comparison -/

/-- The terms of the names have numbers of classes. -/
theorem nmS_low (D : SPat) {a : ℕ} (ha : a < D.1.1) : ∀ t ∈ (nmS D.1 a).flatten, cr t.1 < nS D.1 + 1 := by
  obtain ⟨y, hy⟩ := cps_real.{0} (isRegular_succ (le_refl ℵ₀)) (Order.lt_succ _) D.2
  obtain ⟨⟨o, Q⟩, wi⟩ := D.2.words _ _ hy
  intro t ht
  obtain ⟨L, hL, b, hb, rfl⟩ := mem_sub_fl.mp ht
  rw [tS, cr_op]; exact Q.cls_bd (wi a ha L hL b hb)

/-- An increasing choice of seeds keeps all facts of names. -/
theorem tss_G {J : Type v} [LinearOrder J] {g : ℕ → WithBot J} {R : ℕ} (m : Mono g R) (z : g 0 = ⊥) (p : 0 < R) (k : ℕ) {A B C : Tx ℕ} (a : ∀ t ∈ A.flatten, cr t.1 < R)
    (b : ∀ t ∈ B.flatten, cr t.1 < R) (c : ∀ t ∈ C.flatten, cr t.1 < R) : tss k (gx (G g) A) (gx (G g) B) (gx (G g) C) ↔ tss k A B C := by
  have mk (t : Nm ℕ) (ht : cr t.1 < R) (j : ℕ) : nf (G g t) = fn j ↔ nf t = fn j := by
    have : g (cr t.1) = ⊥ ↔ t.1 = none := by
      rw [← z, m.inj ht p]
      exact ⟨fun e => MainMeasPcl.cr_inj (o' := none) e, fun e => by rw [e]; rfl⟩
    constructor
    · intro e; exact Prod.ext (this.mp (congrArg (fun p : Nm J => p.1) e)) (congrArg (fun p : Nm J => p.2) e)
    · intro e; exact Prod.ext (this.mpr (congrArg (fun p : Nm ℕ => p.1) e)) (congrArg (fun p : Nm ℕ => p.2) e)
  have sd (a b : Nm ℕ) (ha : cr a.1 < R) (hb : cr b.1 < R) : (G g a).1 = (G g b).1 ↔ a.1 = b.1 := by
    change g (cr a.1) = g (cr b.1) ↔ _
    rw [m.inj ha hb]
    exact ⟨MainMeasPcl.cr_inj, fun e => by rw [e]⟩
  refine tss_gx (S := fun t => cr t.1 < R) (fun a b ha hb => G_nlt m ha hb) (fun a ha => mk a ha 0) (fun a b c ha hb hc => ?_) sd k a b c
  rw [pwn_iff, pwn_iff]
  exact exists_congr fun j => and_congr (mk b hb j) (and_congr (sd c a hc ha) Iff.rfl)

/-- The comparison of names. -/
def sdsTest (q : (SPat × ℕ) × (SPat × ℕ)) : Bool := !cmpx (nmS q.2.1.1 q.2.2) (nmS q.1.1.1 q.1.2)

theorem sdsTest_primrec : Primrec sdsTest := by
  have n : Primrec fun p : SPat × ℕ => nmS p.1.1 p.2 := nmS_primrec.comp ((Primrec.subtype_val (hp := cps_primrec)).comp Primrec.fst) Primrec.snd
  exact Primrec.not.comp ((cmpx_primrec Primrec.nat_lt).comp (n.comp Primrec.snd) (n.comp Primrec.fst))

/-- **`sdsTest` compares the points of the least copies, in all worlds.** -/
theorem sds_test (w : Iterate.{u, v}) : sds.Tests sdsTest w := by
  rintro D E ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g0, z0, low⟩ := MainMeasPcl.exists_low w.I
  obtain ⟨m, c, l⟩ := names_leastS w.reg w.unc D.2 z0 low hx
  obtain ⟨m', c', l'⟩ := names_leastS w.reg w.unc E.2 z0 low hy
  refine ⟨fun a : Fin D.1.1 => ptx w.reg w.unc (gx (G g0) (nmS D.1 a)), fun a : Fin E.1.1 => ptx w.reg w.unc (gx (G g0) (nmS E.1 a)), ⟨c, l⟩, ⟨c', l'⟩, fun i j => ?_⟩
  obtain ⟨R, mR, l1, l2⟩ : ∃ R, Mono g0 R ∧ nS D.1 + 1 ≤ R ∧ nS E.1 + 1 ≤ R := by
    rcases le_total (nS D.1 + 1) (nS E.1 + 1) with l | l
    exacts [⟨_, m', l, le_rfl⟩, ⟨_, m, le_rfl, l⟩]
  have a : ∀ t ∈ (nmS D.1 i).flatten, cr t.1 < R := fun t ht => (nmS_low D i.2 t ht).trans_le l1
  have b : ∀ t ∈ (nmS E.1 j).flatten, cr t.1 < R := fun t ht => (nmS_low E j.2 t ht).trans_le l2
  have key : cmpx (gx (G g0) (nmS E.1 j)) (gx (G g0) (nmS D.1 i)) = true ↔ cmpx (nmS E.1 j) (nmS D.1 i) = true := tss_G mR z0 (by omega) 0 b a a
  rw [cmpx_iff w.reg w.unc] at key
  change (!cmpx (nmS E.1 j) (nmS D.1 i)) = true ↔ ptx w.reg w.unc (gx (G g0) (nmS D.1 i)) ≤ ptx w.reg w.unc (gx (G g0) (nmS E.1 j))
  rw [← not_lt, key, Bool.not_eq_true', Bool.not_eq_true]

/-- **Least copies exist** for every pattern that occurs. -/
theorem sds_least (w : Iterate.{u, v}) (D : SPat) (H : sds.Occurs D w) : ∃ c, sds.LeastCopy D w c := by
  obtain ⟨c, -, l, -, -⟩ := sds_test w D D H H
  exact ⟨c, l⟩

/-- **One comparison of names for all worlds**, and it is primitive recursive. -/
theorem sds_uniform : (sds.{u, v}).Uniform := ⟨sdsTest, sdsTest_primrec.to_comp, sds_test⟩

/-! ### Recovery -/

/-- A finite tuple lies in a copy. -/
theorem in_copyS (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (f : S.Finite) :
    ∃ (D : SPat) (x : Fin D.1.1 → (times w.reg w.unc).Iter w.I), sds.Copy D w x ∧ S ⊆ range x := by
  obtain ⟨v, e, f', C, s, -⟩ := exists_hulf w.reg w.unc S f
  obtain ⟨D, P, x, hx, e⟩ := exists_patS w.reg w.unc f' C
  exact ⟨⟨D, P⟩, x, hx, e ▸ s⟩

/-- **A map that carries copies to copies keeps the eight relations.** -/
theorem carry_rels {w w' : Iterate.{u, v}} {g : (times w.reg w.unc).Iter w.I → (times w'.reg w'.unc).Iter w'.I} (H : sds.Carries w w' g) {k : ℕ} (hk : k < 8)
    (p q t : (times w.reg w.unc).Iter w.I) : rels w.reg w.unc k p q t ↔ rels w'.reg w'.unc k (g p) (g q) (g t) := by
  obtain ⟨D, x, hx, s⟩ := in_copyS w {p, q, t} (by simp)
  obtain ⟨a, rfl⟩ := s (show p ∈ _ by simp)
  obtain ⟨b, rfl⟩ := s (show q ∈ _ by simp)
  obtain ⟨c, rfl⟩ := s (show t ∈ _ by simp)
  have hc : In D.1.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
  obtain ⟨σ, m⟩ := D.2.full (k, a.1, b.1, c.1) hk hc
  exact (hx _ m hc).trans (H D x hx _ m hc).symm

/-- **Recovery**: the maps that carry copies to copies are exactly the maps given by a strictly increasing map of the seeds and exponents for each seed. -/
theorem sds_recover (w w' : Iterate.{u, v}) : sds.Recover w w' := by
  intro g
  constructor
  · intro H
    refine (move_iff w.reg w.unc w'.reg w'.unc g).mp ⟨fun p q t h => ?_, fun p q t h => ?_, fun p q t h => ?_⟩
    · exact (rels_relf w'.reg w'.unc (k := 1) (by norm_num) _ _ _).mp ((carry_rels H (k := 1) (by norm_num) p q t).mp ((rels_relf w.reg w.unc (by norm_num) _ _ _).mpr h))
    · exact (rels_relf w'.reg w'.unc (k := 2) (by norm_num) _ _ _).mp ((carry_rels H (k := 2) (by norm_num) p q t).mp ((rels_relf w.reg w.unc (by norm_num) _ _ _).mpr h))
    · exact (rels_relf w'.reg w'.unc (k := 6) (by norm_num) _ _ _).mp ((carry_rels H (k := 6) (by norm_num) p q t).mp ((rels_relf w.reg w.unc (by norm_num) _ _ _).mpr h))
  · intro H D x hx f hf hc
    exact (move_rels w.reg w.unc w'.reg w'.unc H f.1.1 _ _ _).trans (hx f hf hc)

/-- **The level passes the test**, for all regular uncountable θ and all well-orders of the indices. -/
theorem sds_passes : (sds.{u, v}).Passes := Level.passes_of sds_occ sds_uniform sds_recover

theorem sds_common : (sds.{u, v}).Common := fun w w' => by
  obtain ⟨W, g, g', ⟨σ, hσ, e⟩, ⟨σ', hσ', e'⟩⟩ := prd_common.{u, v} w w'
  exact ⟨W, g, g', shift_move w.reg w.unc W.reg W.unc hσ e, shift_move w'.reg w'.unc W.reg W.unc hσ' e'⟩

/-! ### Representation -/

/-- **The patterns represent exactly the finite closed sets**, all of them, up to isomorphism, and all of them occur in every world with
infinitely many seeds. -/
theorem sds_rep :
    (∀ (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)), S.Finite ∧ Cf w.reg w.unc S ↔ ∃ D : SPat, IsS w.reg w.unc D.1 S) ∧
    (∀ (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (D E : SPat), IsS w.reg w.unc D.1 S → IsS w.reg w.unc E.1 S → D = E) ∧
    (∀ (w w' : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (S' : Set ((times w'.reg w'.unc).Iter w'.I)) (D E : SPat),
      IsS w.reg w.unc D.1 S → IsS w'.reg w'.unc E.1 S' → (D = E ↔ IsoS w.reg w.unc w'.reg w'.unc S S')) ∧
    (∀ (w : Iterate.{u, v}) (D : SPat) (x : Fin D.1.1 → (times w.reg w.unc).Iter w.I), sds.Copy D w x → StrictMono x) ∧
    ∀ (w : Iterate.{u, v}) (D : SPat), Infinite w.I → sds.Occurs D w := by
  refine ⟨fun w S => ⟨fun ⟨f, c⟩ => ?_, ?_⟩, fun w S D E H H' => ?_, fun w w' S S' D E H H' => ?_, fun w D x hx => (copS_closed w.reg w.unc D.2 hx).1,
    fun w D i => (sds_occurs D w).mpr (.inl i)⟩
  · obtain ⟨D, P, H⟩ := exists_patS w.reg w.unc f c
    exact ⟨⟨D, P⟩, H⟩
  · rintro ⟨D, x, hx, rfl⟩
    exact ⟨finite_range x, (copS_closed w.reg w.unc D.2 hx).2⟩
  · exact Subtype.ext ((iso_iffS w.reg w.unc w.reg w.unc D.2 E.2 H H').mpr ⟨Equiv.refl _, fun _ _ _ _ _ => Iff.rfl⟩)
  · exact Subtype.ext_iff.trans (iso_iffS w.reg w.unc w'.reg w'.unc D.2 E.2 H H')

/-! ### Conditions B, F, C, W -/

/-- Eight symbols with three places. -/
abbrev sdsLang : Lang := ⟨Fin 8, fun _ => 3⟩

/-- **It is a level of a finite language**, with eight symbols. -/
theorem sds_lang : (sds.{u, v}).OfLang sdsLang := by
  refine ⟨fun (w : Iterate.{u, v}) (s : Fin 8) (y : Fin 3 → (times w.reg w.unc).Iter w.I) => rels w.reg w.unc s (y 0) (y 1) (y 2),
    fun _ => True, fun (D : SPat) (s : Fin 8) (x : Fin 3 → Fin D.1.1) => ((s.val, (x 0).val, (x 1).val, (x 2).val), true) ∈ D.1.2,
    fun (D : SPat) (s : Fin 8) (x : Fin 3 → Fin D.1.1) => ((s.val, (x 0).val, (x 1).val, (x 2).val), false) ∈ D.1.2,
    fun (D : SPat) (w : Iterate.{u, v}) (c : Fin D.1.1 → (times w.reg w.unc).Iter w.I) => ?_⟩
  constructor
  · intro H
    exact ⟨trivial, fun s x => ⟨fun m => (H _ m ⟨(x 0).2, (x 1).2, (x 2).2⟩).mpr rfl,
      fun m k => Bool.false_ne_true ((H _ m ⟨(x 0).2, (x 1).2, (x 2).2⟩).mp k)⟩⟩
  · rintro ⟨-, H⟩ ⟨⟨k, i, j, l⟩, b⟩ hf hc
    have k7 : k < 8 := (D.2.wf _ hf).1
    have := H ⟨k, k7⟩ ![⟨i, hc.1⟩, ⟨j, hc.2.1⟩, ⟨l, hc.2.2⟩]
    cases b
    · exact iff_of_false (this.2 hf) Bool.false_ne_true
    · exact iff_of_true (this.1 hf) rfl

/-- **Condition F.** -/
theorem sds_few : (sds.{u, v}).Few := sds_lang.few

/-- Tuples with the same facts look the same. -/
theorem same_rels {w w' : Iterate.{u, v}} {n : ℕ} {x : Fin n → (times w.reg w.unc).Iter w.I} {y : Fin n → (times w'.reg w'.unc).Iter w'.I}
    (H : ∀ k < 8, ∀ a b c, rels w.reg w.unc k (x a) (x b) (x c) ↔ rels w'.reg w'.unc k (y a) (y b) (y c)) : sds.Same (w := w) (w' := w') x y := fun D _ =>
  forall_congr' fun _ => forall_congr' fun hf => forall_congr' fun _ => iff_congr (H _ (D.2.wf _ hf).1 _ _ _) Iff.rfl

/-- Two copies of one pattern have the same facts. -/
theorem copies_rels (D : SPat) {w w' : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} {y : Fin D.1.1 → (times w'.reg w'.unc).Iter w'.I}
    (hx : sds.Copy D w x) (hy : sds.Copy D w' y) (k : ℕ) (hk : k < 8) (a b c : Fin D.1.1) :
    rels w.reg w.unc k (x a) (x b) (x c) ↔ rels w'.reg w'.unc k (y a) (y b) (y c) := by
  have hc : In D.1.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
  obtain ⟨σ, m⟩ := D.2.full (k, a.1, b.1, c.1) hk hc
  exact (hx _ m hc).trans (hy _ m hc).symm

/-- A tuple with the facts of a copy is a copy. -/
theorem copy_of_rels (D : SPat) {w w' : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} {y : Fin D.1.1 → (times w'.reg w'.unc).Iter w'.I}
    (hx : sds.Copy D w x) (H : ∀ k < 8, ∀ a b c, rels w.reg w.unc k (x a) (x b) (x c) ↔ rels w'.reg w'.unc k (y a) (y b) (y c)) : sds.Copy D w' y :=
  (same_rels H D id).mp hx

/-- **Condition B for closed sets**: every finite closed set is a copy of a pattern with as many points, and the pattern determines what its copies look like. -/
theorem sds_types (w : Iterate.{u, v}) (n : ℕ) (x : Fin n → (times w.reg w.unc).Iter w.I) (hx : StrictMono x) (C : Cf w.reg w.unc (range x)) :
    ∃ p : SPat, ∃ e : (sds.{u, v}).size p = n, sds.Copy p w (x ∘ Fin.cast e) ∧
      ∀ (w' : Iterate.{u, v}) (y : Fin n → (times w'.reg w'.unc).Iter w'.I), sds.Copy p w' (y ∘ Fin.cast e) → sds.Same (w := w) (w' := w') x y := by
  obtain ⟨D, P, z, hz, e⟩ := exists_patS w.reg w.unc (finite_range x) C
  have mz := (copS_closed w.reg w.unc P hz).1
  have l : D.1 = n := by
    have := Fintype.card_congr ((Equiv.ofInjective z mz.injective).trans ((Equiv.setCongr e).trans (Equiv.ofInjective x hx.injective).symm))
    simpa using this
  subst l
  obtain rfl : z = x := (mz.range_inj hx).mp e
  exact ⟨⟨D, P⟩, rfl, hz, fun w' y hy => same_rels (copies_rels ⟨D, P⟩ hz hy)⟩

/-- A copy has at least two points. -/
theorem two_ptsS (D : SPat) {w : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} (hx : sds.Copy D w x) : 2 ≤ D.1.1 := by
  have C := (copS_closed w.reg w.unc D.2 hx).2
  obtain ⟨a, ha⟩ := C.zero
  obtain ⟨b, hb⟩ := C.one
  have ne : a ≠ b := fun e => absurd (MainMeasPcl.nf_inj w.reg w.unc MainMeasPcl.Nf.nil (MainMeasPcl.Nf.one (L := []) rfl) (ha.symm.trans ((congrArg x e).trans hb))) (by simp)
  have := a.2
  have := b.2
  have : a.1 ≠ b.1 := fun e => ne (Fin.ext e)
  omega

/-- **B for all finite sets is false**: the set {0} is not a copy. -/
theorem sds_not_types : ¬ (sds.{u, v}).Types := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨p, e, c, -⟩ := H w 1 (fun _ => ptx w.reg w.unc []) one_pos (Subsingleton.strictMono _)
  have := two_ptsS p c
  have e : p.1.1 = 1 := e
  omega

theorem sds_not_omit : ¬ (sds.{u, v}).Omit := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨p, y, cy, -⟩ := in_copyS w ∅ finite_empty
  have two := two_ptsS p cy
  obtain ⟨q, e, K⟩ := H p 1 (fun _ => ⟨0, by change 0 < p.1.1; omega⟩) one_pos (Subsingleton.strictMono _)
  have := two_ptsS q (K w y cy)
  have e : q.1.1 = 1 := e
  omega

/-- **Every finite set lies in a copy of a pattern that determines what its copies look like.** -/
theorem sds_lies : (sds.{u, v}).Lies := by
  intro w n x _
  obtain ⟨D, y, hy, s⟩ := in_copyS w (range x) (finite_range x)
  choose c hc using fun a => s ⟨a, rfl⟩
  exact ⟨D, y, c, hy, funext fun a => (hc a).symm, fun w' z hz => same_rels (copies_rels D hy hz)⟩

/-! ### The number of seeds -/

/-- Letters of a copy that have pairwise not the same seed, one of them ω: there is one seed for each of the others. -/
theorem seeds_inj {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J] [Finite J] {n : ℕ} {x : Fin (n+1) → (times r h).Iter J}
    (l : ∀ a, IndA r h (x a) ∧ IndM r h (x a)) (ne : ∀ a b, a ≠ b → ¬ Sm r h (x a) (x b)) : n ≤ Nat.card J := by
  choose t _ ht using fun a => (letter_iff r h (x a)).mp (l a)
  have i : Function.Injective fun a => (t a).1 := fun a b e => by
    by_contra c
    refine ne a b c ?_
    rw [ht a, ht b, sm_let]; exact e
  have := Nat.card_le_card_of_injective _ i
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Finite.card_option] at this
  omega

/-- ω and the first n seeds. -/
def tn (n a : ℕ) : Nm (ULift.{v} (Fin n)) := if c : a - 3 < n ∧ 3 ≤ a then (some ⟨⟨a - 3, c.1⟩⟩, []) else fn 0

theorem tn_up (n : ℕ) : Up (tn.{v} n) (n+3) := by
  refine ⟨fun a _ => by unfold tn; split_ifs <;> rfl, fun a b ha hb k => ?_⟩
  unfold S5 at ha hb
  have cb : b - 3 < n ∧ 3 ≤ b := by omega
  unfold tn
  rw [dif_pos cb]
  split_ifs with ca
  · rw [MainMeasExp.nlt_iff]
    refine .inl ?_
    change a - 3 < b - 3
    omega
  · rfl

/-- **Every number is the number of seeds of some pattern**: n seeds and ω. It occurs exactly in the worlds with at least n seeds. -/
theorem sds_count (n : ℕ) : ∃ D : SPat, nS D.1 = n ∧ ∀ w : Iterate.{u, v}, sds.Occurs D w ↔ Infinite w.I ∨ n ≤ Nat.card w.I := by
  let mk (n : ℕ) : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, ULift.{v} (Fin n)⟩
  have card (n : ℕ) : Nat.card (mk n).I = n := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin n)
  have fin (n : ℕ) : Finite (mk n).I := inferInstanceAs (Finite (ULift (Fin n)))
  let W := mk n
  have U := tn_up.{v} n
  obtain ⟨D, e, hx, -⟩ := sds_types W (n+3) _ (tw_mono W.reg W.unc U) (tw_cf W.reg W.unc U (by omega) (by simp [tn]))
  have hD : nS D.1 = n := by
    refine le_antisymm ?_ ?_
    · have := ((sds_occurs D W).mp ⟨_, hx⟩).resolve_left (not_infinite_iff_finite.mpr (fin n))
      rwa [card] at this
    · obtain ⟨y, hy⟩ := (sds_occurs D (mk (nS D.1))).mpr (.inr (card _).ge)
      let s (a : Fin (n+1)) : Fin D.1.1 := Fin.cast e.symm ⟨a.1 + 2, by omega⟩
      have T := fun k hk a b c => (copies_rels D (w := W) (w' := mk (nS D.1)) hx hy k hk (s a) (s b) (s c))
      have sx (a : Fin (n+1)) : tw W.reg W.unc (n+3) (tn n) (Fin.cast e (s a)) = ptx W.reg W.unc [[tn n (a.1+2)]] := tw_let W.reg W.unc (a := ⟨a.1+2, by omega⟩) (Nat.le_add_left _ _)
      have := fin (nS D.1)
      have := seeds_inj (mk (nS D.1)).reg (mk (nS D.1)).unc (x := fun a => y (s a)) (fun a => ⟨?_, ?_⟩) fun a b ne q => ?_
      · rwa [card] at this
      · refine (T 3 (by norm_num) a a a).mp ?_
        change IndA W.reg W.unc (tw W.reg W.unc (n+3) (tn n) (Fin.cast e (s a)))
        rw [sx]; exact indA_one _ _ _
      · refine (T 4 (by norm_num) a a a).mp ?_
        change IndM W.reg W.unc (tw W.reg W.unc (n+3) (tn n) (Fin.cast e (s a)))
        rw [sx]; exact indM_let _ _ _
      · have q : Sm W.reg W.unc (tw W.reg W.unc (n+3) (tn n) (Fin.cast e (s a))) (tw W.reg W.unc (n+3) (tn n) (Fin.cast e (s b))) := (T 7 (by norm_num) a b b).mpr q
        rw [sx, sx, sm_let] at q
        have ab : a.1 ≠ b.1 := fun k => ne (Fin.ext k)
        have := a.2
        have := b.2
        unfold tn at q
        split_ifs at q with c1 c2 c2
        · have q : a.1 + 2 - 3 = b.1 + 2 - 3 := by simpa using q
          omega
        · exact Option.some_ne_none _ q
        · exact Option.some_ne_none _ q.symm
        · omega
  exact ⟨D, hD, fun w => by rw [sds_occurs, hD]⟩

/-- **What a world shows of its seeds is only their number, up to "infinitely many"**: all patterns of w occur in w' iff w' has infinitely many seeds, or w has finitely many
and w' has at least as many. -/
theorem sds_shows (w w' : Iterate.{u, v}) : (∀ D, sds.Occurs D w → sds.Occurs D w') ↔ (Infinite w'.I ∨ (Finite w.I ∧ Nat.card w.I ≤ Nat.card w'.I)) := by
  constructor
  · intro H
    by_cases i : Infinite w'.I
    · exact .inl i
    refine .inr ?_
    by_cases f : Finite w.I
    · obtain ⟨D, -, hD⟩ := sds_count.{u, v} (Nat.card w.I)
      exact ⟨f, ((hD w').mp (H D ((hD w).mpr (.inr le_rfl)))).resolve_left i⟩
    · obtain ⟨D, -, hD⟩ := sds_count.{u, v} (Nat.card w'.I + 1)
      have := ((hD w').mp (H D ((hD w).mpr (.inl (not_finite_iff_infinite.mp f))))).resolve_left i
      omega
  · rintro (i | ⟨f, l⟩) D k
    · exact (sds_occurs D w').mpr (.inl i)
    · exact (sds_occurs D w').mpr (.inr ((((sds_occurs D w).mp k).resolve_left (not_infinite_iff_finite.mpr f)).trans l))

end LogicUnity.CrossRepo.MainBench

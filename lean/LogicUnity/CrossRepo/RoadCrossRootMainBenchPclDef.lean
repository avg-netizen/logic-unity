import LogicUnity.CrossRepo.RoadCrossRootMainMeasPclProg
import LogicUnity.CrossRepo.RoadCrossRootMainBenchPrdConst

/-!
# The level of closed sets with order, sums and products

`pcl`: points, worlds and embeddings are those of `prd`: the iterates of (order, +, ·) on a regular uncountable θ along all well-orders. The patterns are the
patterns `CP` of the finite closed sets of `MainMeasPclDef`. Six of the seven relations are those of `prd`; the relation 5 is "x is a closed letter".

* `pcl_rep`: **the representation theorem**: the copies are exactly the finite closed sets; each closed set is a copy of exactly one pattern; two closed sets, in
  any two worlds, are copies of one pattern if and only if they are isomorphic.
* `pcl_passes`: **the first score**, for all worlds. `pcl_common`, `pcl_lang`.
* `pcl_few`: condition F. `pcl_types`: condition B for closed sets. `pcl_not_types`, `pcl_not_omit`: for all finite sets both are false, because a copy has at least
  the points 0 and 1. `pcl_lies`: every finite set lies in a copy of a pattern, and the pattern determines what its copies look like.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasPcl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- The patterns of closed sets. -/
abbrev LPat : Type := {D : Dat // MainMeasPcl.CP D}

instance : Primcodable LPat := Primcodable.subtype MainMeasPcl.cp_primrec

set_option linter.checkUnivs false in
/-- **The level of closed sets with order, sums and products.** -/
noncomputable def pcl : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := LPat
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (times w.reg w.unc).Iter w.I
  Copy D w x := CopR w.reg w.unc D.1 x
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ N, g (ptx w.reg w.unc N) = ptx w'.reg w'.unc (rnx σ N)

/-! ### Occurrence -/

/-- There are R closed letters. -/
def Bd (J : Type v) [LinearOrder J] (R : ℕ) : Prop := ∃ g : ℕ → WithBot J, Mono g R

/-- **A pattern occurs iff the world has as many closed letters.** -/
theorem occ_bd {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J] [WellFoundedLT J] {D : Dat} (P : MainMeasPcl.CP D) :
    (∃ x : Fin D.1 → (times r h).Iter J, CopR r h D x) ↔ Bd J (nc D) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, m, -⟩ := (cop_char r h P x).mp hx
    exact ⟨g, m⟩
  · rintro ⟨g, m⟩
    obtain ⟨g0, z0, low⟩ := exists_low J
    exact ⟨_, (cop_char r h P _).mpr ⟨g0, (low g _ m).1, fun _ => z0, rfl⟩⟩

theorem pcl_occ (w : Iterate.{u, v}) : pcl.Occ w := by
  classical
  have down {R R' : ℕ} (l : R' ≤ R) : Bd w.I R → Bd w.I R' := fun ⟨g, m⟩ => ⟨g, fun a b k hb => m a b k (hb.trans_le l)⟩
  have nd : Computable fun D : LPat => nc D.1 := (nc_primrec.comp (Primrec.subtype_val (hp := MainMeasPcl.cp_primrec))).to_comp
  have key (D : LPat) : pcl.Occurs D w ↔ Bd w.I (nc D.1) := occ_bd w.reg w.unc D.2
  by_cases all : ∀ R, Bd w.I R
  · exact computablePred_of (f := fun _ => true) (Computable.const true) fun D => iff_of_true rfl ((key D).mpr (all _))
  · push Not at all
    let N := Nat.find all
    have hN (R : ℕ) : Bd w.I R ↔ R < N := by
      constructor
      · intro b; by_contra c; exact Nat.find_spec all (down (not_lt.mp c) b)
      · intro l; exact not_not.mp (Nat.find_min all l)
    refine computablePred_of (f := fun D : LPat => decide (nc D.1 < N)) ?_ fun D => decide_eq_true_iff.trans ((hN _).symm.trans (key D).symm)
    exact ((MainMeasMov.pr_lt (nc_primrec.comp (Primrec.subtype_val (hp := MainMeasPcl.cp_primrec))) (Primrec.const N)).decide).to_comp

/-! ### Comparison -/

/-- The comparison of names. -/
def pclTest (q : (LPat × ℕ) × (LPat × ℕ)) : Bool := !cmpx (nm q.2.1.1 q.2.2) (nm q.1.1.1 q.1.2)

theorem pclTest_primrec : Primrec pclTest := by
  have n : Primrec fun p : LPat × ℕ => nm p.1.1 p.2 := nm_primrec.comp ((Primrec.subtype_val (hp := MainMeasPcl.cp_primrec)).comp Primrec.fst) Primrec.snd
  exact Primrec.not.comp ((cmpx_primrec Primrec.nat_lt).comp (n.comp Primrec.snd) (n.comp Primrec.fst))

/-- **`pclTest` compares the points of the least copies, in all worlds.** -/
theorem pcl_test (w : Iterate.{u, v}) : pcl.Tests pclTest w := by
  rintro D E ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g0, z0, low⟩ := exists_low w.I
  obtain ⟨m, c, l⟩ := least_copy w.reg w.unc D.2 z0 low hx
  obtain ⟨m', c', l'⟩ := least_copy w.reg w.unc E.2 z0 low hy
  refine ⟨fun a : Fin D.1.1 => ptx w.reg w.unc (gx (G g0) (nm D.1 a)), fun a : Fin E.1.1 => ptx w.reg w.unc (gx (G g0) (nm E.1 a)), ⟨c, l⟩, ⟨c', l'⟩, fun i j => ?_⟩
  obtain ⟨R, mR, l1, l2⟩ : ∃ R, Mono g0 R ∧ nc D.1 ≤ R ∧ nc E.1 ≤ R := by
    rcases le_total (nc D.1) (nc E.1) with l | l
    exacts [⟨_, m', l, le_rfl⟩, ⟨_, m, le_rfl, l⟩]
  have a : Us g0 R (nm D.1 i) := fun t ht => ⟨(nm_low_nc D.2 i i.2 t ht).trans_le l1, fun _ => z0⟩
  have b : Us g0 R (nm E.1 j) := fun t ht => ⟨(nm_low_nc E.2 j j.2 t ht).trans_le l2, fun _ => z0⟩
  have key : cmpx (gx (G g0) (nm E.1 j)) (gx (G g0) (nm D.1 i)) = true ↔ cmpx (nm E.1 j) (nm D.1 i) = true := tsx_G mR 0 b a a
  rw [cmpx_iff w.reg w.unc] at key
  change (!cmpx (nm E.1 j) (nm D.1 i)) = true ↔ ptx w.reg w.unc (gx (G g0) (nm D.1 i)) ≤ ptx w.reg w.unc (gx (G g0) (nm E.1 j))
  rw [← not_lt, key, Bool.not_eq_true', Bool.not_eq_true]

/-- **One comparison of names for all worlds**, and it is primitive recursive. -/
theorem pcl_uniform : (pcl.{u, v}).Uniform := ⟨pclTest, pclTest_primrec.to_comp, pcl_test⟩

/-! ### Recovery -/

/-- A finite tuple lies in a copy. -/
theorem in_copy (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (f : S.Finite) :
    ∃ (D : LPat) (x : Fin D.1.1 → (times w.reg w.unc).Iter w.I), pcl.Copy D w x ∧ S ⊆ range x := by
  obtain ⟨T, s, T', C, -⟩ : ∃ T : Set ((times w.reg w.unc).Iter w.I), S ⊆ T ∧ T.Finite ∧ Cl w.reg w.unc T ∧ True := by
    obtain ⟨v, e, -, -, s, -⟩ := exists_hull w.reg w.unc S f
    exact ⟨_, s, ptS_finite w.reg w.unc _, hull_cl w.reg w.unc v, trivial⟩
  obtain ⟨D, P, x, hx, rfl⟩ := exists_pat w.reg w.unc T' C
  exact ⟨⟨D, P⟩, x, hx, s⟩

/-- **A map that carries copies to copies keeps the seven relations.** -/
theorem carry_rel {w w' : Iterate.{u, v}} {g : (times w.reg w.unc).Iter w.I → (times w'.reg w'.unc).Iter w'.I} (H : pcl.Carries w w' g) {k : ℕ} (hk : k < 7)
    (p q t : (times w.reg w.unc).Iter w.I) : rel w.reg w.unc k p q t ↔ rel w'.reg w'.unc k (g p) (g q) (g t) := by
  obtain ⟨D, x, hx, s⟩ := in_copy w {p, q, t} (by simp)
  obtain ⟨a, rfl⟩ := s (show p ∈ _ by simp)
  obtain ⟨b, rfl⟩ := s (show q ∈ _ by simp)
  obtain ⟨c, rfl⟩ := s (show t ∈ _ by simp)
  have hc : In D.1.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
  obtain ⟨σ, m⟩ := D.2.full (k, a.1, b.1, c.1) hk hc
  exact (hx _ m hc).trans (H D x hx _ m hc).symm

/-- Embeddings carry copies to copies. -/
theorem emb_copy {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]
    {σ : I → J} (hσ : StrictMono σ) {g : (times r h).Iter I → (times r' h').Iter J} (e : ∀ N, g (ptx r h N) = ptx r' h' (rnx σ N)) {D : Dat} (P : MainMeasPcl.CP D)
    {x : Fin D.1 → (times r h).Iter I} (hx : CopR r h D x) : CopR r' h' D (g ∘ x) := by
  obtain ⟨f, m, z, rfl⟩ := (cop_char r h P x).mp hx
  refine (cop_char r' h' P _).mpr ⟨fun k => (f k).map σ, fun a b l lb => ?_, fun p => ?_, funext fun a => ?_⟩
  · exact hσ.withBot_map (m a b l lb)
  · change (f 0).map σ = ⊥
    rw [z p]; rfl
  · rw [Function.comp_apply, e]
    refine congrArg (ptx r' h') ?_
    unfold rnx gx
    rw [List.map_map]
    refine List.map_congr_left fun L _ => ?_
    rw [Function.comp_apply, List.map_map]; rfl

/-- **Recovery**: the maps that carry copies to copies are the embeddings. -/
theorem pcl_recover (w w' : Iterate.{u, v}) : pcl.Recover w w' := by
  intro g
  constructor
  · intro H
    refine (four_iff w.reg w.unc w'.reg w'.unc g).mp ⟨fun p q t => (carry_rel H (k := 1) (by norm_num) p q t).mp, fun p q t => (carry_rel H (k := 2) (by norm_num) p q t).mp,
      fun p q t => (carry_rel H (k := 6) (by norm_num) p q t).mp, fun p a m c => ((carry_rel H (k := 5) (by norm_num) p p p).mp ⟨a, m, c⟩).2.2⟩
  · rintro ⟨σ, hσ, e⟩ D x hx
    exact emb_copy w.reg w.unc w'.reg w'.unc hσ e D.2 hx

/-- **The level of closed sets with order, sums and products passes the test**, for all regular uncountable θ and all well-orders of the indices. -/
theorem pcl_passes : (pcl.{u, v}).Passes := Level.passes_of pcl_occ pcl_uniform pcl_recover

theorem pcl_common : (pcl.{u, v}).Common := prd_common

/-! ### Representation -/

/-- **The patterns represent exactly the finite closed sets**, all of them, up to isomorphism. -/
theorem pcl_rep :
    (∀ (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)), S.Finite ∧ Cl w.reg w.unc S ↔ ∃ D : LPat, Is w.reg w.unc D.1 S) ∧
    (∀ (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (D E : LPat), Is w.reg w.unc D.1 S → Is w.reg w.unc E.1 S → D = E) ∧
    (∀ (w w' : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (S' : Set ((times w'.reg w'.unc).Iter w'.I)) (D E : LPat),
      Is w.reg w.unc D.1 S → Is w'.reg w'.unc E.1 S' → (D = E ↔ Iso w.reg w.unc w'.reg w'.unc S S')) ∧
    (∀ (w : Iterate.{u, v}) (D : LPat) (x : Fin D.1.1 → (times w.reg w.unc).Iter w.I), pcl.Copy D w x → StrictMono x) ∧
    ∀ (w : Iterate.{u, v}) (D : LPat), Infinite w.I → pcl.Occurs D w := by
  refine ⟨fun w S => ⟨fun ⟨f, c⟩ => ?_, ?_⟩, fun w S D E H H' => ?_, fun w w' S S' D E H H' => ?_, fun w D x hx => (copy_closed w.reg w.unc D.2.full D.2.2 hx).1, ?_⟩
  · obtain ⟨D, P, H⟩ := exists_pat w.reg w.unc f c
    exact ⟨⟨D, P⟩, H⟩
  · rintro ⟨D, x, hx, rfl⟩
    exact ⟨finite_range x, (copy_closed w.reg w.unc D.2.full D.2.2 hx).2⟩
  · exact Subtype.ext ((iso_iff w.reg w.unc w.reg w.unc D.2 E.2 H H').mpr ⟨Equiv.refl _, fun _ _ _ _ => Iff.rfl⟩)
  · exact Subtype.ext_iff.trans (iso_iff w.reg w.unc w'.reg w'.unc D.2 E.2 H H')
  · intro w D inf
    obtain ⟨en, hen⟩ := MainMeasExp.exists_first (J := w.I)
    have es := First.strict hen
    refine (occ_bd w.reg w.unc D.2).mpr ⟨fun k => if k = 0 then ⊥ else (en (k-1) : WithBot w.I), fun a b l _ => ?_⟩
    simp only [if_neg (show b ≠ 0 by omega)]
    split_ifs with c
    · exact WithBot.bot_lt_coe _
    · exact WithBot.coe_lt_coe.mpr (es (by omega))

/-! ### Conditions B, F, C, W -/

/-- **It is a level of a finite language**, with seven symbols. -/
theorem pcl_lang : (pcl.{u, v}).OfLang prdLang := by
  refine ⟨fun (w : Iterate.{u, v}) (s : Fin 7) (y : Fin 3 → (times w.reg w.unc).Iter w.I) => rel w.reg w.unc s (y 0) (y 1) (y 2),
    fun _ => True, fun (D : LPat) (s : Fin 7) (x : Fin 3 → Fin D.1.1) => ((s.val, (x 0).val, (x 1).val, (x 2).val), true) ∈ D.1.2,
    fun (D : LPat) (s : Fin 7) (x : Fin 3 → Fin D.1.1) => ((s.val, (x 0).val, (x 1).val, (x 2).val), false) ∈ D.1.2,
    fun (D : LPat) (w : Iterate.{u, v}) (c : Fin D.1.1 → (times w.reg w.unc).Iter w.I) => ?_⟩
  constructor
  · intro H
    exact ⟨trivial, fun s x => ⟨fun m => (H _ m ⟨(x 0).2, (x 1).2, (x 2).2⟩).mpr rfl,
      fun m k => Bool.false_ne_true ((H _ m ⟨(x 0).2, (x 1).2, (x 2).2⟩).mp k)⟩⟩
  · rintro ⟨-, H⟩ ⟨⟨k, i, j, l⟩, b⟩ hf hc
    have k7 : k < 7 := by
      have := hf
      rw [D.2.1] at this
      exact (mem_typN.mp this).1.1
    have := H ⟨k, k7⟩ ![⟨i, hc.1⟩, ⟨j, hc.2.1⟩, ⟨l, hc.2.2⟩]
    cases b
    · exact iff_of_false (this.2 hf) Bool.false_ne_true
    · exact iff_of_true (this.1 hf) rfl

/-- **Condition F.** -/
theorem pcl_few : (pcl.{u, v}).Few := pcl_lang.few

/-- Tuples with the same facts look the same. -/
theorem same_rel {w w' : Iterate.{u, v}} {n : ℕ} {x : Fin n → (times w.reg w.unc).Iter w.I} {y : Fin n → (times w'.reg w'.unc).Iter w'.I}
    (H : ∀ k < 7, ∀ a b c, rel w.reg w.unc k (x a) (x b) (x c) ↔ rel w'.reg w'.unc k (y a) (y b) (y c)) : pcl.Same (w := w) (w' := w') x y := fun D s => by
  refine forall_congr' fun f => forall_congr' fun hf => forall_congr' fun hc => iff_congr (H _ ?_ _ _ _) Iff.rfl
  have := hf
  rw [D.2.1] at this
  exact (mem_typN.mp this).1.1

/-- Two copies of one pattern have the same facts. -/
theorem copies_rel (D : LPat) {w w' : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} {y : Fin D.1.1 → (times w'.reg w'.unc).Iter w'.I}
    (hx : pcl.Copy D w x) (hy : pcl.Copy D w' y) (k : ℕ) (hk : k < 7) (a b c : Fin D.1.1) :
    rel w.reg w.unc k (x a) (x b) (x c) ↔ rel w'.reg w'.unc k (y a) (y b) (y c) := by
  have hc : In D.1.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
  obtain ⟨σ, m⟩ := D.2.full (k, a.1, b.1, c.1) hk hc
  exact (hx _ m hc).trans (hy _ m hc).symm

/-- **Condition B for closed sets**: every finite closed set is a copy of a pattern with as many points, and the pattern determines what its copies look like. -/
theorem pcl_types (w : Iterate.{u, v}) (n : ℕ) (x : Fin n → (times w.reg w.unc).Iter w.I) (hx : StrictMono x) (C : Cl w.reg w.unc (range x)) :
    ∃ p : LPat, ∃ e : (pcl.{u, v}).size p = n, pcl.Copy p w (x ∘ Fin.cast e) ∧
      ∀ (w' : Iterate.{u, v}) (y : Fin n → (times w'.reg w'.unc).Iter w'.I), pcl.Copy p w' (y ∘ Fin.cast e) → pcl.Same (w := w) (w' := w') x y := by
  obtain ⟨D, P, z, hz, e⟩ := exists_pat w.reg w.unc (finite_range x) C
  have mz := (copy_closed w.reg w.unc P.full P.2 hz).1
  have l : D.1 = n := by
    have := Fintype.card_congr ((Equiv.ofInjective z mz.injective).trans ((Equiv.setCongr e).trans (Equiv.ofInjective x hx.injective).symm))
    simpa using this
  subst l
  obtain rfl : z = x := (mz.range_inj hx).mp e
  exact ⟨⟨D, P⟩, rfl, hz, fun w' y hy => same_rel (copies_rel ⟨D, P⟩ hz hy)⟩

/-- A copy has at least two points. -/
theorem two_pts (D : LPat) {w : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} (hx : pcl.Copy D w x) : 2 ≤ D.1.1 := by
  have C := (copy_closed w.reg w.unc D.2.full D.2.2 hx).2
  obtain ⟨a, ha⟩ := C.zero
  obtain ⟨b, hb⟩ := C.one
  have ne : a ≠ b := fun e => absurd (nf_inj w.reg w.unc Nf.nil (Nf.one (L := []) rfl) (ha.symm.trans ((congrArg x e).trans hb))) (by simp)
  have := a.2
  have := b.2
  have : a.1 ≠ b.1 := fun e => ne (Fin.ext e)
  omega

/-- **B for all finite sets is false**: the set {0} is not a copy. -/
theorem pcl_not_types : ¬ (pcl.{u, v}).Types := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨p, e, c, -⟩ := H w 1 (fun _ => ptx w.reg w.unc []) one_pos (Subsingleton.strictMono _)
  have := two_pts p c
  have e : p.1.1 = 1 := e
  omega

theorem pcl_not_omit : ¬ (pcl.{u, v}).Omit := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨p, y, cy, -⟩ := in_copy w ∅ finite_empty
  have two := two_pts p cy
  obtain ⟨q, e, K⟩ := H p 1 (fun _ => ⟨0, by change 0 < p.1.1; omega⟩) one_pos (Subsingleton.strictMono _)
  have := two_pts q (K w y cy)
  have e : q.1.1 = 1 := e
  omega

/-- **Every finite set lies in a copy of a pattern that determines what its copies look like.** -/
theorem pcl_lies : (pcl.{u, v}).Lies := by
  intro w n x _
  obtain ⟨D, y, hy, s⟩ := in_copy w (range x) (finite_range x)
  choose c hc using fun a => s ⟨a, rfl⟩
  exact ⟨D, y, c, hy, funext fun a => (hc a).symm, fun w' z hz => same_rel (copies_rel D hy hz)⟩

end LogicUnity.CrossRepo.MainBench

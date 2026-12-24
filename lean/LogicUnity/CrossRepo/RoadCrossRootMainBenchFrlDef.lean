import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlProg
import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlLeast
import LogicUnity.CrossRepo.RoadCrossRootMainBenchPclSub

/-!
# The level of closed sets with free letters

`frl`: points and worlds are those of `prd` and `pcl`: the iterates of (order, +, ·) on a regular uncountable θ along all well-orders. The patterns are the patterns
`CPf` of the finite closed sets of `MainMeasFrlDef`; the relation 5 is "x = ω". **The embeddings are the maps `Move`**, more than the renamings of the seeds: seed i goes
to the letter κ_(e i)^(ω^(u i)). They are defined by a formula; that they are the maps that carry copies to copies is a theorem (`frl_recover`), but the class was found
from the patterns, and its members are not embeddings between iterates in the sense of inner models.

* `frl_occ`: **every pattern occurs in every world**, also in the world without seeds. `frl_seedless`: the least copy has no seeds. So these patterns do not see the
  measure; only the embeddings do.
* `frl_passes`: **the first score**, for all worlds. `frl_rep`: the representation theorem. `frl_common`, `frl_lang`, `frl_few`, `frl_types`, `frl_lies`.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasPcl (px px_eq Tru Fu tup)
open LogicUnity.CrossRepo.MainMeasFrl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- The patterns of closed sets with free letters. -/
abbrev FPat : Type := {D : Dat // CPf D}

instance : Primcodable FPat := Primcodable.subtype cpf_primrec

set_option linter.checkUnivs false in
/-- **The level of closed sets with free letters.** -/
noncomputable def frl : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := FPat
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (times w.reg w.unc).Iter w.I
  Copy D w x := CopF w.reg w.unc D.1 x
  Emb w w' g := Move w.reg w.unc w'.reg w'.unc g

/-- The least copy. -/
noncomputable def lcF (D : FPat) (w : Iterate.{u, v}) (a : Fin D.1.1) : (times w.reg w.unc).Iter w.I := ptx w.reg w.unc (nmF w.I D.1 a)

/-- **The names give the least copy, in every world.** -/
theorem frl_least (D : FPat) (w : Iterate.{u, v}) : frl.LeastCopy D w (lcF D w) :=
  ⟨names_copy w.reg w.unc D.2, fun _ H => names_least w.reg w.unc D.2 H⟩

/-- **Every pattern occurs in every world**, also in the world without seeds. -/
theorem frl_occurs (D : FPat) (w : Iterate.{u, v}) : frl.Occurs D w := ⟨_, (frl_least D w).1⟩

theorem frl_occ (w : Iterate.{u, v}) : frl.Occ w := computablePred_of (f := fun _ => true) (Computable.const true) fun D => iff_of_true rfl (frl_occurs D w)

/-- Names without seeds, as images of names over the empty set. -/
theorem nmF_pe (J : Type v) (D : Dat) (a : ℕ) : nmF J D a = gx (kp (PEmpty.elim : PEmpty.{1} → J) fun _ => []) (nmF PEmpty.{1} D a) := by
  unfold nmF gx MainMeasPrd.sub
  rw [List.map_map]
  refine List.map_congr_left fun L _ => ?_
  rw [Function.comp_apply, List.map_map]; rfl

theorem cx_kp (J : Type v) (M : N0) (u : PEmpty.{1} → List ℕ) : gx (kp (PEmpty.elim : PEmpty.{1} → J) u) M = cx M J := by
  unfold gx cx rnx
  refine List.map_congr_left fun L _ => List.map_congr_left fun t _ => ?_
  obtain ⟨_ | i, l⟩ := t
  exacts [rfl, i.elim]

/-- **The least copies have no seeds.** -/
theorem frl_seedless (D : FPat) (a : ℕ) : ∃ M : N0, ∀ (w : Iterate.{u, v}), ptx w.reg w.unc (nmF w.I D.1 a) = ptx w.reg w.unc (cx M w.I) :=
  ⟨nmF PEmpty.{1} D.1 a, fun w => by rw [nmF_pe, cx_kp]⟩

/-! ### Comparison -/

/-- The comparison of names. -/
def frlTest (q : (FPat × ℕ) × (FPat × ℕ)) : Bool := !cmpx (nmF ℕ q.2.1.1 q.2.2) (nmF ℕ q.1.1.1 q.1.2)

theorem frlTest_primrec : Primrec frlTest := by
  have n : Primrec fun p : FPat × ℕ => nmF ℕ p.1.1 p.2 := nmF_primrec.comp ((Primrec.subtype_val (hp := cpf_primrec)).comp Primrec.fst) Primrec.snd
  exact Primrec.not.comp ((cmpx_primrec Primrec.nat_lt).comp (n.comp Primrec.snd) (n.comp Primrec.fst))

theorem cmp_all (J : Type v) [LinearOrder J] (D E : Dat) (a b : ℕ) :
    cmpx (nmF J E b) (nmF J D a) = true ↔ cmpx (nmF PEmpty.{1} E b) (nmF PEmpty.{1} D a) = true := by
  rw [nmF_pe J, nmF_pe J]
  exact kp_tsf (h := (PEmpty.elim : PEmpty.{1} → J)) (u := fun _ => []) (fun i => i.elim) 0 (nmF PEmpty.{1} E b) (nmF PEmpty.{1} D a) []

/-- **`frlTest` compares the points of the least copies, in all worlds.** -/
theorem frl_test (w : Iterate.{u, v}) : frl.Tests frlTest w := by
  intro D E _ _
  refine ⟨_, _, frl_least D w, frl_least E w, fun i j => ?_⟩
  change (!cmpx (nmF ℕ E.1 j) (nmF ℕ D.1 i)) = true ↔ ptx w.reg w.unc (nmF w.I D.1 i) ≤ ptx w.reg w.unc (nmF w.I E.1 j)
  rw [← not_lt, ← cmpx_iff w.reg w.unc, cmp_all w.I, ← cmp_all ℕ, Bool.not_eq_true', Bool.not_eq_true]

/-- **One comparison of names for all worlds**, and it is primitive recursive. -/
theorem frl_uniform : (frl.{u, v}).Uniform := ⟨frlTest, frlTest_primrec.to_comp, frl_test⟩

/-! ### Recovery -/

/-- A finite tuple lies in a copy. -/
theorem in_copyF (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (f : S.Finite) :
    ∃ (D : FPat) (x : Fin D.1.1 → (times w.reg w.unc).Iter w.I), frl.Copy D w x ∧ S ⊆ range x := by
  obtain ⟨v, e, f', C, s, -⟩ := exists_hulf w.reg w.unc S f
  obtain ⟨D, P, x, hx, e⟩ := exists_patF w.reg w.unc f' C
  exact ⟨⟨D, P⟩, x, hx, e ▸ s⟩

/-- **A map that carries copies to copies keeps the seven relations.** -/
theorem carry_relf {w w' : Iterate.{u, v}} {g : (times w.reg w.unc).Iter w.I → (times w'.reg w'.unc).Iter w'.I} (H : frl.Carries w w' g) {k : ℕ} (hk : k < 7)
    (p q t : (times w.reg w.unc).Iter w.I) : relf w.reg w.unc k p q t ↔ relf w'.reg w'.unc k (g p) (g q) (g t) := by
  obtain ⟨D, x, hx, s⟩ := in_copyF w {p, q, t} (by simp)
  obtain ⟨a, rfl⟩ := s (show p ∈ _ by simp)
  obtain ⟨b, rfl⟩ := s (show q ∈ _ by simp)
  obtain ⟨c, rfl⟩ := s (show t ∈ _ by simp)
  have hc : In D.1.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
  obtain ⟨σ, m⟩ := D.2.full (k, a.1, b.1, c.1) hk hc
  exact (hx _ m hc).trans (H D x hx _ m hc).symm

/-- **Recovery**: the maps that carry copies to copies are exactly the maps given by a strictly increasing map of the seeds and exponents for each seed. -/
theorem frl_recover (w w' : Iterate.{u, v}) : frl.Recover w w' := by
  intro g
  constructor
  · intro H
    exact (move_iff w.reg w.unc w'.reg w'.unc g).mp ⟨fun p q t => (carry_relf H (k := 1) (by norm_num) p q t).mp,
      fun p q t => (carry_relf H (k := 2) (by norm_num) p q t).mp, fun p q t => (carry_relf H (k := 6) (by norm_num) p q t).mp⟩
  · intro H D x hx f hf hc
    exact (move_relf w.reg w.unc w'.reg w'.unc H f.1.1 _ _ _).trans (hx f hf hc)

/-- **The level passes the test**, for all regular uncountable θ and all well-orders of the indices. -/
theorem frl_passes : (frl.{u, v}).Passes := Level.passes_of frl_occ frl_uniform frl_recover

theorem frl_common : (frl.{u, v}).Common := fun w w' => by
  obtain ⟨W, g, g', ⟨σ, hσ, e⟩, ⟨σ', hσ', e'⟩⟩ := prd_common.{u, v} w w'
  exact ⟨W, g, g', shift_move w.reg w.unc W.reg W.unc hσ e, shift_move w'.reg w'.unc W.reg W.unc hσ' e'⟩

/-! ### Representation -/

/-- **The patterns represent exactly the finite closed sets**, all of them, up to isomorphism, and all of them occur in every world. -/
theorem frl_rep :
    (∀ (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)), S.Finite ∧ Cf w.reg w.unc S ↔ ∃ D : FPat, IsF' w.reg w.unc D.1 S) ∧
    (∀ (w : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (D E : FPat), IsF' w.reg w.unc D.1 S → IsF' w.reg w.unc E.1 S → D = E) ∧
    (∀ (w w' : Iterate.{u, v}) (S : Set ((times w.reg w.unc).Iter w.I)) (S' : Set ((times w'.reg w'.unc).Iter w'.I)) (D E : FPat),
      IsF' w.reg w.unc D.1 S → IsF' w'.reg w'.unc E.1 S' → (D = E ↔ IsoF w.reg w.unc w'.reg w'.unc S S')) ∧
    (∀ (w : Iterate.{u, v}) (D : FPat) (x : Fin D.1.1 → (times w.reg w.unc).Iter w.I), frl.Copy D w x → StrictMono x) ∧
    ∀ (w : Iterate.{u, v}) (D : FPat), frl.Occurs D w := by
  refine ⟨fun w S => ⟨fun ⟨f, c⟩ => ?_, ?_⟩, fun w S D E H H' => ?_, fun w w' S S' D E H H' => ?_, fun w D x hx => (copF_closed w.reg w.unc D.2.full D.2.2 hx).1,
    fun w D => frl_occurs D w⟩
  · obtain ⟨D, P, H⟩ := exists_patF w.reg w.unc f c
    exact ⟨⟨D, P⟩, H⟩
  · rintro ⟨D, x, hx, rfl⟩
    exact ⟨finite_range x, (copF_closed w.reg w.unc D.2.full D.2.2 hx).2⟩
  · exact Subtype.ext ((iso_iffF w.reg w.unc w.reg w.unc D.2 E.2 H H').mpr ⟨Equiv.refl _, fun _ _ _ _ _ => Iff.rfl⟩)
  · exact Subtype.ext_iff.trans (iso_iffF w.reg w.unc w'.reg w'.unc D.2 E.2 H H')

/-! ### Conditions B, F, C, W -/

/-- **It is a level of a finite language**, with seven symbols. -/
theorem frl_lang : (frl.{u, v}).OfLang prdLang := by
  refine ⟨fun (w : Iterate.{u, v}) (s : Fin 7) (y : Fin 3 → (times w.reg w.unc).Iter w.I) => relf w.reg w.unc s (y 0) (y 1) (y 2),
    fun _ => True, fun (D : FPat) (s : Fin 7) (x : Fin 3 → Fin D.1.1) => ((s.val, (x 0).val, (x 1).val, (x 2).val), true) ∈ D.1.2,
    fun (D : FPat) (s : Fin 7) (x : Fin 3 → Fin D.1.1) => ((s.val, (x 0).val, (x 1).val, (x 2).val), false) ∈ D.1.2,
    fun (D : FPat) (w : Iterate.{u, v}) (c : Fin D.1.1 → (times w.reg w.unc).Iter w.I) => ?_⟩
  constructor
  · intro H
    exact ⟨trivial, fun s x => ⟨fun m => (H _ m ⟨(x 0).2, (x 1).2, (x 2).2⟩).mpr rfl,
      fun m k => Bool.false_ne_true ((H _ m ⟨(x 0).2, (x 1).2, (x 2).2⟩).mp k)⟩⟩
  · rintro ⟨-, H⟩ ⟨⟨k, i, j, l⟩, b⟩ hf hc
    have k7 : k < 7 := (D.2.wf _ hf).1
    have := H ⟨k, k7⟩ ![⟨i, hc.1⟩, ⟨j, hc.2.1⟩, ⟨l, hc.2.2⟩]
    cases b
    · exact iff_of_false (this.2 hf) Bool.false_ne_true
    · exact iff_of_true (this.1 hf) rfl

/-- **Condition F.** -/
theorem frl_few : (frl.{u, v}).Few := frl_lang.few

/-- Tuples with the same facts look the same. -/
theorem same_relf {w w' : Iterate.{u, v}} {n : ℕ} {x : Fin n → (times w.reg w.unc).Iter w.I} {y : Fin n → (times w'.reg w'.unc).Iter w'.I}
    (H : ∀ k < 7, ∀ a b c, relf w.reg w.unc k (x a) (x b) (x c) ↔ relf w'.reg w'.unc k (y a) (y b) (y c)) : frl.Same (w := w) (w' := w') x y := fun D _ =>
  forall_congr' fun _ => forall_congr' fun hf => forall_congr' fun _ => iff_congr (H _ (D.2.wf _ hf).1 _ _ _) Iff.rfl

/-- Two copies of one pattern have the same facts. -/
theorem copies_relf (D : FPat) {w w' : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} {y : Fin D.1.1 → (times w'.reg w'.unc).Iter w'.I}
    (hx : frl.Copy D w x) (hy : frl.Copy D w' y) (k : ℕ) (hk : k < 7) (a b c : Fin D.1.1) :
    relf w.reg w.unc k (x a) (x b) (x c) ↔ relf w'.reg w'.unc k (y a) (y b) (y c) := by
  have hc : In D.1.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
  obtain ⟨σ, m⟩ := D.2.full (k, a.1, b.1, c.1) hk hc
  exact (hx _ m hc).trans (hy _ m hc).symm

/-- A tuple with the facts of a copy is a copy. -/
theorem copy_of_relf (D : FPat) {w w' : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} {y : Fin D.1.1 → (times w'.reg w'.unc).Iter w'.I}
    (hx : frl.Copy D w x) (H : ∀ k < 7, ∀ a b c, relf w.reg w.unc k (x a) (x b) (x c) ↔ relf w'.reg w'.unc k (y a) (y b) (y c)) : frl.Copy D w' y :=
  (same_relf H D id).mp hx

/-- **Condition B for closed sets**: every finite closed set is a copy of a pattern with as many points, and the pattern determines what its copies look like. -/
theorem frl_types (w : Iterate.{u, v}) (n : ℕ) (x : Fin n → (times w.reg w.unc).Iter w.I) (hx : StrictMono x) (C : Cf w.reg w.unc (range x)) :
    ∃ p : FPat, ∃ e : (frl.{u, v}).size p = n, frl.Copy p w (x ∘ Fin.cast e) ∧
      ∀ (w' : Iterate.{u, v}) (y : Fin n → (times w'.reg w'.unc).Iter w'.I), frl.Copy p w' (y ∘ Fin.cast e) → frl.Same (w := w) (w' := w') x y := by
  obtain ⟨D, P, z, hz, e⟩ := exists_patF w.reg w.unc (finite_range x) C
  have mz := (copF_closed w.reg w.unc P.full P.2 hz).1
  have l : D.1 = n := by
    have := Fintype.card_congr ((Equiv.ofInjective z mz.injective).trans ((Equiv.setCongr e).trans (Equiv.ofInjective x hx.injective).symm))
    simpa using this
  subst l
  obtain rfl : z = x := (mz.range_inj hx).mp e
  exact ⟨⟨D, P⟩, rfl, hz, fun w' y hy => same_relf (copies_relf ⟨D, P⟩ hz hy)⟩

/-- A copy has at least two points. -/
theorem two_ptsF (D : FPat) {w : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} (hx : frl.Copy D w x) : 2 ≤ D.1.1 := by
  have C := (copF_closed w.reg w.unc D.2.full D.2.2 hx).2
  obtain ⟨a, ha⟩ := C.zero
  obtain ⟨b, hb⟩ := C.one
  have ne : a ≠ b := fun e => absurd (MainMeasPcl.nf_inj w.reg w.unc MainMeasPcl.Nf.nil (MainMeasPcl.Nf.one (L := []) rfl) (ha.symm.trans ((congrArg x e).trans hb))) (by simp)
  have := a.2
  have := b.2
  have : a.1 ≠ b.1 := fun e => ne (Fin.ext e)
  omega

/-- **B for all finite sets is false**: the set {0} is not a copy. -/
theorem frl_not_types : ¬ (frl.{u, v}).Types := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨p, e, c, -⟩ := H w 1 (fun _ => ptx w.reg w.unc []) one_pos (Subsingleton.strictMono _)
  have := two_ptsF p c
  have e : p.1.1 = 1 := e
  omega

theorem frl_not_omit : ¬ (frl.{u, v}).Omit := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨p, y, cy, -⟩ := in_copyF w ∅ finite_empty
  have two := two_ptsF p cy
  obtain ⟨q, e, K⟩ := H p 1 (fun _ => ⟨0, by change 0 < p.1.1; omega⟩) one_pos (Subsingleton.strictMono _)
  have := two_ptsF q (K w y cy)
  have e : q.1.1 = 1 := e
  omega

/-- **Every finite set lies in a copy of a pattern that determines what its copies look like.** -/
theorem frl_lies : (frl.{u, v}).Lies := by
  intro w n x _
  obtain ⟨D, y, hy, s⟩ := in_copyF w (range x) (finite_range x)
  choose c hc using fun a => s ⟨a, rfl⟩
  exact ⟨D, y, c, hy, funext fun a => (hc a).symm, fun w' z hz => same_relf (copies_relf D hy hz)⟩

end LogicUnity.CrossRepo.MainBench

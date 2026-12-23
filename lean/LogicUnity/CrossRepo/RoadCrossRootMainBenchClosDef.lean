import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosPat

/-!
# The level of closed sets

`clos k`: points, worlds, relations and embeddings are those of `fin` and `lab`: the iterates of (order, addition) on a regular uncountable θ along all well-orders.
The patterns are the patterns of the finite closed sets, `CP k`; `clos true` for the closure under the parts of the normal form, `clos false` for Carlson's closure.

* `clos_rep`: **the representation theorem**: the copies are exactly the finite closed sets; each closed set is a copy of exactly one pattern; two closed sets, in
  any two worlds, are copies of one pattern if and only if they are isomorphic.
* `clos_passes`: **the first score**, for all worlds. `clos_common`.
* `clos_few`: condition F. `clos_types`: condition B for closed sets. `clos_not_types`: B in the form of `Level.Types`, for all finite sets, is false, because a copy
  has at least the points 0 and 1. `clos_not_omit`: for the same reason leaving out points does not always give a pattern.
* `clos_lies`: every finite set lies in a copy of a pattern, and the pattern determines what its copies look like.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable (n : ℕ) (φ : Cd → Prop) [DecidablePred φ]
instance : Decidable (Sh0 n φ) := by unfold Sh0; infer_instance
instance : Decidable (ShT n φ) := by unfold ShT; infer_instance
instance : Decidable (ShF n φ) := by unfold ShF; infer_instance
instance (k : Bool) : Decidable (Sh k n φ) := by unfold Sh; infer_instance
end
instance (D : Dat) : DecidablePred (Tr D) := fun c => by unfold Tr; infer_instance
instance (D : Dat) : Decidable (Canon D) := by unfold Canon; infer_instance
instance (k : Bool) : DecidablePred (CP k) := fun D => by unfold CP; infer_instance

/-- The patterns of closed sets. -/
abbrev KPat (k : Bool) : Type := {D : Dat // CP k D}

instance (k : Bool) : Primcodable (KPat k) := Primcodable.subtype (cp_primrec k)

set_option linter.checkUnivs false in
/-- **The level of closed sets.** -/
noncomputable def clos (k : Bool) : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := KPat k
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (plus w.reg w.unc).Iter w.I
  Copy D w x := CopY w.reg w.unc D.1 x
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ L, g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ))

/-! ### Representation -/

/-- **The patterns represent exactly the finite closed sets**, all of them, up to isomorphism. -/
theorem clos_rep (k : Bool) :
    (∀ (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)), S.Finite ∧ Cls w.reg w.unc k S ↔ ∃ D : KPat k, Is w.reg w.unc D.1 S) ∧
    (∀ (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (D E : KPat k), Is w.reg w.unc D.1 S → Is w.reg w.unc E.1 S → D = E) ∧
    (∀ (w w' : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (S' : Set ((plus w'.reg w'.unc).Iter w'.I)) (D E : KPat k),
      Is w.reg w.unc D.1 S → Is w'.reg w'.unc E.1 S' → (D = E ↔ Iso w.reg w.unc w'.reg w'.unc S S')) ∧
    (∀ (w : Iterate.{u, v}) (D : KPat k) (x : Fin D.1.1 → (plus w.reg w.unc).Iter w.I), (clos k).Copy D w x → StrictMono x) ∧
    ∀ (w : Iterate.{u, v}) (D : KPat k), Infinite w.I → (clos k).Occurs D w := by
  have back (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (D : KPat k) (H : Is w.reg w.unc D.1 S) : S.Finite ∧ Cls w.reg w.unc k S := by
    obtain ⟨y, hy, rfl⟩ := H
    exact ⟨finite_range y, (cp_of_copy w.reg w.unc D.2 hy).2.2⟩
  have uniq (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (D E : KPat k) (H : Is w.reg w.unc D.1 S) (H' : Is w.reg w.unc E.1 S) : D = E := by
    obtain ⟨f, c⟩ := back w S D H
    exact Subtype.ext ((typ_unique w.reg w.unc f c).unique ⟨D.2, H⟩ ⟨E.2, H'⟩)
  refine ⟨fun w S => ⟨fun ⟨f, c⟩ => ?_, fun ⟨D, H⟩ => back w S D H⟩, uniq, fun w w' S S' D E H H' => ?_, fun w D x hx => (cp_of_copy w.reg w.unc D.2 hx).2.1, fun w D inf => ?_⟩
  · obtain ⟨D, ⟨P, H⟩, -⟩ := typ_unique w.reg w.unc f c
    exact ⟨⟨D, P⟩, H⟩
  · obtain ⟨f, c⟩ := back w S D H
    refine Iff.trans ?_ (iso_iff w.reg w.unc w'.reg w'.unc k f c).symm
    constructor
    · rintro rfl; exact ⟨D.1, D.2, H, H'⟩
    · rintro ⟨F, P, h1, h2⟩
      exact (uniq w S D ⟨F, P⟩ H h1).trans (uniq w' S' ⟨F, P⟩ E h2 H')
  · obtain ⟨x, hx⟩ := (MainMeasClos.occ_iff w.reg w.unc D.1).mp D.2.2.2.2
    exact lab_occurs_inf w.reg w.unc hx w

/-! ### The test -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J] [WellFoundedLT J] {k : Bool} {D : Dat}

/-- The pattern of a closed set has at most one minimal copy. -/
theorem min_one (P : CP k D) {c d : Fin D.1 → (plus r h).Iter J} (hc : Minimal (CopY r h D) c) (hd : Minimal (CopY r h D) d) : c = d := by
  obtain ⟨l, hl, H⟩ := least_cp r h P hc.prop
  exact (le_antisymm (hc.le_of_le hl (H c hc.prop)) (H c hc.prop)).trans (le_antisymm (hd.le_of_le hl (H d hd.prop)) (H d hd.prop)).symm

/-- The names of the points of the least copy. -/
def nmC (D : Dat) (i : ℕ) : Tm ℕ := nmA ((minY D).headD []) i

theorem head_mem (P : CP k D) : (minY D).headD [] ∈ minY D := by
  have := P.2.2.2
  cases e : minY D with
  | nil => exact absurd e this
  | cons v l => simp

theorem name_inf [Infinite J] {en : ℕ → J} (hen : First en) (P : CP k D) {c : Fin D.1 → (plus r h).Iter J} (hc : Minimal (CopY r h D) c) :
    c = fun a : Fin D.1 => pt r h ((nmC D a).map (ren en)) :=
  min_one r h P hc ((min_names r h hen D _).mpr ⟨_, head_mem P, rfl⟩)

theorem name_fin {σ : J → ℕ} (hσ : StrictMono σ) {m : ℕ} (hm : ∀ i, i < m ↔ ∃ j, σ j = i) (P : CP k D) {c : Fin D.1 → (plus r h).Iter J}
    (hc : Minimal (CopY r h D) c) : shf r h r h σ ∘ c = fun a : Fin D.1 => pt r h (nmC D a) :=
  min_one r h P ((min_fin r h r h hσ hm D c).mp hc) ((minY_iff r h D _).mpr ⟨_, head_mem P, rfl⟩)

end

theorem nmC_primrec : Primrec₂ nmC :=
  nmA_primrec (Primrec.option_getD.comp (Primrec.list_head?.comp (minY_primrec.comp Primrec.fst)) (Primrec.const []) |>.of_eq fun x => by
    cases minY x.1 <;> rfl) Primrec.snd

theorem clos_occ (k : Bool) (w : Iterate.{u, v}) : (clos k).Occ w := by
  obtain ⟨d, hd⟩ := lab_occ w
  exact computablePred_of (hd.comp (Primrec.subtype_val (hp := cp_primrec k)).to_comp) fun D => decide_eq_true_iff

/-- **One comparison of names for all worlds.** -/
theorem clos_uniform (k : Bool) : (clos.{u, v} k).Uniform := by
  have nm : Primrec fun p : KPat k × ℕ => nmC p.1.1 p.2 := nmC_primrec.comp ((Primrec.subtype_val (hp := cp_primrec k)).comp Primrec.fst) Primrec.snd
  refine ⟨fun q => !cmp (nmC q.2.1.1 q.2.2) (nmC q.1.1.1 q.1.2), (Primrec.not.comp (cmp_pr.comp (nm.comp Primrec.snd) (nm.comp Primrec.fst))).to_comp, ?_⟩
  rintro ⟨θ, r, h, J⟩ ⟨D, P⟩ ⟨E, Q⟩ ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨c, hc, lc⟩ := least_cp r h P hx
  obtain ⟨d, hd, ld⟩ := least_cp r h Q hy
  refine ⟨c, d, ⟨hc, lc⟩, ⟨hd, ld⟩, fun i j => ?_⟩
  have Mc : Minimal (CopY r h D) c := ⟨hc, fun z hz _ => lc z hz⟩
  have Md : Minimal (CopY r h E) d := ⟨hd, fun z hz _ => ld z hz⟩
  have le_ok (a b : Tm ℕ) : (!cmp b a) = true ↔ pt r h a ≤ pt r h b := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, cmp_iff r h]; exact not_lt
  refine (le_ok _ _).trans ?_
  change _ ↔ (c : Fin D.1 → (plus r h).Iter J) i ≤ (d : Fin E.1 → (plus r h).Iter J) j
  rcases finite_or_infinite J with fi | inf
  · obtain ⟨m, σ, hσ, hm⟩ := exists_begin J
    have e1 := congrFun (name_fin r h hσ hm P Mc) i
    have e2 := congrFun (name_fin r h hσ hm Q Md) j
    rw [← (shf_strict r h r h hσ).le_iff_le]
    exact iff_of_eq (congrArg₂ (· ≤ ·) e1.symm e2.symm)
  · obtain ⟨en, hen⟩ := exists_first (J := J)
    rw [congrFun (name_inf r h hen P Mc) i, congrFun (name_inf r h hen Q Md) j, ← not_lt, ← not_lt, lt_ren r h r h (First.strict hen)]

/-- A map that carries copies of the patterns of closed sets carries copies of all patterns: a tuple lies in a closed set. -/
theorem clos_carry (k : Bool) {w w' : Iterate.{u, v}} {g : (plus w.reg w.unc).Iter w.I → (plus w'.reg w'.unc).Iter w'.I} (H : (clos k).Carries w w' g) :
    lab.Carries w w' g := by
  intro D x hx
  change Fin D.1 → (plus w.reg w.unc).Iter w.I at x
  obtain ⟨m, y, s, hy, C, e, -⟩ := in_hull w.reg w.unc x
  have G := H ⟨typ w.reg w.unc y, cp_typ w.reg w.unc hy (cl_cls _ _ k C)⟩ y (typ_copy w.reg w.unc y)
  have same := typ_same w.reg w.unc w'.reg w'.unc y (g ∘ y) G
  subst e
  intro f hf hc
  refine Iff.trans ?_ (hx f hf hc)
  exact (yh_comp w'.reg w'.unc (g ∘ y) s f.1 hc).trans ((same _ _).symm.trans (yh_comp w.reg w.unc y s f.1 hc).symm)

/-- **Recovery**: the maps that carry copies to copies are the shifts. -/
theorem clos_recover (k : Bool) (w w' : Iterate.{u, v}) : (clos k).Recover w w' := fun g =>
  ⟨fun H => (lab_recover w w' g).mp (clos_carry k H), fun H D x hx => (lab_recover w w' g).mpr H D.1 x hx⟩

/-- **The level of closed sets passes the test**, for all regular uncountable θ and all well-orders of the indices, and for both closures. -/
theorem clos_passes (k : Bool) : (clos.{u, v} k).Passes := Level.passes_of (clos_occ k) (clos_uniform k) (clos_recover k)

theorem clos_common (k : Bool) : (clos.{u, v} k).Common := decomp_common

/-! ### Conditions B, F, C, W -/

/-- **Condition F.** -/
theorem clos_few (k : Bool) : (clos.{u, v} k).Few := fun n =>
  (lab_few.{u, v} n).subset fun _ ⟨p, e, H⟩ => ⟨p.1, e, H⟩

/-- Tuples with the same facts look the same. -/
theorem same_of (k : Bool) {w w' : Iterate.{u, v}} {n : ℕ} {x : Fin n → (plus w.reg w.unc).Iter w.I} {y : Fin n → (plus w'.reg w'.unc).Iter w'.I}
    (H : ∀ c hc, yh w.reg w.unc x c hc ↔ yh w'.reg w'.unc y c hc) : (clos k).Same (w := w) (w' := w') x y := fun _ s =>
  forall_congr' fun f => forall_congr' fun _ => forall_congr' fun hc => iff_congr
    ((yh_comp w.reg w.unc x s f.1 hc).trans ((H _ _).trans (yh_comp w'.reg w'.unc y s f.1 hc).symm)) Iff.rfl

/-- **Condition B for closed sets**: every closed finite set is a copy of a pattern with as many points, and the pattern determines what its copies look like. -/
theorem clos_types (k : Bool) (w : Iterate.{u, v}) (n : ℕ) (x : Fin n → (plus w.reg w.unc).Iter w.I) (hx : StrictMono x) (C : Cls w.reg w.unc k (range x)) :
    ∃ p : KPat k, ∃ e : (clos.{u, v} k).size p = n, (clos k).Copy p w (x ∘ Fin.cast e) ∧
      ∀ (w' : Iterate.{u, v}) (y : Fin n → (plus w'.reg w'.unc).Iter w'.I), (clos k).Copy p w' (y ∘ Fin.cast e) → (clos k).Same (w := w) (w' := w') x y :=
  ⟨⟨typ w.reg w.unc x, cp_typ w.reg w.unc hx C⟩, rfl, typ_copy w.reg w.unc x, fun w' y hy => same_of k (typ_same w.reg w.unc w'.reg w'.unc x y hy)⟩

/-- A copy has at least two points. -/
theorem two_le {k : Bool} (D : KPat k) {w : Iterate.{u, v}} {x : Fin D.1.1 → (plus w.reg w.unc).Iter w.I} (hx : (clos k).Copy D w x) : 2 ≤ D.1.1 := by
  have C := cls_ca w.reg w.unc (cp_of_copy w.reg w.unc D.2 hx).2.2
  obtain ⟨a, ha⟩ := C.zero
  obtain ⟨b, hb⟩ := C.one
  have ne : a ≠ b := fun e => (pt_pos w.reg w.unc (none, []) []).ne (ha.symm.trans ((congrArg x e).trans hb))
  have := a.2
  have := b.2
  have : a.1 ≠ b.1 := fun e => ne (Fin.ext e)
  omega

/-- **B for all finite sets is false**: the set {0} is not a copy. -/
theorem clos_not_types (k : Bool) : ¬ (clos.{u, v} k).Types := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨p, e, c, -⟩ := H w 1 (fun _ => o0 w.reg w.unc) one_pos (Subsingleton.strictMono _)
  have := two_le p c
  have e : p.1.1 = 1 := e
  omega

theorem clos_not_omit (k : Bool) : ¬ (clos.{u, v} k).Omit := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  obtain ⟨m, y, -, hy, C, -, -⟩ := in_hull w.reg w.unc (Fin.elim0 : Fin 0 → (plus w.reg w.unc).Iter w.I)
  let p : KPat k := ⟨typ w.reg w.unc y, cp_typ w.reg w.unc hy (cl_cls _ _ k C)⟩
  have cy : (clos k).Copy p w y := typ_copy w.reg w.unc y
  have two := two_le p cy
  obtain ⟨q, e, G⟩ := H p 1 (fun _ => ⟨0, by change 0 < p.1.1; omega⟩) one_pos (Subsingleton.strictMono _)
  have := two_le q (G w y cy)
  have e : q.1.1 = 1 := e
  omega

/-- **Every finite set lies in a copy of a pattern that determines what its copies look like.** -/
theorem clos_lies (k : Bool) : (clos.{u, v} k).Lies := by
  intro w n x _
  obtain ⟨m, y, s, hy, C, e, -⟩ := in_hull w.reg w.unc x
  exact ⟨⟨typ w.reg w.unc y, cp_typ w.reg w.unc hy (cl_cls _ _ k C)⟩, y, s, typ_copy w.reg w.unc y, e, fun w' z hz =>
    same_of k (typ_same w.reg w.unc w'.reg w'.unc y z hz)⟩

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.clos_rep
#print axioms LogicUnity.CrossRepo.MainBench.clos_passes
#print axioms LogicUnity.CrossRepo.MainBench.clos_few
#print axioms LogicUnity.CrossRepo.MainBench.clos_not_omit
#print axioms LogicUnity.CrossRepo.MainBench.clos_lies

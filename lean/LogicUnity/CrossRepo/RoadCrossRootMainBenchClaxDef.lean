import LogicUnity.CrossRepo.RoadCrossRootMainMeasClaxReal
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosDef

/-!
# The patterns of closed sets, given by a list of conditions

`Ax D`: the pattern D is written in the standard form and the structure on its places satisfies the list `Axs`. No model occurs in this definition.

* `ax_iff`: **D satisfies the list if and only if D is the pattern of a finite closed set** (`CP true`).
* `ax_rep`: the representation theorem with the list.
* `mid K`: the level with a class K of patterns that contains the patterns of closed sets, and in which every pattern with a copy is the pattern of a closed set.
  `mid_passes`: every such level passes the test.
* `axl`: the level with the list. `axl_passes`, `axl_occurs`: along an infinite well-order every pattern occurs.
* `wkl`: the level with the weaker class `WP`: only "every point is built from its parts". `wkl_passes`. `wkl_occurs`: **a pattern occurs in a world if and only if
  it satisfies the list and the world has at least as many indices as the pattern has closed places after 1.** `wkl_not`: some patterns occur nowhere.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax
open LogicUnity.CrossRepo.MainMeasMov (pr_all_lt pr_ex_lt pr_imp)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### The list -/

/-- The structure on the places of a pattern. -/
def fsD (D : Dat) : Fs D.1 where
  S a b c := Tr D (1, a, b, c)
  C a := Tr D (2, a, a, a)
  O a := Tr D (3, a, a, a)
  I a := Tr D (4, a, a, a)
  T a b c := Tr D (5, a, b, c)
  M a := Tr D (6, a, a, a)
  X a b := Tr D (7, a, b, a)

/-- **The standard form**: every fact once, with a sign; the places in increasing order; unused arguments do not matter. -/
structure Fmt (D : Dat) : Prop where
  canon : Canon D
  lt : ∀ a b c : Fin D.1, Tr D (0, a, b, c) ↔ a < b
  closed : ∀ a b c : Fin D.1, Tr D (2, a, b, c) ↔ Tr D (2, a, a, a)
  one : ∀ a b c : Fin D.1, Tr D (3, a, b, c) ↔ Tr D (3, a, a, a)
  ind : ∀ a b c : Fin D.1, Tr D (4, a, b, c) ↔ Tr D (4, a, a, a)
  mark : ∀ a b c : Fin D.1, Tr D (6, a, b, c) ↔ Tr D (6, a, a, a)
  next : ∀ a b c : Fin D.1, Tr D (7, a, b, c) ↔ Tr D (7, a, b, a)

/-- **The patterns that satisfy the list.** -/
def Ax (D : Dat) : Prop := Fmt D ∧ ∃ z o, Axs (fsD D) z o

theorem codes_nodup (N m : ℕ) : (codes N m).Nodup := by
  unfold codes
  refine List.nodup_flatMap.mpr ⟨fun k _ => List.nodup_flatMap.mpr ⟨fun a _ => List.nodup_flatMap.mpr ⟨fun b _ => ?_, ?_⟩, ?_⟩, ?_⟩
  · exact List.nodup_range.map fun c d e => by simpa using e
  all_goals
    refine List.nodup_range.imp fun {i j} ne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map, List.mem_range, not_exists, not_and]
    intro c hc
    simp only [Prod.ext_iff] at *
    aesop

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J] {D : Dat}

theorem sign (C : Canon D) {f : Cd × Bool} (hf : f ∈ D.2) : Tr D f.1 ↔ f.2 = true := by
  have nd : (D.2.map Prod.fst).Nodup := by rw [C]; exact codes_nodup _ _
  constructor
  · intro t
    have := List.inj_on_of_nodup_map nd hf t rfl
    rw [this]
  · intro e
    obtain ⟨c, s⟩ := f
    obtain rfl : s = true := e
    exact hf

/-- Points with the relations of D are a copy of D. -/
theorem copy_of_fs (F : Fmt D) {x : Fin D.1 → (plus r h).Iter J} (m : StrictMono x) (H : fsT r h x = fsD D) : CopY r h D x := by
  have key (c : Cd) (l : c.1 < 8) (hc : In D.1 c) : fa r h x c ↔ Tr D c := by
    obtain ⟨k, a, b, c⟩ := c
    obtain ⟨ha, hb, hd⟩ := hc
    have G (Q : Fs D.1 → Prop) : Q (fsT r h x) ↔ Q (fsD D) := iff_of_eq (congrArg Q H)
    let a' : Fin D.1 := ⟨a, ha⟩
    let b' : Fin D.1 := ⟨b, hb⟩
    let c' : Fin D.1 := ⟨c, hd⟩
    have l : k < 8 := l
    interval_cases k
    · exact (fa_lt r h x a' b' c').trans (m.lt_iff_lt.trans (F.lt a' b' c').symm)
    · exact (fa_sum r h x a' b' c').trans (G fun R => R.S a' b' c')
    · exact (fa_closed r h x a' b' c').trans ((G fun R => R.C a').trans (F.closed a' b' c').symm)
    · exact (fa_one r h x a' b' c').trans ((G fun R => R.O a').trans (F.one a' b' c').symm)
    · exact (fa_ind r h x a' b' c').trans ((G fun R => R.I a').trans (F.ind a' b' c').symm)
    · exact (fa_tim r h x a' b' c').trans (G fun R => R.T a' b' c')
    · exact (fa_mark r h x a' b' c').trans ((G fun R => R.M a').trans (F.mark a' b' c').symm)
    · exact (fa_next r h x a' b' c').trans ((G fun R => R.X a' b').trans (F.next a' b' c').symm)
  intro f hf hc
  have l : f.1.1 < 8 := (mem_codes.mp (F.canon ▸ List.mem_map_of_mem hf : f.1 ∈ codes 3 D.1)).1
  exact ⟨fun t => (sign F.canon hf).mp ((key f.1 l hc).mp ⟨hc, t⟩), fun e => ((key f.1 l hc).mpr ((sign F.canon hf).mpr e)).2⟩

/-- A copy has the relations of D. -/
theorem fs_of_copy (C : Canon D) {x : Fin D.1 → (plus r h).Iter J} (m : StrictMono x) (H : CopY r h D x) : Fmt D ∧ fsT r h x = fsD D := by
  have t {c : Cd} (l : c.1 < 8) : Tr D c ↔ fa r h x c := (iff_of_eq (congrArg (fun D => Tr D c) (canon_eq r h C H))).trans (tr_typ r h x l)
  have q0 (a b c : Fin D.1) := (t (c := (0, a, b, c)) (by norm_num)).trans (fa_lt r h x a b c)
  have q1 (a b c : Fin D.1) := (t (c := (1, a, b, c)) (by norm_num)).trans (fa_sum r h x a b c)
  have q2 (a b c : Fin D.1) := (t (c := (2, a, b, c)) (by norm_num)).trans (fa_closed r h x a b c)
  have q3 (a b c : Fin D.1) := (t (c := (3, a, b, c)) (by norm_num)).trans (fa_one r h x a b c)
  have q4 (a b c : Fin D.1) := (t (c := (4, a, b, c)) (by norm_num)).trans (fa_ind r h x a b c)
  have q5 (a b c : Fin D.1) := (t (c := (5, a, b, c)) (by norm_num)).trans (fa_tim r h x a b c)
  have q6 (a b c : Fin D.1) := (t (c := (6, a, b, c)) (by norm_num)).trans (fa_mark r h x a b c)
  have q7 (a b c : Fin D.1) := (t (c := (7, a, b, c)) (by norm_num)).trans (fa_next r h x a b c)
  refine ⟨⟨C, fun a b c => (q0 a b c).trans m.lt_iff_lt, fun a b c => (q2 a b c).trans (q2 a a a).symm, fun a b c => (q3 a b c).trans (q3 a a a).symm,
    fun a b c => (q4 a b c).trans (q4 a a a).symm, fun a b c => (q6 a b c).trans (q6 a a a).symm, fun a b c => (q7 a b c).trans (q7 a b a).symm⟩, ?_⟩
  unfold fsT fsD
  congr 1
  · exact funext fun a => funext fun b => funext fun c => propext (q1 a b c).symm
  · exact funext fun a => propext (q2 a a a).symm
  · exact funext fun a => propext (q3 a a a).symm
  · exact funext fun a => propext (q4 a a a).symm
  · exact funext fun a => funext fun b => funext fun c => propext (q5 a b c).symm
  · exact funext fun a => propext (q6 a a a).symm
  · exact funext fun a => funext fun b => propext (q7 a b a).symm

/-- A pattern with a copy has a copy along ω. -/
theorem min_of_copy [WellFoundedLT J] {x : Fin D.1 → (plus r h).Iter J} (H : CopY r h D x) : minY D ≠ [] := by
  obtain ⟨y, e⟩ := to_omega r h r h x
  exact (MainMeasClos.occ_iff r h D).mpr ⟨y, fun f hf hc => (e f.1 hc).trans (H f hf hc)⟩

end

/-- **A pattern satisfies the list if and only if it is the pattern of a finite closed set.** -/
theorem ax_iff (D : Dat) : Ax D ↔ CP true D := by
  have r : (ℵ₁ : Cardinal.{0}).IsRegular := isRegular_aleph_one
  have h : ℵ₀ < (ℵ₁ : Cardinal.{0}) := aleph0_lt_aleph_one
  constructor
  · rintro ⟨F, A⟩
    obtain ⟨y, m, C, e⟩ := (axs_iff r h (fsD D)).mp A
    rw [canon_eq r h F.canon (copy_of_fs r h F m e)]
    exact cp_typ r h m (cl_cls r h true C)
  · intro P
    obtain ⟨y, hy⟩ := (MainMeasClos.occ_iff r h D).mp P.2.2.2
    obtain ⟨-, m, C⟩ := cp_of_copy r h P hy
    obtain ⟨F, e⟩ := fs_of_copy r h P.1 m hy
    exact ⟨F, e ▸ axs_of_closed r h m (C.1 rfl)⟩

theorem ax_primrec : PrimrecPred Ax := (cp_primrec true).of_eq fun D => (ax_iff D).symm

instance : DecidablePred Ax := fun D => decidable_of_iff _ (ax_iff D).symm

/-- **The representation theorem with the list**: the copies of the patterns that satisfy the list are exactly the finite closed sets; each has one pattern; two closed
sets, in any two worlds, have the same pattern if and only if they are isomorphic; and along an infinite well-order every pattern has a copy. -/
theorem ax_rep :
    (∀ (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)), S.Finite ∧ Cl w.reg w.unc S ↔ ∃ D, Ax D ∧ Is w.reg w.unc D S) ∧
    (∀ (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (D E : Dat), Ax D → Ax E → Is w.reg w.unc D S → Is w.reg w.unc E S → D = E) ∧
    (∀ (w w' : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (S' : Set ((plus w'.reg w'.unc).Iter w'.I)) (D E : Dat), Ax D → Ax E →
      Is w.reg w.unc D S → Is w'.reg w'.unc E S' → (D = E ↔ Iso w.reg w.unc w'.reg w'.unc S S')) ∧
    ∀ (w : Iterate.{u, v}) (D : Dat), Infinite w.I → Ax D → ∃ x : Fin D.1 → (plus w.reg w.unc).Iter w.I, CopY w.reg w.unc D x := by
  obtain ⟨a, b, c, -, e⟩ := clos_rep.{u, v} true
  refine ⟨fun w S => ?_, fun w S D E P Q H H' => ?_, fun w w' S S' D E P Q H H' => ?_, fun w D i P => e w ⟨D, (ax_iff D).mp P⟩ i⟩
  · refine Iff.trans (and_congr_right fun _ => ⟨fun C => cl_cls _ _ true C, fun C => C.1 rfl⟩) ((a w S).trans ?_)
    exact ⟨fun ⟨D, H⟩ => ⟨D.1, (ax_iff _).mpr D.2, H⟩, fun ⟨D, P, H⟩ => ⟨⟨D, (ax_iff D).mp P⟩, H⟩⟩
  · exact congrArg Subtype.val (b w S ⟨D, (ax_iff D).mp P⟩ ⟨E, (ax_iff E).mp Q⟩ H H')
  · exact Subtype.ext_iff.symm.trans (c w w' S S' ⟨D, (ax_iff D).mp P⟩ ⟨E, (ax_iff E).mp Q⟩ H H')

/-! ### Levels between the two classes -/

section
variable (K : Dat → Prop) [DecidablePred K] (pr : PrimrecPred K)

set_option linter.checkUnivs false in
/-- The level with the patterns in K; points, worlds, copies and embeddings are those of `clos`. -/
noncomputable def mid : Level.{max (u+1) (v+1), max (u+1) v} :=
  letI := Primcodable.subtype pr
  { Pat := {D : Dat // K D}
    size := fun D => D.1.1
    size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
    World := Iterate.{u, v}
    Pt := fun w => (plus w.reg w.unc).Iter w.I
    Copy := fun D w x => CopY w.reg w.unc D.1 x
    Emb := fun w w' g => ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ L, g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ)) }

variable {K}

theorem mid_occ (w : Iterate.{u, v}) : (mid K pr).Occ w := by
  letI := Primcodable.subtype pr
  obtain ⟨d, hd⟩ := lab_occ w
  exact computablePred_of (hd.comp (Primrec.subtype_val (hp := pr)).to_comp) fun D => decide_eq_true_iff

variable (up : ∀ D, K D → minY D ≠ [] → CP true D) (lo : ∀ D, CP true D → K D)

include up in
theorem mid_uniform : (mid.{u, v} K pr).Uniform := by
  letI := Primcodable.subtype pr
  have nm : Primrec fun p : {D : Dat // K D} × ℕ => nmC p.1.1 p.2 := nmC_primrec.comp ((Primrec.subtype_val (hp := pr)).comp Primrec.fst) Primrec.snd
  refine ⟨fun q => !cmp (nmC q.2.1.1 q.2.2) (nmC q.1.1.1 q.1.2), (Primrec.not.comp (cmp_pr.comp (nm.comp Primrec.snd) (nm.comp Primrec.fst))).to_comp, ?_⟩
  rintro ⟨θ, r, h, J⟩ ⟨D, P⟩ ⟨E, Q⟩ ⟨x, hx⟩ ⟨y, hy⟩
  replace P := up D P (min_of_copy r h hx)
  replace Q := up E Q (min_of_copy r h hy)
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

include lo in
theorem mid_recover (w w' : Iterate.{u, v}) : (mid K pr).Recover w w' := fun g =>
  ⟨fun H => (clos_recover true w w' g).mp fun D x hx => H ⟨D.1, lo _ D.2⟩ x hx, fun H D x hx => (lab_recover w w' g).mpr H D.1 x hx⟩

include up lo in
/-- **Every level between passes the test.** -/
theorem mid_passes : (mid.{u, v} K pr).Passes := Level.passes_of (mid_occ pr) (mid_uniform pr up) (mid_recover pr lo)

theorem mid_few : (mid.{u, v} K pr).Few := fun n => (lab_few.{u, v} n).subset fun _ ⟨p, e, H⟩ => ⟨p.1, e, H⟩

end

/-! ### The level with the list -/

set_option linter.checkUnivs false in
/-- **The level with the patterns that satisfy the list.** -/
noncomputable def axl : Level.{max (u+1) (v+1), max (u+1) v} := mid.{u, v} Ax ax_primrec

theorem axl_passes : axl.{u, v}.Passes := mid_passes _ (fun D P _ => (ax_iff D).mp P) fun D P => (ax_iff D).mpr P

theorem axl_few : axl.{u, v}.Few := mid_few _

theorem axl_occurs (w : Iterate.{u, v}) [i : Infinite w.I] (D : {D : Dat // Ax D}) : axl.Occurs D w := ax_rep.2.2.2 w D.1 i D.2

/-! ### The weaker class -/

/-- **Only: every point is built from its parts.** This is `CP true` without the clause that there is a copy. -/
def WP (D : Dat) : Prop := Canon D ∧ (∀ b < D.1, ∀ a < b, Tr D (0, a, b, a)) ∧ Sh true D.1 (Tr D)

instance : DecidablePred WP := fun D => by unfold WP; infer_instance

theorem wp_iff (D : Dat) : CP true D ↔ WP D ∧ minY D ≠ [] := ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

theorem wp_primrec : PrimrecPred WP := by
  have T {β : Type} [Primcodable β] {D : β → Dat} {e a b c : β → ℕ} (hD : Primrec D) (h1 : Primrec e) (h2 : Primrec a) (h3 : Primrec b) (h4 : Primrec c) :
      PrimrecPred fun x => Tr (D x) (e x, a x, b x, c x) := pr_in ((h1.pair (h2.pair (h3.pair h4))).pair (Primrec.const true)) (Primrec.snd.comp hD)
  have kk {β : Type} [Primcodable β] (i : ℕ) : Primrec fun _ : β => i := Primrec.const i
  have D1 : Primrec fun x : Dat × ℕ => x.1 := Primrec.fst
  have p1 : Primrec fun x : Dat × ℕ => x.2 := Primrec.snd
  have D2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have q2 : Primrec fun x : (Dat × ℕ) × ℕ => x.2 := Primrec.snd
  have D3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.1 := D2.comp Primrec.fst
  have p3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.2 := p2.comp Primrec.fst
  have q3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.2 := q2.comp Primrec.fst
  have s3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.2 := Primrec.snd
  have n : Primrec fun D : Dat => D.1 := Primrec.fst
  have S0 : PrimrecPred fun D : Dat => Sh0 D.1 (Tr D) :=
    (pr_ex_lt (P := fun (D : Dat) a => Tr D (1, a, a, a)) n (T D1 (kk 1) p1 p1 p1)).and (pr_ex_lt (P := fun (D : Dat) a => Tr D (3, a, a, a)) n (T D1 (kk 3) p1 p1 p1))
  have ST : PrimrecPred fun D : Dat => ShT D.1 (Tr D) := by
    refine S0.and (PrimrecPred.and ?_ ?_)
    · refine pr_all_lt (P := fun (D : Dat) p => Tr D (1, p, p, p) ∨ ∃ a < D.1, ∃ b < D.1, Tr D (4, b, b, b) ∧ Tr D (1, a, b, p)) n ((T D1 (kk 1) p1 p1 p1).or ?_)
      refine pr_ex_lt (P := fun (x : Dat × ℕ) a => ∃ b < x.1.1, Tr x.1 (4, b, b, b) ∧ Tr x.1 (1, a, b, x.2)) (n.comp D1) ?_
      exact pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) b => Tr x.1.1 (4, b, b, b) ∧ Tr x.1.1 (1, x.2, b, x.1.2)) (n.comp D2)
        ((T D3 (kk 4) s3 s3 s3).and (T D3 (kk 1) q3 s3 p3))
    · refine pr_all_lt (P := fun (D : Dat) p => Tr D (4, p, p, p) → Tr D (2, p, p, p) ∨ ∃ a < D.1, ∃ b < D.1, Tr D (5, a, b, p)) n
        (pr_imp (T D1 (kk 4) p1 p1 p1) ((T D1 (kk 2) p1 p1 p1).or ?_))
      refine pr_ex_lt (P := fun (x : Dat × ℕ) a => ∃ b < x.1.1, Tr x.1 (5, a, b, x.2)) (n.comp D1) ?_
      exact pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) b => Tr x.1.1 (5, x.2, b, x.1.2)) (n.comp D2) (T D3 (kk 5) q3 s3 p3)
  have C : PrimrecPred Canon := Primrec.eq.comp (Primrec.list_map (g := fun (_ : Dat) f => f.1) Primrec.snd (Primrec.fst.comp Primrec.snd).to₂)
    (codes_primrec.comp (Primrec.const 3) n)
  refine C.and (PrimrecPred.and ?_ (ST.of_eq fun D => by simp [Sh]))
  refine pr_all_lt (P := fun (D : Dat) b => ∀ a < b, Tr D (0, a, b, a)) n ?_
  exact pr_all_lt (P := fun (x : Dat × ℕ) a => Tr x.1 (0, a, x.2, a)) p1 (T D2 (kk 0) q2 p2 q2)

set_option linter.checkUnivs false in
/-- **The level with the weaker class.** -/
noncomputable def wkl : Level.{max (u+1) (v+1), max (u+1) v} := mid.{u, v} WP wp_primrec

theorem wkl_passes : wkl.{u, v}.Passes := mid_passes _ (fun D P ne => (wp_iff D).mpr ⟨P, ne⟩) fun D P => ((wp_iff D).mp P).1

theorem wkl_few : wkl.{u, v}.Few := mid_few _

/-- The closed places after 0 and 1. -/
def SdP (D : Dat) (p : Fin D.1) : Prop := Tr D (2, p, p, p) ∧ Tr D (4, p, p, p) ∧ p.1 ≠ 1

instance (D : Dat) : DecidablePred (SdP D) := fun p => by unfold SdP; infer_instance

/-- Their number. -/
def sdN (D : Dat) : ℕ := Fintype.card {p : Fin D.1 // SdP D p}

/-- A pattern of the weaker class has a copy in a world if and only if it satisfies the list and there are enough indices. -/
theorem occ_list {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J] [WellFoundedLT J] {D : Dat} (P : WP D) :
    (∃ x, CopY r h (I := J) D x) ↔ Ax D ∧ (Infinite J ∨ sdN D ≤ Nat.card J) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have Q : CP true D := (wp_iff D).mpr ⟨P, min_of_copy r h hx⟩
    refine ⟨(ax_iff D).mpr Q, ?_⟩
    rcases finite_or_infinite J with fi | inf
    swap
    · exact .inl inf
    refine .inr ?_
    obtain ⟨-, m, -⟩ := cp_of_copy r h Q hx
    obtain ⟨F, e⟩ := fs_of_copy r h P.1 m hx
    obtain ⟨z, o, A⟩ := ((ax_iff D).mpr Q).2
    have G (Q : Fs D.1 → Prop) : Q (fsT r h x) ↔ Q (fsD D) := iff_of_eq (congrArg Q e)
    have ex (p : {p : Fin D.1 // SdP D p}) : ∃ i : J, x p.1 = pt r h [(some i, [])] := by
      obtain ⟨p, c, i, ne⟩ := p
      have c' : Closed r h (x p) := (G fun R => R.C p).mpr c
      have i' : Ind r h (x p) := (G fun R => R.I p).mpr i
      rcases closed_cases r h c' with e | ⟨_ | i, e⟩
      · exact absurd i'.1 (by rw [e]; exact lt_irrefl _)
      · have : x p = o1 r h := e
        have := (A.one p).mp ((G fun R => R.O p).mp this)
        exact absurd (this ▸ A.o1) ne
      · exact ⟨i, e⟩
    choose f hf using ex
    unfold sdN
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f fun p q e => Subtype.ext (m.injective ((hf p).trans ((congrArg (fun i => pt r h [(some i, [])]) e).trans (hf q).symm)))
  · rintro ⟨⟨F, z, o, A⟩, H⟩
    have sd (p : Fin D.1) : Sd (fsD D) o p ↔ SdP D p := and_congr Iff.rfl (and_congr Iff.rfl (not_congr
      ⟨fun e => by rw [e]; exact A.o1, fun e => Fin.ext (e.trans A.o1.symm)⟩))
    obtain ⟨f, hf⟩ : ∃ f : {p : Fin D.1 // SdP D p} → J, StrictMono f := by
      rcases finite_or_infinite J with fi | inf
      · have := Fintype.ofFinite J
        have le : sdN D ≤ Fintype.card J := by
          rcases H with H | H
          · exact absurd fi (not_finite_iff_infinite.mpr H)
          · rwa [Nat.card_eq_fintype_card] at H
        exact ⟨fun p => Fintype.orderIsoFinOfCardEq J rfl (Fin.castLE le ((Fintype.orderIsoFinOfCardEq {p : Fin D.1 // SdP D p} rfl).symm p)),
          fun p q l => (Fintype.orderIsoFinOfCardEq J rfl).strictMono (((Fintype.orderIsoFinOfCardEq {p : Fin D.1 // SdP D p} rfl).symm).strictMono l)⟩
      · obtain ⟨en, hen⟩ := exists_first (J := J)
        exact ⟨fun p => en p.1.1, fun p q l => First.strict hen l⟩
    let τ (p : Fin D.1) : Option J := if q : SdP D p then some (f ⟨p, q⟩) else none
    have hτ : SdM (fsD D) o τ := by
      refine ⟨fun p s => ⟨_, dif_pos ((sd p).mp s)⟩, fun p q i j s t l e e' => ?_⟩
      have e : some (f ⟨p, (sd p).mp s⟩) = some i := (dif_pos ((sd p).mp s)).symm.trans e
      have e' : some (f ⟨q, (sd q).mp t⟩) = some j := (dif_pos ((sd q).mp t)).symm.trans e'
      rw [← Option.some.inj e, ← Option.some.inj e']
      exact hf l
    exact ⟨_, copy_of_fs r h F (rx_strict r h A τ hτ) (rx_fs r h A τ hτ)⟩

/-- **Occurrence in the weaker class**: the list decides it, together with the number of the closed places after 1. -/
theorem wkl_occurs (w : Iterate.{u, v}) (D : {D : Dat // WP D}) : wkl.Occurs D w ↔ Ax D.1 ∧ (Infinite w.I ∨ sdN D.1 ≤ Nat.card w.I) :=
  occ_list w.reg w.unc D.2

/-- The same count for the patterns that satisfy the list: along a finite order this is all that is left of the question. -/
theorem axl_occurs_iff (w : Iterate.{u, v}) (D : {D : Dat // Ax D}) : axl.Occurs D w ↔ Infinite w.I ∨ sdN D.1 ≤ Nat.card w.I :=
  (occ_list w.reg w.unc ((wp_iff D.1).mp ((ax_iff D.1).mp D.2)).1).trans (and_iff_right D.2)

/-- The pattern with n places in which every fact is called true. -/
def allT (n : ℕ) : Dat := (n, (codes 3 n).map fun c => (c, true))

theorem tr_all {n : ℕ} {c : Cd} (l : c.1 < 8) (hc : In n c) : Tr (allT n) c := List.mem_map.mpr ⟨c, mem_codes.mpr ⟨by omega, hc⟩, rfl⟩

/-- **The weaker class has patterns without a copy in any world**, so there occurrence is a real question. -/
theorem wkl_not {n : ℕ} (hn : 0 < n) : ∃ P : WP (allT n), ∀ w : Iterate.{u, v}, ¬ wkl.Occurs ⟨allT n, P⟩ w := by
  have t (k a b c : ℕ) (l : k < 8) (ha : a < n) (hb : b < n) (hc : c < n) : Tr (allT n) (k, a, b, c) := tr_all l ⟨ha, hb, hc⟩
  have P : WP (allT n) := by
    refine ⟨?_, fun b hb a l => t _ _ _ _ (by norm_num) (l.trans hb) hb (l.trans hb), fun _ => ⟨⟨⟨0, hn, t _ _ _ _ (by norm_num) hn hn hn⟩,
      ⟨0, hn, t _ _ _ _ (by norm_num) hn hn hn⟩⟩, fun p hp => .inl (t _ _ _ _ (by norm_num) hp hp hp), fun p hp _ => .inl (t _ _ _ _ (by norm_num) hp hp hp)⟩,
      fun e => by cases e⟩
    change List.map _ (List.map _ _) = codes 3 n
    rw [List.map_map]; exact List.map_id _
  refine ⟨P, fun w H => ?_⟩
  obtain ⟨F, -⟩ := ((wkl_occurs w _).mp H).1
  exact absurd ((F.lt ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩).mp (t _ _ _ _ (by norm_num) hn hn hn)) (lt_irrefl _)

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.ax_iff
#print axioms LogicUnity.CrossRepo.MainBench.ax_rep
#print axioms LogicUnity.CrossRepo.MainBench.axl_passes
#print axioms LogicUnity.CrossRepo.MainBench.wkl_passes
#print axioms LogicUnity.CrossRepo.MainBench.wkl_occurs
#print axioms LogicUnity.CrossRepo.MainBench.wkl_not

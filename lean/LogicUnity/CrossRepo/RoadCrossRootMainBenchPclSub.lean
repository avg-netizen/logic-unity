import LogicUnity.CrossRepo.RoadCrossRootMainBenchPclDef

/-!
# What the patterns of closed sets with products say, and what they do not

* `pcl_sub`: a choice of points of a copy has the same facts in all copies of the pattern. So the pattern of a closed set determines the facts of its subsets.
* `pcl_hull_differs`: the converse fails: the sets {3} and {4} have the same facts, but no pattern has copies with the values 3 and 4 at one place.
* `pcl_const`, `pcl_const_iff`: **the constants of the level are exactly the points without seeds.**
* `pcl_rigid`: **if a term with an exponent occurs, all copies in all worlds are images of one copy under embeddings.** So the copies of these patterns are only
  renamings of the seeds. `pcl_free`: for the closed set {0, 1, ω} this is false: ω may be exchanged for a seed.
* `pcl_all`: the results on the level together.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren nf nf_idem)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasPcl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Subsets of a copy -/

/-- **The pattern of a closed set determines the facts of all its subsets.** -/
theorem pcl_sub (D : LPat) {w w' : Iterate.{u, v}} {x : Fin D.1.1 → (times w.reg w.unc).Iter w.I} {y : Fin D.1.1 → (times w'.reg w'.unc).Iter w'.I}
    (hx : pcl.Copy D w x) (hy : pcl.Copy D w' y) {n : ℕ} (s : Fin n → Fin D.1.1) :
    (∀ k < 7, ∀ a b c, rel w.reg w.unc k (x (s a)) (x (s b)) (x (s c)) ↔ rel w'.reg w'.unc k (y (s a)) (y (s b)) (y (s c))) ∧
      pcl.Same (w := w) (w' := w') (x ∘ s) (y ∘ s) :=
  ⟨fun k hk _ _ _ => copies_rel D hx hy k hk _ _ _, same_rel fun k hk _ _ _ => copies_rel D hx hy k hk _ _ _⟩

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- The name of a natural number. -/
def nn (J : Type v) (m : ℕ) : Tx J := List.replicate m []

theorem nn_G (g : ℕ → WithBot J) (m : ℕ) : gx (G g) (nn ℕ m) = nn J m := by simp [gx, nn]

theorem nn_us (g : ℕ → WithBot J) (R m : ℕ) : Us g R (nn ℕ m) := fun t ht => by simp [nn] at ht

/-- The facts about one of the points 3 and 4. -/
theorem nn_facts {m : ℕ} (hm : m = 3 ∨ m = 4) {k : ℕ} (hk : k < 7) : ¬ rel r h k (ptx r h (nn J m)) (ptx r h (nn J m)) (ptx r h (nn J m)) := by
  let g : ℕ → WithBot J := fun _ => ⊥
  have mg : Mono g 0 := fun a b _ l => absurd l (Nat.not_lt_zero _)
  rw [rel_tsx, ← nn_G g, tsx_G mg k (nn_us g 0 m) (nn_us g 0 m) (nn_us g 0 m)]
  rcases hm with rfl | rfl <;> interval_cases k <;> decide +kernel

/-- **A place of a pattern has at most one natural number as a value.** -/
theorem place_nn {D : Dat} (P : MainMeasPcl.CP D) (i : Fin D.1) {y z : Fin D.1 → (times r h).Iter J} (hy : CopR r h D y) (hz : CopR r h D z) {m n : ℕ}
    (ey : y i = ptx r h (nn J m)) (ez : z i = ptx r h (nn J n)) : ptx r h (nn J m) = ptx r h (nn J n) := by
  obtain ⟨g, mg, -, rfl⟩ := (cop_char r h P y).mp hy
  obtain ⟨g', mg', -, rfl⟩ := (cop_char r h P z).mp hz
  have on {g : ℕ → WithBot J} (mg : Mono g (nc D)) {A B : Tx ℕ} (a : ∀ t ∈ A.flatten, cr t.1 < nc D) (b : ∀ t ∈ B.flatten, cr t.1 < nc D) :
      ptx r h (gx (G g) A) = ptx r h (gx (G g) B) ↔ eqx A B = true := by
    rw [← eqx_iff r h]; exact eqx_on (S := fun t => cr t.1 < nc D) (fun t t' => G_nlt mg) a b
  have low := nm_low_nc P i i.2
  have nl (m : ℕ) : ∀ t ∈ (nn ℕ m).flatten, cr t.1 < nc D := fun t ht => by simp [nn] at ht
  have e1 := (on mg low (nl m)).mp (ey.trans (congrArg _ (nn_G g m).symm))
  have e2 := (on mg' low (nl n)).mp (ez.trans (congrArg _ (nn_G g' n).symm))
  have := ((on mg low (nl m)).mpr e1).symm.trans ((on mg low (nl n)).mpr e2)
  rwa [nn_G, nn_G] at this

end

/-- **Isomorphic finite sets can lie in different closed sets**: {3} and {4} have the same facts, but no pattern has copies with the values 3 and 4 at one place. -/
theorem pcl_hull_differs (w : Iterate.{u, v}) :
    (∀ k < 7, rel w.reg w.unc k (ptx w.reg w.unc (nn w.I 3)) (ptx w.reg w.unc (nn w.I 3)) (ptx w.reg w.unc (nn w.I 3)) ↔
      rel w.reg w.unc k (ptx w.reg w.unc (nn w.I 4)) (ptx w.reg w.unc (nn w.I 4)) (ptx w.reg w.unc (nn w.I 4))) ∧
    ∀ (D : LPat) (i : Fin D.1.1) (y z : Fin D.1.1 → (times w.reg w.unc).Iter w.I), pcl.Copy D w y → pcl.Copy D w z →
      ¬ (y i = ptx w.reg w.unc (nn w.I 3) ∧ z i = ptx w.reg w.unc (nn w.I 4)) := by
  refine ⟨fun k hk => iff_of_false (nn_facts _ _ (.inl rfl) hk) (nn_facts _ _ (.inr rfl) hk), fun D i y z hy hz ⟨e, e'⟩ => ?_⟩
  have := place_nn w.reg w.unc D.2 i hy hz e e'
  have n (m : ℕ) : Nf (nn w.I m) := ⟨fun L hL => by rw [List.eq_of_mem_replicate hL]; rfl, List.pairwise_replicate.mpr (.inr rfl)⟩
  exact absurd (congrArg List.length (nf_inj w.reg w.unc (n 3) (n 4) this)) (by simp [nn])

/-! ### Constants -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- ω. -/
noncomputable def ptOm : (times r h).Iter J := ptx r h [[(none, [])]]

/-- ω^ω. -/
noncomputable def oo : (times r h).Iter J := ptx r h [[(none, [0])]]

theorem pw_oo : PwT r h (ptOm r h) (ptOm r h) (oo r h : (times r h).Iter J) := ⟨fn 0, 0, rfl, rfl, rfl⟩

theorem om_five : rel r h 5 (ptOm r h : (times r h).Iter J) (ptOm r h) (ptOm r h) := ⟨indA_one r h _, indM_let r h _, (let_cl r h rfl).mpr rfl⟩

/-- ω is the only closed letter x that has a power x^x. -/
theorem om_of {p q : (times r h).Iter J} (c : rel r h 5 p p p) (H : PwT r h p p q) : p = ptOm r h := by
  obtain ⟨t, j, e1, e2, -⟩ := H
  have e := (let_eq r h (nf_idem t) (fn_nf j)).mp ((ptx_nf r h t).symm.trans (e1.symm.trans e2))
  rw [e2] at c
  have := (let_cl r h (fn_nf j)).mp c.2.2
  obtain rfl : j = 0 := by simpa [fn] using this
  exact e2

/-- If ω is a point of a copy, the first closed letter of the copy is ω. -/
theorem bot_of {D : Dat} (P : MainMeasPcl.CP D) {g : ℕ → WithBot J} (m : Mono g (nc D)) {a : ℕ} (ha : a < D.1) (e : ptx r h (gx (G g) (nm D a)) = ptOm r h) :
    g 0 = ⊥ ∧ 0 < nc D := by
  obtain ⟨t, ht, e'⟩ := let_mem r h (A := gx (G g) (nm D a)) (by rw [e]; exact ⟨(om_five r h).1, (om_five r h).2.1⟩)
  rw [gx_fl] at ht
  obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp ht
  have k := (let_eq r h (nf_idem (G g t0)) (show nf ((none, []) : Nm J) = (none, []) from rfl)).mp ((ptx_nf r h _).symm.trans (e'.symm.trans e))
  have k : g (cr t0.1) = ⊥ := congrArg Prod.fst k
  have l := nm_low_nc P a ha t0 h0
  rcases Nat.eq_zero_or_pos (cr t0.1) with c | c
  · rw [c] at k l; exact ⟨k, l⟩
  · exact absurd (k ▸ m 0 _ c l) not_lt_bot

/-- Names without seeds are fixed by the maps that fix ω. -/
theorem cx_G {g : ℕ → WithBot J} (z : g 0 = ⊥) (M : N0) : gx (G g) (cx M ℕ) = cx M J := by
  unfold gx cx rnx
  rw [List.map_map]
  refine List.map_congr_left fun L _ => ?_
  rw [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨_ | i, l⟩ := t
  · exact Prod.ext z rfl
  · exact i.elim

theorem cx_cr (M : N0) {t : Nm ℕ} (ht : t ∈ (cx M ℕ).flatten) : cr t.1 = 0 := by
  obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨K, -, rfl⟩ := List.mem_map.mp hL
  obtain ⟨⟨_ | i, l⟩, -, rfl⟩ := List.mem_map.mp ht
  exacts [rfl, i.elim]

end

/-- **Every point without a seed is a constant of the level**: one pattern, which occurs in every world, has a place with this value in all copies in all worlds. -/
theorem pcl_const (M : N0) : ∃ (D : LPat) (a : Fin D.1.1), (∀ w : Iterate.{u, v}, pcl.Occurs D w) ∧
    ∀ (w : Iterate.{u, v}) (x), pcl.Copy D w x → x a = ptx w.reg w.unc (cx M w.I) := by
  let W : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, PEmpty.{v+1}⟩
  obtain ⟨D, x, hx, s⟩ := in_copy W {ptx W.reg W.unc (cx M W.I), ptOm W.reg W.unc, oo W.reg W.unc} (by simp)
  obtain ⟨a, ea⟩ := s (show ptx W.reg W.unc (cx M W.I) ∈ _ by simp)
  obtain ⟨b, eb⟩ := s (show ptOm W.reg W.unc ∈ _ by simp)
  obtain ⟨c, ec⟩ := s (show oo W.reg W.unc ∈ _ by simp)
  -- the place b has the value ω in all copies
  have om_b {w : Iterate.{u, v}} {y : Fin D.1.1 → (times w.reg w.unc).Iter w.I} (hy : pcl.Copy D w y) : y b = ptOm w.reg w.unc := by
    refine om_of w.reg w.unc ((copies_rel D hx hy 5 (by norm_num) b b b).mp ?_) ((copies_rel D hx hy 6 (by norm_num) b b c).mp ?_)
    · rw [eb]; exact om_five W.reg W.unc
    · rw [eb, ec]; exact pw_oo W.reg W.unc
  have on {w : Iterate.{u, v}} {g : ℕ → WithBot w.I} (mg : Mono g (nc D.1)) (z : g 0 = ⊥) (p : 0 < nc D.1) :
      ptx w.reg w.unc (gx (G g) (nm D.1 a)) = ptx w.reg w.unc (cx M w.I) ↔ eqx (nm D.1 a) (cx M ℕ) = true := by
    rw [← cx_G z M, ← eqx_iff w.reg w.unc]
    exact eqx_on (S := fun t => cr t.1 < nc D.1) (fun t t' => G_nlt mg) (nm_low_nc D.2 a a.2) fun t ht => by rw [cx_cr M ht]; exact p
  obtain ⟨g, m, -, e⟩ := (cop_char W.reg W.unc D.2 x).mp hx
  obtain ⟨z, p⟩ := bot_of W.reg W.unc D.2 m b.2 ((congrFun e b).symm.trans (om_b hx))
  have key := (on (w := W) m z p).mp ((congrFun e a).symm.trans ea)
  refine ⟨D, a, fun w => (occ_bd w.reg w.unc D.2).mpr ⟨fun k => (WithBot.map (PEmpty.elim : PEmpty.{v+1} → w.I) (g k) : WithBot w.I), fun i j l lj => ?_⟩, fun w y hy => ?_⟩
  · exact (show StrictMono (PEmpty.elim : PEmpty.{v+1} → w.I) from fun i => i.elim).withBot_map (show (g i : WithBot PEmpty.{v+1}) < g j from m i j l lj)
  · obtain ⟨g', m', -, e'⟩ := (cop_char w.reg w.unc D.2 y).mp hy
    obtain ⟨z', p'⟩ := bot_of w.reg w.unc D.2 m' b.2 ((congrFun e' b).symm.trans (om_b hy))
    exact (congrFun e' a).trans ((on (w := w) m' z' p').mpr key)

/-- **The constants are exactly the points without a seed**: p is one iff p lies at a place of a copy of some pattern that has the same value in any two copies in
one world. -/
theorem pcl_const_iff (w : Iterate.{u, v}) (p : pcl.Pt w) : (∃ (D : LPat) (a : Fin D.1.1), (∃ x, pcl.Copy D w x ∧ x a = p) ∧
    ∀ (w' : Iterate.{u, v}) (x y), pcl.Copy D w' x → pcl.Copy D w' y → x a = y a) ↔ ∃ M : N0, p = ptx w.reg w.unc (cx M w.I) := by
  constructor
  · rintro ⟨D, a, ⟨x, hx, rfl⟩, H⟩
    have wf : WellFoundedLT (w.I ⊕ₗ w.I) := ⟨Sum.lex_wf w.wf.wf w.wf.wf⟩
    let W : Iterate.{u, v} := ⟨w.θ, w.reg, w.unc, w.I ⊕ₗ w.I⟩
    choose nm hnm using ptx_onto w.reg w.unc (I := w.I)
    have go {σ : w.I → W.I} (hσ : StrictMono σ) : pcl.Copy D W ((fun p => ptx W.reg W.unc (rnx σ (nm p))) ∘ x) :=
      emb_copy w.reg w.unc W.reg W.unc hσ (fun N => (ren_eq w.reg w.unc W.reg W.unc hσ _ _).mpr (hnm _)) D.2 hx
    have := H W _ _ (go (σ := fun i => Sum.inlₗ i) Sum.Lex.inl_strictMono) (go (σ := fun i => Sum.inrₗ i) Sum.Lex.inr_strictMono)
    obtain ⟨M, hM⟩ := no_seed w.reg w.unc (σ := fun i => (Sum.inlₗ i : w.I ⊕ₗ w.I)) (τ := fun i => Sum.inrₗ i) Sum.Lex.inl_strictMono Sum.Lex.inr_strictMono
      (fun i => Sum.Lex.inl_lt_inr i i) this
    exact ⟨M, (hnm _).symm.trans hM⟩
  · rintro ⟨M, rfl⟩
    obtain ⟨D, a, o, H⟩ := pcl_const.{u, v} M
    obtain ⟨x, hx⟩ := o w
    exact ⟨D, a, ⟨x, hx, H w x hx⟩, fun w' x y hx hy => (H w' x hx).trans (H w' y hy).symm⟩

/-! ### Copies as renamings -/

/-- **If a term with an exponent occurs, all copies in all worlds are the images of one copy under embeddings.** The world of this copy has one seed for each closed
letter other than ω. -/
theorem pcl_rigid (D : LPat) (p : Pw D.1) : ∃ (W : Iterate.{u, v}) (c : Fin D.1.1 → (times W.reg W.unc).Iter W.I), Finite W.I ∧ pcl.Copy D W c ∧
    ∀ (w : Iterate.{u, v}) (y : Fin D.1.1 → (times w.reg w.unc).Iter w.I), pcl.Copy D w y → ∃ g, pcl.Emb W w g ∧ y = g ∘ c := by
  let W : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, ULift.{v} (Fin (nc D.1 - 1))⟩
  let g0 (k : ℕ) : WithBot W.I := if l : 0 < k ∧ k - 1 < nc D.1 - 1 then WithBot.some (α := W.I) (ULift.up ⟨k-1, l.2⟩) else ⊥
  have m0 : Mono g0 (nc D.1) := by
    intro a b l lb
    have hb : 0 < b ∧ b - 1 < nc D.1 - 1 := by omega
    simp only [g0, dif_pos hb]
    split_ifs with ha
    · refine WithBot.coe_lt_coe.mpr ?_
      change a - 1 < b - 1
      omega
    · exact WithBot.bot_lt_coe _
  have z0 : g0 0 = ⊥ := dif_neg (by omega)
  refine ⟨W, _, inferInstanceAs (Finite (ULift (Fin _))), (cop_char W.reg W.unc D.2 _).mpr ⟨g0, m0, fun _ => z0, rfl⟩, fun w y hy => ?_⟩
  obtain ⟨g, m, z, rfl⟩ := (cop_char w.reg w.unc D.2 y).mp hy
  have z := z p
  have ex (i : W.I) : ∃ j : w.I, g (i.down.1 + 1) = (j : WithBot w.I) := by
    have l := i.down.2
    have := m 0 (i.down.1 + 1) (by omega) (by omega)
    exact (WithBot.ne_bot_iff_exists.mp (bot_le.trans_lt this).ne').imp fun _ e => e.symm
  choose σ hσ using ex
  have mσ : StrictMono σ := fun i j l => by
    have l' : i.down.1 < j.down.1 := l
    have := m (i.down.1 + 1) (j.down.1 + 1) (by omega) (by have := j.down.2; omega)
    rw [hσ, hσ] at this
    exact WithBot.coe_lt_coe.mp this
  have key (k : ℕ) (hk : k < nc D.1) : (g0 k).map σ = g k := by
    rcases Nat.eq_zero_or_pos k with rfl | c
    · rw [z0, z]; rfl
    · have l : 0 < k ∧ k - 1 < nc D.1 - 1 := by omega
      simp only [g0, dif_pos l]
      have := hσ (ULift.up ⟨k-1, l.2⟩)
      simp only [show k - 1 + 1 = k by omega] at this
      rw [this]; rfl
  choose nam hnam using ptx_onto W.reg W.unc (I := W.I)
  have e (N : Tx W.I) : ptx w.reg w.unc (rnx σ (nam (ptx W.reg W.unc N))) = ptx w.reg w.unc (rnx σ N) := (ren_eq W.reg W.unc w.reg w.unc mσ _ _).mpr (hnam _)
  refine ⟨fun q => ptx w.reg w.unc (rnx σ (nam q)), ⟨σ, mσ, e⟩, funext fun a => ?_⟩
  rw [Function.comp_apply, e]
  refine congrArg (ptx w.reg w.unc) ?_
  unfold rnx gx
  rw [List.map_map]
  refine List.map_congr_left fun L hL => ?_
  rw [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  exact Prod.ext (key _ (nm_low_nc D.2 a a.2 t (List.mem_flatten.mpr ⟨L, hL, ht⟩))).symm rfl

/-- The pattern of {0, 1, ω}. -/
def zoo : LPat := ⟨typN ([[], [[]], [[(none, [])]]] : List (Tx ℕ)), by decide +kernel⟩

/-- **For the closed set {0, 1, ω} this is false**: ω may be exchanged for a seed, but every embedding fixes ω. -/
theorem pcl_free (w : Iterate.{u, v}) [ne : Nonempty w.I] : ∃ c x, pcl.LeastCopy zoo w c ∧ pcl.Copy zoo w x ∧ ∀ g, pcl.Emb w w g → x ≠ g ∘ c := by
  obtain ⟨i⟩ := ne
  have n1 : nc zoo.1 = 1 := by decide +kernel
  have np : ¬ Pw zoo.1 := by
    have : ∀ a < zoo.1.1, ∀ t ∈ (nm zoo.1 a).flatten, t.2 = [] := by decide +kernel
    rintro ⟨a, ha, t, ht, c⟩; exact c (this a ha t ht)
  have e2 : nm zoo.1 2 = [[(none, [])]] := by decide +kernel
  have m (g : ℕ → WithBot w.I) : Mono g (nc zoo.1) := fun a b l lb => by omega
  have cp (g : ℕ → WithBot w.I) : CopR w.reg w.unc zoo.1 fun a => ptx w.reg w.unc (gx (G g) (nm zoo.1 a)) :=
    (cop_char w.reg w.unc zoo.2 _).mpr ⟨g, m g, fun p => absurd p np, rfl⟩
  obtain ⟨g0, z0, low⟩ := exists_low w.I
  obtain ⟨-, c, l⟩ := least_copy w.reg w.unc zoo.2 z0 low (cp g0)
  refine ⟨fun a : Fin zoo.1.1 => ptx w.reg w.unc (gx (G g0) (nm zoo.1 a)), fun a : Fin zoo.1.1 => ptx w.reg w.unc (gx (G fun _ => (i : WithBot w.I)) (nm zoo.1 a)),
    ⟨c, l⟩, cp fun _ => (i : WithBot w.I), ?_⟩
  rintro g ⟨σ, -, e⟩ k
  have k := congrFun k ⟨2, by decide +kernel⟩
  have k : ptx w.reg w.unc (gx (G fun _ => (i : WithBot w.I)) (nm zoo.1 2)) = g (ptx w.reg w.unc (gx (G g0) (nm zoo.1 2))) := k
  rw [e2, e] at k
  have k : ptx w.reg w.unc [[(some i, [])]] = ptx w.reg w.unc [[(Option.map σ (g0 0), [])]] := k
  rw [z0] at k
  exact absurd (congrArg Prod.fst ((let_eq w.reg w.unc rfl rfl).mp k)) (by change ¬ (some i = none); simp)

/-! ### The results together -/

/-- **The level of finite closed sets for order, sums and products**: it passes the test, for all worlds; condition F; every finite set lies in a copy; the pattern of
the least closed set is a primitive recursive function of names. No large cardinal is used. -/
theorem pcl_all : (pcl.{u, v}).Passes ∧ (pcl.{u, v}).Common ∧ (pcl.{u, v}).Few ∧ (pcl.{u, v}).Lies ∧ Primrec (pat : List (Tx ℕ) → Dat) ∧
    ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (V : List (Tx ℕ)), MainMeasPcl.CP (pat V) ∧ Is r h (pat V) (ptS r h (hull V)) ∧
      ∀ S', Cl r h S' → ptS r h V ⊆ S' → ptS r h (hull V) ⊆ S' :=
  ⟨pcl_passes, pcl_common, pcl_few, pcl_lies, pat_primrec, fun r h V => ⟨(pat_cp r h V).1, (pat_cp r h V).2, fun _ C => hull_least r h V C⟩⟩

end LogicUnity.CrossRepo.MainBench

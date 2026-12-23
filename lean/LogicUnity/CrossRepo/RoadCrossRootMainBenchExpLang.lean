import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchSumLang

/-!
# Decomposed patterns with a bound for the numbers j

* `Level.sub`: a level with fewer patterns; `sub_four`: Occ, Least, Compare and Agree are inherited, Recover is not.
* `decompN N`: the decomposed patterns with the maps x ↦ x·ω^(ω^j) for j < N only. `decompN_lang`: this is a level of a finite language.
  `decompN_four`, `decompN_not_recover`: it passes the first four parts and **fails exactly `Recover`**, along every index order.
* `decomp_not_lang`: the level with all j, which passes, is not a level of a finite language.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe a b u v

/-- The level with the patterns that satisfy R. -/
def Level.sub (L : Level.{a, b}) (R : L.Pat → Prop) [DecidablePred R] (hR : PrimrecPred R) : Level.{a, b} :=
  letI : Primcodable (Subtype R) := Primcodable.subtype hR
  { Pat := Subtype R
    size := fun p => L.size p.1
    size_comp := L.size_comp.comp (Primrec.subtype_val (hp := hR)).to_comp
    World := L.World
    Pt := L.Pt
    Copy := fun p => L.Copy p.1
    Emb := L.Emb }

/-- Four of the five parts go over to a level with fewer patterns. -/
theorem Level.sub_four {L : Level.{a, b}} {R : L.Pat → Prop} [DecidablePred R] (hR : PrimrecPred R) (h1 : ∀ w, L.Occ w) (h2 : L.Uniform) :
    (∀ w, (L.sub R hR).Occ w) ∧ (∀ w, (L.sub R hR).Least w) ∧ (∀ w, (L.sub R hR).Compare w) ∧ ∀ w w', (L.sub R hR).Agree w w' := by
  letI : Primcodable (Subtype R) := Primcodable.subtype hR
  have val : Computable (Subtype.val : Subtype R → L.Pat) := (Primrec.subtype_val (hp := hR)).to_comp
  have U : (L.sub R hR).Uniform := by
    obtain ⟨t, ht, H⟩ := h2
    refine ⟨fun q => t ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)), ?_, fun w p q hp hq => H w p.1 q.1 hp hq⟩
    have nm : Computable fun p : Subtype R × ℕ => ((p.1.1, p.2) : L.Pat × ℕ) := (val.comp Computable.fst).pair Computable.snd
    exact ht.comp ((nm.comp Computable.fst).pair (nm.comp Computable.snd))
  refine ⟨fun w => ?_, fun w => (U.compare w).least, U.compare, U.agree⟩
  obtain ⟨D, hD⟩ := h1 w
  exact ⟨fun p => D p.1, hD.comp val⟩

/-- All codes of facts belong to the old kinds or to maps with j < N. -/
def Low (N : ℕ) (D : DPat) : Prop := ∀ f ∈ D.1.2, f.1.1 < 5 + N

instance (N : ℕ) : DecidablePred (Low N) := fun D => by unfold Low; infer_instance

theorem low_primrec (N : ℕ) : PrimrecPred (Low N) :=
  MainMeasMov.pr_all (P := fun (_ : DPat) (f : Cd × Bool) => f.1.1 < 5 + N)
    (Primrec.snd.comp (Primrec.subtype_val (hp := isFull_primrec)))
    (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const (5+N)))

set_option linter.checkUnivs false in
/-- **Decomposed patterns with maps x ↦ x·ω^(ω^j) for j < N.** -/
noncomputable def decompN (N : ℕ) : Level.{max (u+1) (v+1), max (u+1) v} :=
  (decomp.{u, v}).sub (Low N) (low_primrec N)

theorem decompN_four (N : ℕ) : (∀ w, (decompN.{u, v} N).Occ w) ∧ (∀ w, (decompN.{u, v} N).Least w) ∧ (∀ w, (decompN.{u, v} N).Compare w) ∧
    ∀ w w', (decompN.{u, v} N).Agree w w' := 
  Level.sub_four (L := decomp.{u, v}) (low_primrec N) decomp_occ decomp_uniform

/-- **With a bound for j recovery fails, along every index order.** -/
theorem decompN_not_recover (N : ℕ) (w : Iterate.{u, v}) : ¬ (decompN.{u, v} N).Recover w w := by
  intro H
  obtain ⟨g, k, n⟩ := bounded_facts w.reg w.unc w.I N
  have : (decompN.{u, v} N).Carries w w g := fun (D : {D // Low N D}) x hx => by
    refine (k _ x).copy (fun f hf => ?_) hx
    obtain ⟨c, hc, hi, rfl⟩ := mem_patx.mp hf
    have l := D.2 c hc
    simp only [factx]
    split_ifs
    · trivial
    · trivial
    · change c.1.1 - 5 < N
      omega
  obtain ⟨σ, hσ, e⟩ := (emb_iff w.reg w.unc g).mp ((H g).mp this)
  exact n σ hσ e

/-- One symbol with three places for each kind of fact. -/
abbrev decLang (N : ℕ) : Lang := ⟨Fin (5+N), fun _ => 3⟩

/-- With a bound for j the level is one of a finite language. -/
theorem decompN_lang (N : ℕ) : (decompN.{u, v} N).OfLang (decLang N) := by
  let co {A : Type} (f : A → ℕ) (s : Fin (5+N)) (x : Fin 3 → A) : Cd := (s.val, f (x 0), f (x 1), f (x 2))
  have hi {n : ℕ} (s : Fin (5+N)) (x : Fin 3 → Fin n) : In n (co Fin.val s x) := ⟨(x 0).2, (x 1).2, (x 2).2⟩
  refine ⟨fun (w : Iterate.{u, v}) s (y : Fin 3 → (plus w.reg w.unc).Iter w.I) => fholds w.reg w.unc y (factx (co Fin.val s id) (hi s id)),
    fun _ => True, fun (D : {D // Low N D}) s (x : Fin 3 → Fin D.1.1.1) => (co Fin.val s x, true) ∈ D.1.1.2,
    fun (D : {D // Low N D}) s (x : Fin 3 → Fin D.1.1.1) => (co Fin.val s x, false) ∈ D.1.1.2,
    fun (D : {D // Low N D}) (w : Iterate.{u, v}) (c : Fin D.1.1.1 → (plus w.reg w.unc).Iter w.I) => ?_⟩
  -- the fact of a code at given places
  have key {n : ℕ} (c : Fin n → (plus w.reg w.unc).Iter w.I) (s : Fin (5+N)) (x : Fin 3 → Fin n) :
      fholds w.reg w.unc (c ∘ x) (factx (co Fin.val s id) (hi s id)) ↔ fholds w.reg w.unc c (factx (co Fin.val s x) (hi s x)) := by
    have : factx (co Fin.val s x) (hi s x) = (factx (co Fin.val s id) (hi s id)).map x := by
      simp only [factx, fact, co]
      split_ifs <;> rfl
    rw [this, fholds_map]
  constructor
  · intro H
    refine ⟨trivial, fun s x => ⟨fun m => ?_, fun m => ?_⟩⟩
    · exact (key c s x).mpr ((H _ (mem_patx.mpr ⟨_, m, hi s x, rfl⟩)).mpr rfl)
    · exact fun k => Bool.false_ne_true ((H _ (mem_patx.mpr ⟨_, m, hi s x, rfl⟩)).mp ((key c s x).mp k))
  · rintro ⟨-, H⟩ g hg
    obtain ⟨⟨⟨k, i, j, l⟩, b⟩, hf, h3, rfl⟩ := mem_patx.mp hg
    have := H ⟨k, D.2 _ hf⟩ ![⟨i, h3.1⟩, ⟨j, h3.2.1⟩, ⟨l, h3.2.2⟩]
    cases b
    · exact iff_of_false (fun t => this.2 hf ((key c _ _).mpr t)) Bool.false_ne_true
    · exact iff_of_true ((key c _ _).mp (this.1 hf)) rfl

/-- Two points 1 and ω^(ω^j), with the facts that name them. -/
def powP (j : ℕ) : List (Fx 2 × Bool) :=
  [(.base (.one 0), true), (.ind 0, true), (.ind 1, true), (.base (.lt 0 1), true), (.base (.lt 1 0), false), (.mul j 0 1, true)]

theorem powP_full (j : ℕ) : Full (powP j) := by
  refine ⟨fun a => .ind a ?_, fun a b n _ _ => ?_⟩
  · fin_cases a <;> simp [powP]
  · fin_cases a <;> fin_cases b
    · exact absurd rfl n
    · exact ⟨true, by simp [powP]⟩
    · exact ⟨false, by simp [powP]⟩
    · exact absurd rfl n

/-- The code of `powP`. -/
def powD (j : ℕ) : DPat := ⟨(2, (powP j).map fun f => (codex f.1, f.2)), (isFull_iff _).mpr (by
  have := powP_full j
  rw [← patx_code (powP j)] at this
  exact this)⟩

theorem powD_copy (j : ℕ) (w : Iterate.{u, v}) (x : Fin 2 → (plus w.reg w.unc).Iter w.I) :
    decomp.Copy (powD j) w x ↔ x = ![pt w.reg w.unc [(none, [])], pt w.reg w.unc [(none, [j])]] := by
  have e : (patx (powD j).1 : List (Fx 2 × Bool)) = powP j := patx_code (powP j)
  refine (iff_of_eq (congrArg (fun P => Cop w.reg w.unc P x) e)).trans ?_
  have one : pt w.reg w.unc ([(none, [])] : Tm w.I) < pt w.reg w.unc [(none, [j])] := by
    have m : imul w.reg w.unc j (pt w.reg w.unc ([(none, [])] : Tm w.I)) = pt w.reg w.unc [(none, [j])] := by
      rw [imul_name]; rfl
    rw [← m]; exact lt_mul w.reg w.unc j (ind_ne w.reg w.unc (ind_pt w.reg w.unc _))
  have m : imul w.reg w.unc j (pt w.reg w.unc ([(none, [])] : Tm w.I)) = pt w.reg w.unc [(none, [j])] := by
    rw [imul_name]; rfl
  constructor
  · intro H
    have h0 : x 0 = pt w.reg w.unc [(none, [])] := (H (.base (.one 0), true) (by simp [powP])).mpr rfl
    have h1 : imul w.reg w.unc j (x 0) = x 1 := (H (.mul j 0 1, true) (by simp [powP])).mpr rfl
    funext i
    fin_cases i
    · exact h0
    · change x 1 = _
      rw [← h1, h0, m]; rfl
  · rintro rfl f hf
    simp only [powP, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_true rfl rfl
    · exact iff_of_true (ind_pt w.reg w.unc _) rfl
    · exact iff_of_true (ind_pt w.reg w.unc _) rfl
    · exact iff_of_true one rfl
    · exact iff_of_false one.asymm Bool.false_ne_true
    · exact iff_of_true m rfl

/-- **The level with all j is not a level of a finite language**: two points have infinitely many sets of copies. -/
theorem decomp_not_lang (w : Iterate.{u, v}) (S : Lang) : ¬ (decomp.{u, v}).OfLang S := by
  intro H
  let c (j : ℕ) : Fin 2 → (plus w.reg w.unc).Iter w.I := ![pt w.reg w.unc [(none, [])], pt w.reg w.unc [(none, [j])]]
  have inC (j : ℕ) : {c j} ∈ (decomp.{u, v}).copySets w 2 :=
    ⟨powD j, rfl, Set.ext fun x => (powD_copy j w x).symm⟩
  refine Set.infinite_of_injective_forall_mem (f := fun j => ({c j} : Set _)) (fun i j e => ?_) inC (H.few_copies w 2)
  have : c i 1 = c j 1 := congrFun (Set.singleton_injective e) 1
  have := (pt_eq_iff w.reg w.unc _ _).mp this
  have : ([(none, [i])] : Tm w.I) = [(none, [j])] := this
  simpa using this

end LogicUnity.CrossRepo.MainBench

import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrName
import LogicUnity.CrossRepo.RoadCrossRootMainBenchUipRam

/-!
# The partition property of the points, proved with the calculus of closed sets

`ramsey_nor`: for each finite tuple p of points along ℕ and each colouring with finitely many colours there is an embedding h of the points such that h ∘ g ∘ p has the same colour for all
embeddings g. An embedding (`EmbN`) is an increasing map that keeps and reflects the relations between points. The proof uses closed hulls, representation (`rep_nor`) and recovery (`rec_nor`).
-/

namespace LogicUnity.CrossRepo.MainBenchUip
open Set
open LogicUnity.CrossRepo.MainMeasCalc LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainMeasShe
open LogicUnity.CrossRepo.MainMeasStr
open LogicUnity.CrossRepo.MainBench (Ax)
open LogicUnity.CrossRepo.MainMeasOt (Nor)

set_option autoImplicit false

/-- **An embedding of the points**: increasing, and the relations of all tuples are the same before and after. -/
def EmbN (g : Nor ℕ → Nor ℕ) : Prop := StrictMono g ∧ ∀ (n : ℕ) (x : Fin n → Nor ℕ), fsN (g ∘ x) = fsN x

/-- The relations of a part of a tuple. -/
theorem fs_part {n m : ℕ} {x y : Fin m → Nor ℕ} (e : fsN x = fsN y) (s : Fin n → Fin m) : fsN (x ∘ s) = fsN (y ∘ s) := by
  refine fs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext a b c; exact congrFun (congrFun (congrFun (congrArg Fs.S e) (s a)) (s b)) (s c)
  · funext a; exact congrFun (congrArg Fs.C e) (s a)
  · funext a; exact congrFun (congrArg Fs.O e) (s a)
  · funext a; exact congrFun (congrArg Fs.I e) (s a)
  · funext a b c; exact congrFun (congrFun (congrFun (congrArg Fs.T e) (s a)) (s b)) (s c)
  · funext a; exact congrFun (congrArg Fs.M e) (s a)
  · funext a b; exact congrFun (congrFun (congrArg Fs.X e) (s a)) (s b)

/-- Every tuple is part of a copy of a pattern. -/
theorem in_copy {n : ℕ} (x : Fin n → Nor ℕ) : ∃ D, Ax D ∧ ∃ y : Fin D.1 → Nor ℕ, CopN D y ∧ ∃ s, x = y ∘ s := by
  obtain ⟨m, y, s, -, C, e, -⟩ := in_hull reg1 unc1 (it reg1 unc1 ∘ x)
  have C' : ClN (range ((it reg1 unc1).symm ∘ y)) := by
    rw [← closed_names reg1 unc1, ← range_comp, MainMeasStr.pull]; exact C
  obtain ⟨D, A, z, hz, r⟩ := (rep_nor _).mp ⟨finite_range _, C'⟩
  have (a : Fin n) : ∃ i, z i = x a := by
    have : x a ∈ range z := by
      rw [r]
      refine ⟨s a, ?_⟩
      have := congrFun e a
      change (it reg1 unc1).symm (y (s a)) = x a
      rw [OrderIso.symm_apply_eq]; exact this.symm
    exact this
  choose t ht using this
  exact ⟨D, A, z, hz, t, funext fun a => (ht a).symm⟩

/-- **The embeddings are the shifts.** -/
theorem embN_iff (g : Nor ℕ → Nor ℕ) : EmbN g ↔ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ L, g L = Nor.map σ L := by
  rw [← rec_nor g]
  constructor
  · rintro ⟨m, e⟩ D - x ⟨hx, h⟩
    exact ⟨m.comp hx, (e _ x).trans h⟩
  · intro H
    refine ⟨fun L M l => ?_, fun n x => ?_⟩
    · obtain ⟨D, A, y, hy, s, e⟩ := in_copy ![L, M]
      have e0 : L = y (s 0) := congrFun e 0
      have e1 : M = y (s 1) := congrFun e 1
      rw [e0, e1] at l ⊢
      exact (H D A y hy).1 (hy.1.lt_iff_lt.mp l)
    · obtain ⟨D, A, y, hy, s, rfl⟩ := in_copy x
      exact fs_part ((H D A y hy).2.trans hy.2.symm) s

/-- Only finitely many indices matter for a point. -/
theorem map_fin (L : Nor ℕ) : ∃ N : ℕ, ∀ σ τ : ℕ → ℕ, (∀ i < N, σ i = τ i) → Nor.map σ L = Nor.map τ L := by
  have H : ∀ M : Tm ℕ, ∃ N : ℕ, ∀ σ τ : ℕ → ℕ, (∀ i < N, σ i = τ i) → M.map (ren σ) = M.map (ren τ) := by
    intro M
    induction M with
    | nil => exact ⟨0, fun _ _ _ => rfl⟩
    | cons t M ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨_ | i, l⟩ := t
      · exact ⟨N, fun σ τ h => by rw [List.map_cons, List.map_cons, hN σ τ h]; rfl⟩
      · refine ⟨max N (i+1), fun σ τ h => ?_⟩
        rw [List.map_cons, List.map_cons, hN σ τ fun k hk => h k (hk.trans_le (le_max_left _ _))]
        simp only [ren, Option.map_some, h i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))]
  obtain ⟨N, hN⟩ := H L.1
  exact ⟨N, fun σ τ h => congrArg nor (hN σ τ h)⟩

/-- The index of a seed can be read from its point. -/
theorem map_seed (σ : ℕ → ℕ) (i : ℕ) : Nor.map σ (nor [(some i, [])]) = nor [(some (σ i), [])] := rfl

theorem seed_inj {i k : ℕ} (e : (nor [(some i, [])] : Nor ℕ) = nor [(some k, [])]) : i = k := by
  have : ([(some i, [])] : Tm ℕ) = [(some k, [])] := congrArg Subtype.val e
  simpa using this

/-- **The partition property of the points along ℕ.** -/
theorem ramsey_nor {n r : ℕ} (p : Fin n → Nor ℕ) (c : (Fin n → Nor ℕ) → Fin r) : ∃ h, EmbN h ∧ ∃ d, ∀ g, EmbN g → c (h ∘ g ∘ p) = d := by
  choose N hN using fun a => map_fin (p a)
  let M := Finset.univ.sup N
  let ext (s : Fin M → ℕ) (i : ℕ) : ℕ := if h : i < M then s ⟨i, h⟩ else 0
  obtain ⟨φ, hφ, d, H⟩ := ramsey M fun s => c fun a => Nor.map (ext s) (p a)
  have E : EmbN (Nor.map φ) := (embN_iff _).mpr ⟨φ, hφ, fun _ => rfl⟩
  refine ⟨Nor.map φ, E, d, fun g G => ?_⟩
  obtain ⟨σ, hσ, e⟩ := (embN_iff g).mp G
  obtain ⟨ρ, -, e'⟩ := (embN_iff (Nor.map φ ∘ g)).mp ⟨E.1.comp G.1, fun n x => (E.2 n (g ∘ x)).trans (G.2 n x)⟩
  have rel (i : ℕ) : ρ i = φ (σ i) := by
    have := e' (nor [(some i, [])])
    rw [Function.comp, e, map_seed, map_seed, map_seed] at this
    exact (seed_inj this).symm
  rw [← H (fun i : Fin M => σ i) fun i k l => hσ l]
  refine congrArg c (funext fun a => (e' (p a)).trans (hN a _ _ fun i hi => ?_))
  have : i < M := hi.trans_le (Finset.le_sup (Finset.mem_univ a))
  simp only [ext, this, dif_pos, rel, Function.comp]

end LogicUnity.CrossRepo.MainBenchUip

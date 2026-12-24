import LogicUnity.CrossRepo.RoadMixedRowsProg
/-! Controls of the second reader for `RoadMixedRows*`. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.MixedRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open Frt

/-! ### What the reader uses -/

theorem run_fst : ∀ (Z Z' : Pat) (H : List Shp) (st : List Ent), Z.map Prod.fst = Z'.map Prod.fst → run H st Z = run H st Z'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | r :: Z, r' :: Z', H, st, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨a, b⟩ := h
    have f : ∀ q q' : Row × ℕ, q.1 = q'.1 → fe q = fe q' := fun q q' e => by simp [fe, e]
    have s : ∀ q q' : Row × ℕ, q.1 = q'.1 → shp q = shp q' := fun q q' e => by simp [shp, f q q' e, e]
    have n : ∀ x, nam x r = nam x r' := fun x => by simp [nam, f r r' a, a]
    have any : ∀ (x : ℕ) (Z Z' : Pat), Z.map Prod.fst = Z'.map Prod.fst → Z.any (fun q => fe q = x) = Z'.any (fun q => fe q = x) := by
      intro x Z Z' h
      have : ∀ Z : Pat, Z.any (fun q => fe q = x) = (Z.map Prod.fst).any (fun q => q.headD 0 = x) := fun Z => by simp [List.any_map, Function.comp_def, fe]
      rw [this, this, h]
    have k : ∀ x t, isKid x r t Z = isKid x r' t Z' := by
      intro x t
      match Z, Z', b with
      | [], [], _ => simp [isKid]
      | [], _ :: _, b => simp at b
      | _ :: _, [], b => simp at b
      | q :: Z, q' :: Z', b =>
        have c := any x _ _ b
        simp only [List.map_cons, List.cons.injEq] at b
        unfold isKid
        rw [s r r' a, c]
        simp only [s q q' b.1]
    simp only [run, n, s r r' a, k]
    rw [run_fst Z Z' _ _ b]
/-- The reader uses the entries of the rows only; the number beside each row is not looked at. -/
theorem read_fst {U V : Pat} (h : U.map Prod.fst = V.map Prod.fst) : read U = read V :=
  run_fst _ _ _ _ (by rw [List.map_drop, List.map_drop, h])
/-- On canonical codes the reader loses nothing. -/
theorem read_inj {u v : QiCode} (h : read u.val = read v.val) : u = v :=
  rcov_antisymm (by unfold RCov; rw [h]; exact RCov.refl v.val) (by unfold RCov; rw [h]; exact RCov.refl v.val)
/-- So a canonical code is fixed by the entries of its rows. -/
theorem fst_inj {u v : QiCode} (h : u.val.map Prod.fst = v.val.map Prod.fst) : u = v := read_inj (read_fst h)

/-! ### What the order alone gives -/

/-- "Equal or before" has both properties, too. So the two theorems, as properties of some relation, say nothing; what counts is which relation it is. -/
theorem order_wqo : (∀ {u v : QiCode}, (u = v ∨ before u v) → ¬ before v u) ∧ WellQuasiOrdered fun u v : QiCode => u = v ∨ before u v := by
  refine ⟨?_, fun f => ?_⟩
  · rintro u v (rfl | h) k
    · exact not_before (RCov.refl _) k
    · exact not_before (RCov.refl _) (RoadFiniteProof.Aud.before_trans_free _ _ _ h k)
  · obtain ⟨i, j, l, h⟩ := rcov_wqo f
    exact ⟨i, j, l, le_of_rcov h⟩

/-! ### ⊑ is not the order -/

def srcU : Mixed := .move .seed .seed 1 (fun _ => .seed) [0]
def srcV : Mixed := .raise (.move .seed .seed 0 (fun _ => .seed) [])
theorem legU : srcU.legal := by
  unfold srcU; simp only [Mixed.legal]; refine ⟨trivial, trivial, fun _ => trivial, ?_⟩
  intro j h
  have e : j = 0 := by simpa [lower] using h
  subst e; exact .inl rfl
theorem legV : srcV.legal := by unfold srcV; simp only [Mixed.legal]; refine ⟨trivial, trivial, fun _ => trivial, ?_⟩; intro j h; simp [lower] at h
noncomputable def cU : QiCode := pack epsilon_jump srcU legU
noncomputable def cV : QiCode := pack epsilon_jump srcV legV
theorem ex_pack (p : Mixed) (l : p.legal) : ex (pack epsilon_jump p l) = form p := by
  have e := RoadFiniteProof.Aud.realize_toExpr_free (ex_printable (pack epsilon_jump p l)) (GeminiFiniteProofWired.hsorted_to_heredPairwise (ex_sorted (pack epsilon_jump p l)))
  rw [← canonical_form l, ← unpack_pack epsilon_jump p l]
  show _ = form (canonical _)
  rw [canonical_form (code_legal _)]; rfl
theorem exU : form srcU = .move 0 .seed .seed [(some .seed, 0)] := by rfl
theorem exV : form srcV = .move 1 .seed .seed [] := by rfl
theorem cU_lt : before cU cV := by rw [before_ex, cU, cV, ex_pack, ex_pack, exU, exV]; rfl
theorem not_cov : ¬ RCov cU.val cV.val := by
  rw [rcov_iff, cU, cV, ex_pack, ex_pack, exU, exV]
  intro h
  have := h.has (x := .k) (by simp [Has, cE, pc, bl])
  simp [Has, cE, pc, bl, fp, pad] at this
/-- Two canonical codes that ⊑ does not compare. So ⊑ is a proper part of the order, and not linear. -/
theorem incomparable : ∃ u v : QiCode, before u v ∧ ¬ RCov u.val v.val ∧ ¬ RCov v.val u.val :=
  ⟨cU, cV, cU_lt, not_cov, fun h => not_before h cU_lt⟩

/-! ### The earlier covering, by trees, is a part of ⊑ -/

theorem rcov_of_tree {u v : QiCode} (h : Four.Emb (th 0 (ex u)) (th 0 (ex v))) : RCov u.val v.val :=
  (rcov_iff u v).mpr (.mat (by simp [Lab.dir]) (inc_of_emb (ex_printable u) (ex_printable v) h) (.nil _ _))

/-! ### ⊑ is not equality -/

def srcW : Mixed := .move .seed .seed 0 (fun _ => .seed) []
theorem legW : srcW.legal := by unfold srcW; simp only [Mixed.legal]; refine ⟨trivial, trivial, fun _ => trivial, ?_⟩; intro j h; simp [lower] at h
theorem exW : form srcW = .move 0 .seed .seed [] := by rfl
theorem proper : ∃ u v : QiCode, u ≠ v ∧ RCov u.val v.val := by
  refine ⟨pack epsilon_jump srcW legW, cV, ?_, ?_⟩
  · intro e
    have := congrArg ex e
    rw [cV, ex_pack, ex_pack, exW, exV] at this; cases this
  · rw [rcov_iff, cV, ex_pack, ex_pack, exW, exV]; exact rem_iff.mp (by decide)

end LogicUnity.CrossRepo.MixedRows
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if "LogicUnity.CrossRepo.RoadMixedRows".isPrefixOf m then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
#print axioms LogicUnity.CrossRepo.MixedRows.incomparable
#print axioms LogicUnity.CrossRepo.MixedRows.fst_inj

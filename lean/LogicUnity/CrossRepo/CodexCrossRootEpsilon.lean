import LogicUnity.CrossRepo.CodexCrossRootHighGraph
import LogicUnity.CrossRepo.CodexCrossRootPrime

/-!
# CROSS-ROOT. Epsilon and arbitrary index jumps on chain names

A computable graph covering the entire height, joined at C, supplies
both the forward function and its inverse on epsilon numbers.
-/

namespace LogicUnity.CrossRepo.CodexCrossRoot
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc.Gen (isName isName_iff)
open RoadCrossRoot.Walk
open RoadCrossRoot.NOrdE (EpsP ix index_program)
open RoadCrossRoot.CtoA (eq_of eq_self beq_comp low ex_name om_low)
open RoadCrossRoot.Plain.PlainArith (total_search sum_program ord3 ord3_computable)
open Alexander313.Carlson (coreBound)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4500
set_option maxHeartbeats 800000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep

theorem graph_full : GraphOn (fun x => x < height εF) := by
  obtain ⟨A,a,s,c⟩ := graph_low
  obtain ⟨B,b,t,d⟩ := graph_high
  let G : Bool × ℕ → Option (CutAddr × CutAddr) := fun p => cond p.1 (A p.2) (B p.2)
  have g : Computable G := Computable.cond .fst (a.comp .snd) (b.comp .snd)
  refine graph_from G g ?_ ?_
  · rintro ⟨u,n⟩ i j h
    cases u
    · exact t _ _ _ h
    · exact s _ _ _ h
  · intro x h
    rcases lt_or_ge x coreBound with l|l
    · obtain ⟨n,i,j,e,u,v⟩ := c x l
      exact ⟨(true,n),i,j,e,u,v⟩
    · obtain ⟨n,i,j,e,u,v⟩ := d x ⟨l.trans epsilon_jump.normal.strictMono.le_apply,
        RoadCrossRoot.Calc.Gen.Wide.height_index h⟩
      exact ⟨(false,n),i,j,e,u,v⟩

private theorem select_graph {F : O → O} {G : ℕ → Option (CutAddr × CutAddr)}
    (cG : Computable G)
    (s : ∀ k i j, G k = some (i,j) → ∃ x, Nm i x ∧ Nm j (F x))
    {b : CutAddr → Bool} (cb : Computable b)
    (h : ∀ i, b i = true → ∃ x, Nm i x ∧ ∃ k j u, G k = some (j,u) ∧ Nm j x) :
    ∃ f : CutAddr → CutAddr, Computable f ∧ ∀ i x, b i = true → Nm i x → Nm (f i) (F x) := by
  let p : CutAddr → ℕ → Option CutAddr := fun i k => (G k).bind fun q =>
    cond (ord3 (i,q.1) == 1) (some q.2) none
  have cp : Computable fun q : CutAddr × ℕ => p q.1 q.2 := by
    have t : Computable fun q : (CutAddr × ℕ) × CutAddr × CutAddr =>
        cond (ord3 (q.1.1,q.2.1) == 1) (some q.2.2) none :=
      Computable.cond (beq_comp (ord3_computable.comp ((Computable.fst.comp .fst).pair
        (Computable.fst.comp .snd))) 1) (Computable.option_some.comp (Computable.snd.comp .snd))
        (.const _)
    exact Computable.option_bind (cG.comp .snd) t.to₂
  obtain ⟨f,cg,a⟩ := total_search cp cb (d:=fun i => i) .id fun i t => by
    obtain ⟨x,di,k,j,u,e,dj⟩ := h i t
    exact ⟨k,by simp [p,e,eq_self di dj]⟩
  refine ⟨f,cg,fun i x t di => ?_⟩
  obtain ⟨k,e⟩ := a i t
  obtain ⟨⟨j,u⟩,q,z⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨y,dj,du⟩ := s _ _ _ q
  dsimp only at z
  cases r : ord3 (i,j) == 1 with
  | false => rw [r] at z; cases z
  | true =>
    rw [r,cond_true] at z
    rw [← Option.some.inj z,eq_of (beq_iff_eq.mp r) di dj]
    exact du

/-- The public target EpsP. -/
theorem epsP : RoadCrossRoot.NOrdE.EpsP := by
  obtain ⟨G,c,s,a⟩ := graph_full
  have ci : Computable fun i : CutAddr => isName i := by comp
  obtain ⟨f,cf,h⟩ := select_graph (F:=εF) c s ci fun i t => by
    obtain ⟨x,d⟩ := isName_iff.mp t
    obtain ⟨k,j,u,e,v,_⟩ := a _ (low d)
    exact ⟨x,d,k,j,u,e,v⟩
  exact ⟨f,cf,fun i x d => h i x (isName_iff.mpr ⟨x,d⟩) d⟩

theorem ix_program : ∃ f : CutAddr → CutAddr, Computable f ∧ ∀ i x, Nm i x → Nm (f i) (ix x) :=
  index_program epsP

/-- The increment may be an arbitrary named ordinal below the height. -/
theorem arbitrary_jump : ∃ f : CutAddr × CutAddr → CutAddr, Computable f ∧
    ∀ i j x y, Nm i x → Nm j y → Nm (f (i,j)) (ε_ (ix x+y)) := by
  obtain ⟨E,cE,hE⟩ := epsP
  obtain ⟨I,cI,hI⟩ := ix_program
  obtain ⟨S,cS,hS⟩ := sum_program
  exact ⟨fun p => E (S (I p.1,p.2)),cE.comp (cS.comp ((cI.comp .fst).pair .snd)),
    fun i j x y d u => hE _ _ (hS _ _ _ _ (hI _ _ d) u)⟩

/-- Recover the index from every name of an epsilon number. -/
theorem epsilon_inverse : ∃ f : CutAddr → CutAddr, Computable f ∧
    ∀ i x, Nm i (ε_ x) → Nm (f i) x := by
  obtain ⟨G,c,s,a⟩ := graph_full
  obtain ⟨_,p,_,cp,_,hp⟩ := mulPow
  obtain ⟨w,hw⟩ := ex_name om_low
  let b : CutAddr → Bool := fun i => isName i && ord3 (p (w,i),i) == 1
  have ci : Computable fun i : CutAddr => isName i := by comp
  have cb : Computable b := Primrec.and.to_comp.comp ci (beq_comp
    (ord3_computable.comp ((cp.comp ((Computable.const w).pair .id)).pair .id)) 1)
  have yes : ∀ i x, Nm i (ε_ x) → b i = true := by
    intro i x d
    have e := hp _ _ _ _ hw d
    rw [omega0_opow_epsilon] at e
    simp [b,isName_iff.mpr ⟨_,d⟩,eq_self e d]
  let R : ℕ → Option (CutAddr × CutAddr) := fun k => (G k).map Prod.swap
  have cr : Computable R :=
    Computable.option_map c (((Computable.snd.comp .snd).pair (Computable.fst.comp .snd))).to₂
  have inv : Function.LeftInverse (Function.invFun εF) εF :=
    Function.leftInverse_invFun epsilon_jump.normal.strictMono.injective
  have sr : ∀ k i j, R k = some (i,j) → ∃ x, Nm i x ∧ Nm j (Function.invFun εF x) := by
    intro k i j e
    obtain ⟨⟨u,v⟩,g,r⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨x,q,d⟩ := s _ _ _ g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    exact ⟨ε_ x,d,by rw [inv x]; exact q⟩
  obtain ⟨f,cf,h⟩ := select_graph cr sr cb fun i t => by
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨x,d⟩ := isName_iff.mp u
    obtain ⟨y,rfl⟩ := RoadCrossRoot.Compose.eps_index (eq_of (beq_iff_eq.mp v) (hp _ _ _ _ hw d) d)
    obtain ⟨k,j,r,g,_,q⟩ := a y (epsilon_jump.normal.strictMono.le_apply.trans_lt (low d))
    exact ⟨_,d,k,r,j,by simp [R,g],q⟩
  refine ⟨f,cf,fun i x d => ?_⟩
  have q := h i (ε_ x) (yes _ _ d) d
  rw [show Function.invFun εF (ε_ x) = x from inv x] at q
  exact q

end LogicUnity.CrossRepo.CodexCrossRoot


import LogicUnity.CrossRepo.RoadCrossRootPlainArithNames

/-!
# CROSS-ROOT: exact bridge between rank naming (`NamesC`, `NamesA`, `MainQuestion`) and comparison / arithmetic

Advances `RoadCrossRootMainOpen` §1 (`MainQuestion`, `NamesA`, `NamesC`) and §4 (`CompareC`, `CompareA`):
1. Exact computability equivalence between `Names K` and partial-recursive comparison against chain-cone
   tapes (`names_iff_comparesAgainstCones`), and against `K` itself whenever `K` contains the chain cones
   (`names_iff_comparesOn`).
   In particular: `namesC_iff_comparesOn`, `namesA_iff_comparesOn`, `mainQuestion_iff_comparesOn`.
2. Direct bridges from §4 to §1: `compareC_implies_namesC`, `compareA_implies_namesA`,
   `compareA_implies_names_ordW`.
3. Generalization of `Comp.names_named` to any computable `AtomsOk` table (`names_namedC_of_computable`)
   and reduction of `NamesC` to a full computable `AtomsOk` table (`namesC_of_full_table`).
4. Exact reduction of `NamesC` to computable `CutAddr` multiplication and exponentiation
   (`namesC_of_mul_pow`), and of `NamesA` to the same plus naming `WideT` blocks
   (`namesA_of_mul_pow_and_wideT`, `namesA_of_mul_pow_and_ordW`).
5. Closure of `Names` under unions when one side has a partial-recursive test on valid ranked tapes
   (`names_union_of_test`, `names_ordC_union_ordW`).
-/

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace LogicUnity.CrossRepo.GeminiCrossRootNamesBridge

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some' AtomsOk Cl cl_below)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## 1. Exact bridge between `Names` and partial-recursive comparison -/

/-- A tape in one of the chain cones of `epsStep`. -/
def InChainCone (Q : Pat) : Prop := ∃ n, Reaches (RoadCrossRoot.family epsStep n) Q

/-- `g` compares valid tapes of `K` (of rank below `H`) against all chain-cone tapes. -/
def ComparesAgainstConesBy (K : Pat → Prop) (g : Pat × Pat →. Ordering) : Prop :=
  ∀ P Q x y, K P → Valid P → HasRankRaw P x → x < height εF →
    InChainCone Q → HasRankRaw Q y → ∃ o ∈ g (P, Q), o.Compares x y

/-- Some partial-recursive function compares `K` against all chain-cone tapes. -/
def ComparesAgainstCones (K : Pat → Prop) : Prop :=
  ∃ g : Pat × Pat →. Ordering, Partrec g ∧ ComparesAgainstConesBy K g

/-- `g` compares any two valid tapes of `K` whose ranks lie below `H`. -/
def ComparesOnBy (K : Pat → Prop) (g : Pat × Pat →. Ordering) : Prop :=
  ∀ P Q x y, K P → K Q → Valid P → Valid Q → HasRankRaw P x → HasRankRaw Q y →
    x < height εF → y < height εF → ∃ o ∈ g (P, Q), o.Compares x y

/-- Some partial-recursive function compares any two valid tapes of `K` with ranks below `H`. -/
def ComparesOn (K : Pat → Prop) : Prop :=
  ∃ g : Pat × Pat →. Ordering, Partrec g ∧ ComparesOnBy K g

private def natToOrd (n : ℕ) : Ordering :=
  if n = 0 then Ordering.lt else if n = 1 then Ordering.eq else Ordering.gt

private theorem natToOrd_computable : Computable natToOrd := by
  have h0 : Computable fun n : ℕ => decide (n = 0) :=
    ((Primrec.beq (α := ℕ)).to_comp.comp .id (Computable.const 0)).of_eq fun n => by cases n <;> rfl
  have h1 : Computable fun n : ℕ => decide (n = 1) :=
    ((Primrec.beq (α := ℕ)).to_comp.comp .id (Computable.const 1)).of_eq fun n => by cases n with | zero => rfl | succ m => cases m <;> rfl
  have hc : Computable fun n : ℕ =>
      cond (decide (n = 0)) Ordering.lt (cond (decide (n = 1)) Ordering.eq Ordering.gt) :=
    Computable.cond h0 (Computable.const Ordering.lt)
      (Computable.cond h1 (Computable.const Ordering.eq) (Computable.const Ordering.gt))
  exact hc.of_eq fun n => by unfold natToOrd; by_cases hn0 : n = 0 <;> by_cases hn1 : n = 1 <;> simp [hn0, hn1]

private theorem ord3_compares {i j : CutAddr} {x y : O}
    (di : denotesE epsStep i x) (dj : denotesE epsStep j y) :
    (natToOrd (ord3 (i, j))).Compares x y := by
  rcases ord3_spec di dj with ⟨h, lt⟩ | ⟨h, eq⟩ | ⟨h, gt⟩
  · rw [natToOrd, h]; exact lt
  · rw [natToOrd, h]; exact eq
  · rw [natToOrd, h]; exact gt

private theorem cone_ordK {Q : Pat} (h : InChainCone Q) : OrdK Q := by
  obtain ⟨n, r⟩ := h
  exact Joint.JointInput.path r

private theorem cwalk_eps_computable :
    Computable fun i : CutAddr => cwalk (RoadCrossRoot.family epsStep i.1) i.2 := by
  comp

/-- **Exact equivalence**: `Names K` holds if and only if there is a partial-recursive function
comparing valid tapes of `K` (of rank below `H`) against all chain-cone tapes. -/
theorem names_iff_comparesAgainstCones {K : Pat → Prop} :
    Names K ↔ ComparesAgainstCones K := by
  constructor
  · rintro ⟨f, hf, hK⟩
    let g : Pat × Pat →. Ordering := fun p =>
      (f p.1).bind fun i => (run (nameCl tabS) p.2).map fun j => natToOrd (ord3 (i, j))
    refine ⟨g, ?_, ?_⟩
    · have hf1 : Partrec fun p : Pat × Pat => f p.1 := hf.comp Computable.fst.partrec
      have hq : Partrec fun p : (Pat × Pat) × CutAddr => run (nameCl tabS) p.1.2 :=
        (run_partrec nameCl_computable).comp (Computable.snd.comp Computable.fst).partrec
      have hord : Computable fun p : ((Pat × Pat) × CutAddr) × CutAddr =>
          natToOrd (ord3 (p.1.2, p.2)) :=
        natToOrd_computable.comp (ord3_computable.comp ((Computable.snd.comp .fst).pair .snd))
      exact hf1.bind (hq.map hord.to₂)
    · intro P Q x y kP vP rP lx hQ rQ
      obtain ⟨i, hi, di⟩ := hK P x kP vP rP lx
      have okQ : OrdK Q := cone_ordK hQ
      obtain ⟨y', rQ', ly'⟩ := OrdK.low okQ
      have ly : y < height εF := hasRankRaw_unique rQ' rQ ▸ ly'
      obtain ⟨j, hj, dj⟩ := ordK_known Q y okQ okQ.valid rQ ly
      refine ⟨natToOrd (ord3 (i, j)), ?_, ord3_compares di dj⟩
      exact Part.mem_bind hi (Part.mem_map _ hj)
  · rintro ⟨g, hg, hK⟩
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hg
    have key : ∀ (pq : Pat × Pat) (o : Ordering),
        Encodable.encode o ∈ c.eval (Encodable.encode pq) ↔ o ∈ g pq := fun pq o => by
      rw [hc]; dsimp only; rw [Encodable.encodek]; simp
    have key' : ∀ (pq : Pat × Pat) (v : ℕ),
        v ∈ c.eval (Encodable.encode pq) → ∃ o ∈ g pq, Encodable.encode o = v := fun pq v hv => by
      rw [hc] at hv; dsimp only at hv; rw [Encodable.encodek] at hv; simpa using hv
    let evalG : ℕ → Pat × Pat → Option Ordering := fun b pq =>
      (c.evaln b (Encodable.encode pq)).bind fun v => Encodable.decode (α := Ordering) v
    have hevalG : Computable₂ evalG := by
      have he : Primrec fun q : ℕ × (Pat × Pat) => c.evaln q.1 (Encodable.encode q.2) :=
        Nat.Partrec.Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const c))
            (Primrec.encode.comp Primrec.snd))
      exact (Primrec.option_bind he (Primrec.decode.comp Primrec.snd).to₂).to_comp
    have hevalG_sound : ∀ {b pq o}, evalG b pq = some o → o ∈ g pq := fun {b pq o} h => by
      obtain ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨o', ho', hvo'⟩ := key' pq v (Nat.Partrec.Code.evaln_sound hv)
      rw [← hvo', Encodable.encodek] at hd
      exact Option.some.inj hd ▸ ho'
    have hevalG_complete : ∀ {pq o}, o ∈ g pq → ∃ b, evalG b pq = some o := fun {pq o} ho => by
      obtain ⟨b, hb⟩ := Nat.Partrec.Code.evaln_complete.mp ((key pq o).mpr ho)
      exact ⟨b, by dsimp only [evalG]; rw [Option.bind_eq_some_iff]; exact ⟨_, hb, Encodable.encodek o⟩⟩
    let search : ℕ → Pat → Option CutAddr := fun k P =>
      let m := k.unpair.1
      let b := k.unpair.2
      (Encodable.decode (α := CutAddr) m).bind fun i =>
        cond (nm i)
          ((cwalk (RoadCrossRoot.family epsStep i.1) i.2).bind fun Q =>
            cond (decide (evalG b (P, Q) = some Ordering.eq)) (some i) none)
          none
    have hsearch : Computable₂ search := by
      have hdec : Computable fun q : ℕ × Pat => Encodable.decode (α := CutAddr) q.1.unpair.1 :=
        Computable.decode.comp (Computable.fst.comp (Primrec.unpair.to_comp.comp .fst))
      have hstep : Computable fun s : ((ℕ × Pat) × CutAddr) × Pat =>
          cond (decide (evalG s.1.1.1.unpair.2 (s.1.1.2, s.2) = some Ordering.eq)) (some s.1.2) none := by
        have hp_eval : Computable fun s : ((ℕ × Pat) × CutAddr) × Pat =>
            evalG s.1.1.1.unpair.2 (s.1.1.2, s.2) :=
          hevalG.comp
            (Computable.snd.comp (Primrec.unpair.to_comp.comp (Computable.fst.comp (Computable.fst.comp .fst))))
            ((Computable.snd.comp (Computable.fst.comp .fst)).pair .snd)
        have hdec_eq : Computable fun s : ((ℕ × Pat) × CutAddr) × Pat =>
            decide (evalG s.1.1.1.unpair.2 (s.1.1.2, s.2) = some Ordering.eq) := by
          have hbeq : Computable fun s : ((ℕ × Pat) × CutAddr) × Pat =>
              @BEq.beq (Option Ordering) instBEqOfDecidableEq
                (evalG s.1.1.1.unpair.2 (s.1.1.2, s.2)) (some Ordering.eq) :=
            (@Primrec.beq (Option Ordering) _ _).to_comp.comp hp_eval (Computable.const (some Ordering.eq))
          exact hbeq.of_eq fun _ => rfl
        exact Computable.cond hdec_eq
          (Computable.option_some.comp (Computable.snd.comp .fst))
          (Computable.const none)
      have hbind : Computable fun r : (ℕ × Pat) × CutAddr =>
          (cwalk (RoadCrossRoot.family epsStep r.2.1) r.2.2).bind fun Q =>
            cond (decide (evalG r.1.1.unpair.2 (r.1.2, Q) = some Ordering.eq)) (some r.2) none :=
        Computable.option_bind (cwalk_eps_computable.comp .snd) hstep.to₂
      have hinner : Computable fun r : (ℕ × Pat) × CutAddr =>
          cond (nm r.2)
            ((cwalk (RoadCrossRoot.family epsStep r.2.1) r.2.2).bind fun Q =>
              cond (decide (evalG r.1.1.unpair.2 (r.1.2, Q) = some Ordering.eq)) (some r.2) none)
            none :=
        Computable.cond (nm_computable.comp .snd) hbind (Computable.const none)
      exact Computable.option_bind hdec hinner.to₂
    refine ⟨run search, run_partrec hsearch, ?_⟩
    intro P x kP vP rP lx
    obtain ⟨i0, di0⟩ := (Compose.named_iff epsilon_jump).mpr lx
    obtain ⟨Q0, w0, rQ0⟩ := di0
    have cone0 : InChainCone Q0 := ⟨i0.1, cwalk_reach (rootAt epsilon_jump i0.1).1 w0⟩
    obtain ⟨o0, ho0, comp0⟩ := hK P Q0 x x kP vP rP lx cone0 rQ0
    have ho0_eq : o0 = Ordering.eq := by
      cases o0 with
      | lt => exact absurd comp0 (lt_irrefl x)
      | eq => rfl
      | gt => exact absurd comp0 (lt_irrefl x)
    subst ho0_eq
    obtain ⟨b0, hb0⟩ := hevalG_complete ho0
    have hex : ∃ k, (search k P).isSome = true := by
      refine ⟨Nat.pair (Encodable.encode i0) b0, ?_⟩
      dsimp only [search]
      rw [Nat.unpair_pair, Encodable.encodek, Option.bind_some, nm_iff.mpr ⟨x, Q0, w0, rQ0⟩,
        cond_true, w0, Option.bind_some, hb0]
      rfl
    obtain ⟨i, hi, k, hk⟩ := run_spec hex
    refine ⟨i, hi, ?_⟩
    dsimp only [search] at hk
    obtain ⟨i', _, hk⟩ := Option.bind_eq_some_iff.mp hk
    cases hnm : nm i' with
    | false => rw [hnm, cond_false] at hk; cases hk
    | true =>
      rw [hnm, cond_true] at hk
      obtain ⟨Q, wQ, hk⟩ := Option.bind_eq_some_iff.mp hk
      cases hdec_eq : decide (evalG k.unpair.2 (P, Q) = some Ordering.eq) with
      | false => rw [hdec_eq, cond_false] at hk; cases hk
      | true =>
        rw [hdec_eq, cond_true] at hk
        obtain rfl := Option.some.inj hk
        have heq_eval : evalG k.unpair.2 (P, Q) = some Ordering.eq := of_decide_eq_true hdec_eq
        have hmem_eq : Ordering.eq ∈ g (P, Q) := hevalG_sound heq_eval
        obtain ⟨y, Q', wQ', rQ'⟩ := nm_iff.mp hnm
        have hQQ' : Q = Q' := Option.some.inj (wQ.symm.trans wQ')
        subst hQQ'
        have coneQ : InChainCone Q := ⟨i'.1, cwalk_reach (rootAt epsilon_jump i'.1).1 wQ⟩
        obtain ⟨o', ho', comp'⟩ := hK P Q x y kP vP rP lx coneQ rQ'
        have ho'_eq : o' = Ordering.eq := Part.mem_unique ho' hmem_eq
        subst ho'_eq
        exact ⟨Q, wQ, comp' ▸ rQ'⟩

/-- **Exact equivalence on cone-containing classes**: whenever `K` contains all chain-cone tapes,
`Names K` is equivalent to `ComparesOn K`. -/
theorem names_iff_comparesOn {K : Pat → Prop} (hcones : ∀ Q, InChainCone Q → K Q) :
    Names K ↔ ComparesOn K := by
  constructor
  · rintro ⟨f, hf, hK⟩
    let g : Pat × Pat →. Ordering := fun p =>
      (f p.1).bind fun i => (f p.2).map fun j => natToOrd (ord3 (i, j))
    refine ⟨g, ?_, ?_⟩
    · have hf1 : Partrec fun p : Pat × Pat => f p.1 := hf.comp Computable.fst.partrec
      have hf2 : Partrec fun p : (Pat × Pat) × CutAddr => f p.1.2 :=
        hf.comp (Computable.snd.comp Computable.fst).partrec
      have hord : Computable fun p : ((Pat × Pat) × CutAddr) × CutAddr =>
          natToOrd (ord3 (p.1.2, p.2)) :=
        natToOrd_computable.comp (ord3_computable.comp ((Computable.snd.comp .fst).pair .snd))
      exact hf1.bind (hf2.map hord.to₂)
    · intro P Q x y kP kQ vP vQ rP rQ lx ly
      obtain ⟨i, hi, di⟩ := hK P x kP vP rP lx
      obtain ⟨j, hj, dj⟩ := hK Q y kQ vQ rQ ly
      refine ⟨natToOrd (ord3 (i, j)), ?_, ord3_compares di dj⟩
      exact Part.mem_bind hi (Part.mem_map _ hj)
  · rintro ⟨g, hg, hK⟩
    refine names_iff_comparesAgainstCones.mpr ⟨g, hg, ?_⟩
    intro P Q x y kP vP rP lx hQ rQ
    have okQ : OrdK Q := cone_ordK hQ
    obtain ⟨y', rQ', ly'⟩ := OrdK.low okQ
    have ly : y < height εF := hasRankRaw_unique rQ' rQ ▸ ly'
    exact hK P Q x y kP (hcones Q hQ) vP okQ.valid rP rQ lx ly

theorem namesC_iff_comparesOn : NamesC ↔ ComparesOn OrdC :=
  names_iff_comparesOn fun _ h => ((cone_ordK h).named (A := tabS)).toC

theorem namesA_iff_comparesOn : NamesA ↔ ComparesOn Wide.OrdA :=
  names_iff_comparesOn fun _ h => Wide.OrdC.toA ((cone_ordK h).named (A := tabS)).toC

theorem mainQuestion_iff_comparesOn : MainQuestion ↔ ComparesOn (fun _ => True) :=
  names_iff_comparesOn fun _ _ => trivial

/-! ## 2. Direct bridges from §4 (`CompareC`, `CompareA`) to §1 (`NamesC`, `NamesA`) -/

/-- **`CompareC` implies `NamesC`.** -/
theorem compareC_implies_namesC (h : CompareC) : NamesC := by
  refine namesC_iff_comparesOn.mpr ⟨run fun k p => cmpC tabS k p.1 p.2,
    run_partrec (cmpC_computable tab_computable), ?_⟩
  intro P Q x y kP kQ _ _ rP rQ _ _
  obtain ⟨o, ho, _, heq⟩ := run_spec (h P Q kP kQ)
  exact ⟨o, ho, cmpC_spec tabS_ok heq rP rQ⟩

/-- **`CompareA` implies `NamesA`.** -/
theorem compareA_implies_namesA (h : CompareA) : NamesA := by
  refine namesA_iff_comparesOn.mpr ⟨run fun k p => Wide.cmpJ tabS k p.1 p.2,
    run_partrec (cmpJ_computable tab_computable), ?_⟩
  intro P Q x y kP kQ _ _ rP rQ _ _
  obtain ⟨o, ho, _, heq⟩ := run_spec (h P Q kP kQ)
  exact ⟨o, ho, Wide.cmpJ_spec tabS_ok heq rP rQ⟩

/-- **`CompareA` implies `Names Wide.OrdW`.** -/
theorem compareA_implies_names_ordW (h : CompareA) : Names Wide.OrdW :=
  (compareA_implies_namesA h).mono fun _ p => Wide.OrdW.toA p

/-! ## 3. Generalization to arbitrary computable `AtomsOk` tables -/

/-- `nameCl A` is computable for any computable table `A : ℕ → Pat`. -/
theorem nameCl_computable_of {A : ℕ → Pat} (hA : Computable A) : Computable₂ (nameCl A) :=
  RC.plain (r_Calc_Gen_nameCl (.of_computable (hA.comp .snd)) (.of_computable .fst) (.of_computable .snd))

/-- Any computable `AtomsOk` table gives `Names (NamedC A)`. -/
theorem names_namedC_of_computable {A : ℕ → Pat} (hA : Computable A) (ok : AtomsOk epsStep A) :
    Names (NamedC A) := by
  refine ⟨run (nameCl A), run_partrec (nameCl_computable_of hA), ?_⟩
  intro P x kP _ rP _
  obtain ⟨N, hN⟩ := nameCl_halts ok kP
  obtain ⟨i, hi, _, heq⟩ := run_spec ⟨N, hN N le_rfl⟩
  obtain ⟨_, y, rP', di⟩ := nameCl_sound ok heq
  exact ⟨i, hi, hasRankRaw_unique rP' rP ▸ di⟩

/-- If a computable `AtomsOk` table covers all epsilon numbers below `H`, then `NamesC` holds. -/
theorem namesC_of_full_table
    (h : ∃ A : ℕ → Pat, Computable A ∧ AtomsOk epsStep A ∧
      ∀ a, ε_ a < height εF → ∃ k, Block (A k) (ε_ a)) :
    NamesC := by
  obtain ⟨A, hA, ok, hcov⟩ := h
  have hCl : ∀ x, x < height εF → Cl A x := fun x lx =>
    cl_below (P := fun z => z < height εF)
      (fun z hz nz _ =>
        ⟨((right_le_opow _ one_lt_omega0).trans (opow_log_le_self _ nz)).trans_lt hz,
         (Ordinal.sub_le_self _ _).trans_lt hz⟩)
      (fun z hz fe => by
        obtain ⟨a, rfl⟩ := Compose.eps_index fe
        obtain ⟨k, bk⟩ := hcov a hz
        exact .atom bk)
      lx
  have hBlk : ∀ {U}, BlkC U → BlkA A U := fun {U} b => by
    induction b with
    | leaf h => exact .leaf h
    | mul _ _ u v =>
      obtain ⟨x, bx, lx⟩ := u.toC.block
      obtain ⟨y, by_, ly⟩ := v.toC.block
      exact .mul u v bx by_ (hCl x lx) (hCl y ly)
    | pow _ _ l u v =>
      obtain ⟨x, bx, lx⟩ := u.toC.block
      obtain ⟨y, by_, ly⟩ := v.toC.block
      exact .pow u v bx by_ (hCl x lx) (hCl y ly) l
    | self _ l u =>
      obtain ⟨x, bx, lx⟩ := u.toC.block
      exact .self u bx (hCl x lx) l
  refine (names_namedC_of_computable hA ok).mono fun P hP => ?_
  exact hP.mono fun _ h => h.imp id fun ⟨U, e, b⟩ => ⟨U, e, hBlk b⟩

/-! ## 4. Reduction of `NamesC` and `NamesA` to computable `CutAddr` multiplication and exponentiation -/

/-- Computable ordinal multiplication and exponentiation on `CutAddr`. -/
def HasNameMulPow : Prop :=
  ∃ mulN powN : CutAddr × CutAddr → CutAddr,
    Computable mulN ∧ Computable powN ∧
    (∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (mulN (i, j)) (x * y)) ∧
    (∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (powN (i, j)) (x ^ y))

private def cutOp (opN : CutAddr × CutAddr → CutAddr) (rec : Pat → Option CutAddr)
    (p : ℕ) (U : Pat) (c : ℕ) : Option CutAddr :=
  if (0 < c ∧ c < U.length) ∧ U = layer p (U.take c) (unlayer p c (U.drop c)) then
    (rec (U.take c)).bind fun i =>
      (rec (unlayer p c (U.drop c))).bind fun j =>
        canO (opN (i, j))
  else none

private def selfOp (powN : CutAddr × CutAddr → CutAddr) (rec : Pat → Option CutAddr)
    (U : Pat) : Option CutAddr :=
  if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then
    (rec U.dropLast).bind fun i => canO (powN (i, i))
  else none

private def blkNmOp (mulN powN : CutAddr × CutAddr → CutAddr)
    (leaf : ℕ → Pat → Option CutAddr) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0, _ => none
  | k + 1, U =>
    (((leaf f U).orElse fun _ => selfOp powN (blkNmOp mulN powN leaf f k) U).orElse
      fun _ => firstSome (cutOp mulN (blkNmOp mulN powN leaf f k) 0 U) U.length).orElse
      fun _ => firstSome (cutOp powN (blkNmOp mulN powN leaf f k) 1 U) U.length

private theorem cutOp_sound {opN : CutAddr × CutAddr → CutAddr} {op : O → O → O}
    (hop : ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (opN (i, j)) (op x y))
    {rec : Pat → Option CutAddr}
    (ih : ∀ {V i}, rec V = some i → ∃ x, Block V x ∧ CanAt i x)
    {p : ℕ} (hp : ∀ {V W : Pat} {x y : O}, Block V x → 0 < V.length → Block W y → Block (layer p V W) (op x y))
    {U : Pat} {c : ℕ} {i : CutAddr} (h : cutOp opN rec p U c = some i) :
    ∃ x, Block U x ∧ CanAt i x := by
  unfold cutOp at h
  split at h
  swap; · cases h
  next q =>
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, bx, cx⟩ := ih ha
    obtain ⟨y, by_, cy⟩ := ih hb
    refine ⟨_, ?_, canO_some h (hop _ _ _ _ cx.1 cy.1)⟩
    rw [q.2]
    exact hp bx (by rw [List.length_take]; omega) by_

private theorem blkNmOp_sound {mulN powN : CutAddr × CutAddr → CutAddr}
    (hmul : ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (mulN (i, j)) (x * y))
    (hpow : ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (powN (i, j)) (x ^ y))
    {leaf : ℕ → Pat → Option CutAddr}
    (hleaf : ∀ {f U i}, leaf f U = some i → ∃ x, Block U x ∧ CanAt i x)
    {f : ℕ} :
    ∀ k {U i}, blkNmOp mulN powN leaf f k U = some i → ∃ x, Block U x ∧ CanAt i x
  | 0, _, _, h => by cases h
  | k + 1, U, i, h => by
    have ih := @blkNmOp_sound mulN powN hmul hpow leaf hleaf f k
    unfold blkNmOp at h
    rcases Compose.Tm.orElse_cases h with h | h
    · rcases Compose.Tm.orElse_cases h with h | h
      · rcases Compose.Tm.orElse_cases h with h | h
        · exact hleaf h
        · unfold selfOp at h
          split at h
          swap; · cases h
          next q =>
            obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨x, bx, cx⟩ := ih ha
            refine ⟨_, ?_, canO_some h (hpow _ _ _ _ cx.1 cx.1)⟩
            rw [q.2]
            exact bx.diagonal_rank (List.length_pos_iff.mpr q.1)
      · obtain ⟨c, hc⟩ := firstSome_some h
        exact cutOp_sound hmul ih (fun p _ q => by rw [layer_mul]; exact p.mul q) hc
    · obtain ⟨c, hc⟩ := firstSome_some h
      exact cutOp_sound hpow ih (fun p l q => p.opow q l) hc

private def HitOp (mulN powN : CutAddr × CutAddr → CutAddr)
    (leaf : ℕ → Pat → Option CutAddr) (U : Pat) : Prop :=
  ∀ k, U.length < k → Some' fun f => blkNmOp mulN powN leaf f k U

private theorem HitOp.settle {mulN powN : CutAddr × CutAddr → CutAddr}
    (hmul : ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (mulN (i, j)) (x * y))
    (hpow : ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (powN (i, j)) (x ^ y))
    {leaf : ℕ → Pat → Option CutAddr}
    (hleaf : ∀ {f U i}, leaf f U = some i → ∃ x, Block U x ∧ CanAt i x)
    {U : Pat} {x : O} {k : ℕ} (h : HitOp mulN powN leaf U) (b : Block U x) (l : U.length < k) :
    ∃ i, Walk.Settles (fun f => blkNmOp mulN powN leaf f k U) i ∧ CanAt i x :=
  settle_can (h k l) fun _ _ e => by
    obtain ⟨y, b', c⟩ := blkNmOp_sound hmul hpow hleaf k e
    exact hasRankRaw_unique b'.rank b.rank ▸ c

private theorem blkNmOp_hit {mulN powN : CutAddr × CutAddr → CutAddr}
    (hmul : ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (mulN (i, j)) (x * y))
    (hpow : ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (powN (i, j)) (x ^ y))
    {leaf : ℕ → Pat → Option CutAddr}
    (hleaf_s : ∀ {f U i}, leaf f U = some i → ∃ x, Block U x ∧ CanAt i x)
    {L : Pat → Prop}
    (hL_blk : ∀ {U}, L U → ∃ x, Block U x)
    (hL_halt : ∀ {U}, L U → Some' fun f => leaf f U)
    {U : Pat} (h : BlkG L U) :
    HitOp mulN powN leaf U ∧ ∃ x, Block U x := by
  induction h with
  | leaf hl =>
    refine ⟨?_, hL_blk hl⟩
    rintro (_ | k) l
    · omega
    obtain ⟨N, a⟩ := hL_halt hl
    exact ⟨N, fun f m => orElse_some' (orElse_some' (orElse_some' (a f m)))⟩
  | @mul V W _ _ u v =>
    obtain ⟨hu, x, bx⟩ := u
    obtain ⟨hv, y, by_⟩ := v
    refine ⟨?_, _, bx.mul by_⟩
    rcases eq_or_ne V [] with rfl | lv
    · have e : product [] W = W := by
        simp only [product, liftAt, List.nil_append, List.length_nil]
        exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
      rwa [e]
    rcases eq_or_ne W [] with rfl | lw
    · rwa [show product V [] = V by simp [product, liftAt]]
    rw [← layer_mul]
    rintro (_ | k) l
    · omega
    have vp := List.length_pos_iff.mpr lv
    have wp := List.length_pos_iff.mpr lw
    have ln := Compose.Tm.lay_len 0 V W
    obtain ⟨tk, dr⟩ := lay_parts 0 V W
    obtain ⟨i, ⟨N, si⟩, ci⟩ := hu.settle hmul hpow hleaf_s bx (k := k) (by omega)
    obtain ⟨j, ⟨M, sj⟩, cj⟩ := hv.settle hmul hpow hleaf_s by_ (k := k) (by omega)
    obtain ⟨m, hm, _⟩ := canO_spec (hmul _ _ _ _ ci.1 cj.1)
    refine ⟨max N M, fun f hf => orElse_some' (orElse_some (firstSome_hits (c := V.length) ?_ (by omega)))⟩
    have si' : blkNmOp mulN powN leaf f k V = some i := si f (by omega)
    have sj' : blkNmOp mulN powN leaf f k W = some j := sj f (by omega)
    unfold cutOp
    rw [tk, dr, if_pos ⟨⟨vp, by omega⟩, rfl⟩, si', sj', Option.bind_some, Option.bind_some, hm]
    rfl
  | @pow V W _ _ lv u v =>
    obtain ⟨hu, x, bx⟩ := u
    obtain ⟨hv, y, by_⟩ := v
    refine ⟨?_, _, bx.opow by_ (List.length_pos_iff.mpr lv)⟩
    rcases eq_or_ne W [] with rfl | lw
    · rwa [Compose.Tm.layer_nil]
    rintro (_ | k) l
    · omega
    have vp := List.length_pos_iff.mpr lv
    have wp := List.length_pos_iff.mpr lw
    have ln := Compose.Tm.lay_len 1 V W
    obtain ⟨tk, dr⟩ := lay_parts 1 V W
    obtain ⟨i, ⟨N, si⟩, ci⟩ := hu.settle hmul hpow hleaf_s bx (k := k) (by omega)
    obtain ⟨j, ⟨M, sj⟩, cj⟩ := hv.settle hmul hpow hleaf_s by_ (k := k) (by omega)
    obtain ⟨m, hm, _⟩ := canO_spec (hpow _ _ _ _ ci.1 cj.1)
    refine ⟨max N M, fun f hf => orElse_some (firstSome_hits (c := V.length) ?_ (by omega))⟩
    have si' : blkNmOp mulN powN leaf f k V = some i := si f (by omega)
    have sj' : blkNmOp mulN powN leaf f k W = some j := sj f (by omega)
    unfold cutOp
    rw [tk, dr, if_pos ⟨⟨vp, by omega⟩, rfl⟩, si', sj', Option.bind_some, Option.bind_some, hm]
    rfl
  | @self V _ lv u =>
    obtain ⟨hu, x, bx⟩ := u
    refine ⟨?_, _, bx.diagonal_rank (List.length_pos_iff.mpr lv)⟩
    rintro (_ | k) l
    · omega
    have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    obtain ⟨i, ⟨N, si⟩, ci⟩ := hu.settle hmul hpow hleaf_s bx (k := k)
      (by simp only [Calc.ready, List.length_append, List.length_singleton] at l; omega)
    obtain ⟨m, hm, _⟩ := canO_spec (hpow _ _ _ _ ci.1 ci.1)
    refine ⟨N, fun f hf => orElse_some' (orElse_some' (orElse_some ?_))⟩
    have si' : blkNmOp mulN powN leaf f k V = some i := si f (by omega)
    unfold selfOp
    rw [e, if_pos ⟨lv, rfl⟩, si', Option.bind_some, hm]
    rfl

@[rcomb] private theorem r_cutOp {γ : Type} [Primcodable γ] {F : Unit → Unit} {I : γ → Prop} {R : γ → Unit → Prop}
    {opN : γ → CutAddr × CutAddr → CutAddr} {rec : γ → Pat → Option CutAddr}
    {p : γ → ℕ} {U : γ → Pat} {c : γ → ℕ}
    (hop : RC F (fun q : γ × (CutAddr × CutAddr) => I q.1) (fun q => R q.1) fun q => opN q.1 q.2)
    (hrec : RC F (fun q : γ × Pat => I q.1) (fun q => R q.1) fun q => rec q.1 q.2)
    (hp : RC F I R p) (hU : RC F I R U) (hc : RC F I R c) :
    RC F I R fun x => cutOp (opN x) (rec x) (p x) (U x) (c x) := by
  unfold cutOp; rel

@[rcomb] private theorem r_selfOp {γ : Type} [Primcodable γ] {F : Unit → Unit} {I : γ → Prop} {R : γ → Unit → Prop}
    {powN : γ → CutAddr × CutAddr → CutAddr} {rec : γ → Pat → Option CutAddr} {U : γ → Pat}
    (hpow : RC F (fun q : γ × (CutAddr × CutAddr) => I q.1) (fun q => R q.1) fun q => powN q.1 q.2)
    (hrec : RC F (fun q : γ × Pat => I q.1) (fun q => R q.1) fun q => rec q.1 q.2)
    (hU : RC F I R U) :
    RC F I R fun x => selfOp (powN x) (rec x) (U x) := by
  unfold selfOp; rel

private theorem blkNmOp_computable {mulN powN : CutAddr × CutAddr → CutAddr}
    {leaf : ℕ → Pat → Option CutAddr}
    (cmul : Computable mulN) (cpow : Computable powN) (cleaf : Computable₂ leaf) :
    Computable fun p : ℕ × ℕ × Pat => blkNmOp mulN powN leaf p.1 p.2.1 p.2.2 := by
  have hmul : RC (fun _ : Unit => ()) (fun _ : (ℕ × ℕ × Pat) × (CutAddr × CutAddr) => True) (fun _ _ => True)
      fun q => mulN q.2 := .of_computable (cmul.comp .snd)
  have hpow : RC (fun _ : Unit => ()) (fun _ : (ℕ × ℕ × Pat) × (CutAddr × CutAddr) => True) (fun _ _ => True)
      fun q => powN q.2 := .of_computable (cpow.comp .snd)
  have hleaf : RC (fun _ : Unit => ()) (fun _ : (ℕ × ℕ × Pat) => True) (fun _ _ => True)
      fun q => leaf q.1 q.2.2 := .of_computable (cleaf.comp .fst (Computable.snd.comp .snd))
  have k : RC (fun _ : Unit => ()) (fun _ : ℕ × ℕ × Pat => True) (fun _ _ => True)
      fun p => blkNmOp mulN powN leaf p.1 p.2.1 p.2.2 := by
    rel_rec fun p => p.2.1
  exact RC.plain k

/-- **Computable `CutAddr` multiplication and exponentiation imply `NamesC`.** -/
theorem namesC_of_mul_pow (h : HasNameMulPow) : NamesC := by
  obtain ⟨mulN, powN, cmul, cpow, hmul, hpow⟩ := h
  have cleaf : Computable₂ leafN := by
    have h : Computable fun p : ℕ × Pat => leafN p.1 p.2 := by comp
    exact h
  let cl : Joint.Clause := fun f P =>
    (clauseK f P).orElse fun _ =>
      if P = stem ++ P.drop 3 then blkNmOp mulN powN leafN f P.length (P.drop 3) else none
  have hcl_comp : Computable₂ cl := by
    have hblk := blkNmOp_computable cmul cpow cleaf
    have hclK : Computable fun p : ℕ × Pat => clauseK p.1 p.2 := by comp
    have hdrop : Computable fun p : ℕ × Pat =>
        if p.2 = stem ++ p.2.drop 3 then blkNmOp mulN powN leafN p.1 p.2.length (p.2.drop 3) else none := by
      have hcond : Computable fun p : ℕ × Pat => decide (p.2 = stem ++ p.2.drop 3) := by comp
      have harg : Computable fun p : ℕ × Pat => (p.1, p.2.length, p.2.drop 3) := by comp
      exact (Computable.cond hcond (hblk.comp harg) (Computable.const none)).of_eq fun p => by
        simp [Bool.cond_decide]
    exact RC.plain (RC.optOr (b := fun (p : ℕ × Pat) (_ : Unit) =>
        if p.2 = stem ++ p.2.drop 3 then blkNmOp mulN powN leafN p.1 p.2.length (p.2.drop 3) else none)
      (.of_computable hclK) (.of_computable hdrop))
  have hnameJ_comp : Computable₂ (Joint.nameJ cl) :=
    RC.plain (r_Joint_nameJ (.of_computable (hcl_comp.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd))) (.of_computable .fst) (.of_computable .snd))
  have hcl_sound : ∀ {f P i}, cl f P = some i → ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := fun {f P i} h => by
    rcases Compose.Tm.orElse_cases h with h | h
    · exact clauseK_sound h
    · split at h
      next e =>
        obtain ⟨x, b, c⟩ := blkNmOp_sound hmul hpow (fun h => leafN_sound h) _ h
        exact ⟨x, by rw [e]; exact b.rank, c.1⟩
      next => cases h
  have hcl_settles : ∀ {P}, Valid P → WideC P → Some' fun f => cl f P := fun {P} v h => by
    rcases h with h | ⟨U, rfl, b⟩
    · obtain ⟨N, a⟩ := clauseK_settles v h
      exact ⟨N, fun f l => orElse_some' (a f l)⟩
    · obtain ⟨hit, _⟩ := blkNmOp_hit hmul hpow (fun h => leafN_sound h)
        (fun h => let ⟨x, bx, _⟩ := LeafC.block h; ⟨x, bx⟩) (fun h => leafN_halts h) b
      obtain ⟨N, a⟩ := hit (stem ++ U).length (by simp [show stem.length = 3 from rfl])
      refine ⟨N, fun f l => orElse_some ?_⟩
      rw [show (stem ++ U).drop 3 = U from rfl, if_pos rfl]
      exact a f l
  refine ⟨run (Joint.nameJ cl), run_partrec hnameJ_comp, ?_⟩
  intro P x kP _ rP _
  have hlow := OrdC.low kP
  obtain ⟨N, hN⟩ := Joint.nameJ_halts (g := cl) (K := fun Q => Valid Q ∧ Joint.Low Q ∧ WideC Q)
    Joint.low_closed (fun _ h => hcl_sound h) (fun h => hcl_settles h.1 h.2.2)
    (Joint.low_leaves kP hlow) hlow
  obtain ⟨i, hi, _, heq⟩ := run_spec ⟨N, hN N le_rfl⟩
  obtain ⟨_, y, rP', di⟩ := Joint.nameJ_sound Joint.all_closed (fun _ h => hcl_sound h) trivial heq
  exact ⟨i, hi, hasRankRaw_unique rP' rP ▸ di⟩

/-- **Computable `CutAddr` multiplication/exponentiation plus naming `WideT` blocks imply `NamesA`.** -/
theorem namesA_of_mul_pow_and_wideT (h : HasNameMulPow)
    (hW : Names fun P => ∃ U, P = stem ++ U ∧ Wide.WideT U) : NamesA := by
  obtain ⟨mulN, powN, cmul, cpow, hmul, hpow⟩ := h
  obtain ⟨fW, hfW, hWby⟩ := hW
  obtain ⟨cW, hcW⟩ := Nat.Partrec.Code.exists_code.mp hfW
  have keyW : ∀ (P : Pat) (i : CutAddr),
      Encodable.encode i ∈ cW.eval (Encodable.encode P) ↔ i ∈ fW P := fun P i => by
    rw [hcW]; dsimp only; rw [Encodable.encodek]; simp
  have keyW' : ∀ (P : Pat) (v : ℕ),
      v ∈ cW.eval (Encodable.encode P) → ∃ i ∈ fW P, Encodable.encode i = v := fun P v hv => by
    rw [hcW] at hv; dsimp only at hv; rw [Encodable.encodek] at hv; simpa using hv
  let evalW : ℕ → Pat → Option CutAddr := fun f P =>
    (cW.evaln f (Encodable.encode P)).bind fun v => Encodable.decode (α := CutAddr) v
  have hevalW : Computable₂ evalW := by
    have he : Primrec fun q : ℕ × Pat => cW.evaln q.1 (Encodable.encode q.2) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const cW))
          (Primrec.encode.comp Primrec.snd))
    exact (Primrec.option_bind he (Primrec.decode.comp Primrec.snd).to₂).to_comp
  have hevalW_sound : ∀ {f P i}, evalW f P = some i → i ∈ fW P := fun {f P i} h => by
    obtain ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i', hi', hvi'⟩ := keyW' P v (Nat.Partrec.Code.evaln_sound hv)
    rw [← hvi', Encodable.encodek] at hd
    exact Option.some.inj hd ▸ hi'
  have hevalW_complete : ∀ {P i}, i ∈ fW P → ∃ N, ∀ f, N ≤ f → evalW f P = some i := fun {P i} hi => by
    obtain ⟨N, hN⟩ := Nat.Partrec.Code.evaln_complete.mp ((keyW P i).mpr hi)
    refine ⟨N, fun f hf => ?_⟩
    dsimp only [evalW]
    rw [Option.bind_eq_some_iff]
    exact ⟨_, Nat.Partrec.Code.evaln_mono hf hN, Encodable.encodek i⟩
  -- Leaf namer for LeafA = LeafC ∨ WideT:
  let leafA_nm : ℕ → Pat → Option CutAddr := fun f U =>
    (leafN f U).orElse fun _ =>
      cond (Wide.rdF U).isSome ((evalW f (stem ++ U)).bind canO) none
  have hleafA_comp : Computable₂ leafA_nm := by
    have cleafN : Computable fun p : ℕ × Pat => leafN p.1 p.2 := by comp
    have hwide_branch : Computable fun p : ℕ × Pat =>
        cond (Wide.rdF p.2).isSome ((evalW p.1 (stem ++ p.2)).bind canO) none := by
      have hrd1 : Computable fun U : Pat => (Wide.rdF U).isSome := by
        have h : Computable fun U : Pat => (rdP U).isSome := by comp
        exact h.of_eq fun U => by rw [rdF_plain]
      have hrd : Computable fun p : ℕ × Pat => (Wide.rdF p.2).isSome := hrd1.comp .snd
      have hstem : Computable fun p : ℕ × Pat => stem ++ p.2 := by comp
      have hcanO : Computable canO := by
        have h : Computable fun i : CutAddr => canO i := by comp
        exact h
      have hbind : Computable fun p : ℕ × Pat => (evalW p.1 (stem ++ p.2)).bind canO :=
        Computable.option_bind (hevalW.comp .fst hstem) (hcanO.comp .snd).to₂
      exact Computable.cond hrd hbind (Computable.const none)
    exact RC.plain (RC.optOr (b := fun (p : ℕ × Pat) (_ : Unit) =>
        cond (Wide.rdF p.2).isSome ((evalW p.1 (stem ++ p.2)).bind canO) none)
      (.of_computable cleafN) (.of_computable hwide_branch))
  have hleafA_sound : ∀ {f U i}, leafA_nm f U = some i → ∃ x, Block U x ∧ CanAt i x := fun {f U i} h => by
    rcases Compose.Tm.orElse_cases h with h | h
    · exact leafN_sound h
    · cases hrd : (Wide.rdF U).isSome with
      | false => rw [hrd, cond_false] at h; cases h
      | true =>
        rw [hrd, cond_true] at h
        have hw : Wide.WideT U := Wide.wideT_rdF.mp hrd
        obtain ⟨x, bx, lx⟩ := Wide.wide_low hw
        obtain ⟨j, hj, hcan⟩ := Option.bind_eq_some_iff.mp h
        have hj_mem : j ∈ fW (stem ++ U) := hevalW_sound hj
        obtain ⟨j', hj', dj'⟩ := hWby (stem ++ U) x ⟨U, rfl, hw⟩ bx.root.valid bx.rank lx
        have hjj' : j = j' := Part.mem_unique hj_mem hj'
        subst hjj'
        exact ⟨x, bx, canO_some hcan dj'⟩
  have hleafA_halts : ∀ {U}, Wide.LeafA U → Some' fun f => leafA_nm f U := fun {U} h => by
    rcases h with h | hw
    · obtain ⟨N, a⟩ := leafN_halts h
      exact ⟨N, fun f l => orElse_some' (a f l)⟩
    · obtain ⟨x, bx, lx⟩ := Wide.wide_low hw
      obtain ⟨j, hj, dj⟩ := hWby (stem ++ U) x ⟨U, rfl, hw⟩ bx.root.valid bx.rank lx
      obtain ⟨N, hN⟩ := hevalW_complete hj
      obtain ⟨k, hk, _⟩ := canO_spec dj
      refine ⟨N, fun f l => orElse_some ?_⟩
      rw [Wide.wideT_rdF.mpr hw, cond_true, hN f l, Option.bind_some, hk]
      rfl
  let cl : Joint.Clause := fun f P =>
    (clauseK f P).orElse fun _ =>
      if P = stem ++ P.drop 3 then blkNmOp mulN powN leafA_nm f P.length (P.drop 3) else none
  have hcl_comp : Computable₂ cl := by
    have hblk := blkNmOp_computable cmul cpow hleafA_comp
    have hclK : Computable fun p : ℕ × Pat => clauseK p.1 p.2 := by comp
    have hdrop : Computable fun p : ℕ × Pat =>
        if p.2 = stem ++ p.2.drop 3 then blkNmOp mulN powN leafA_nm p.1 p.2.length (p.2.drop 3) else none := by
      have hcond : Computable fun p : ℕ × Pat => decide (p.2 = stem ++ p.2.drop 3) := by comp
      have harg : Computable fun p : ℕ × Pat => (p.1, p.2.length, p.2.drop 3) := by comp
      exact (Computable.cond hcond (hblk.comp harg) (Computable.const none)).of_eq fun p => by
        simp [Bool.cond_decide]
    exact RC.plain (RC.optOr (b := fun (p : ℕ × Pat) (_ : Unit) =>
        if p.2 = stem ++ p.2.drop 3 then blkNmOp mulN powN leafA_nm p.1 p.2.length (p.2.drop 3) else none)
      (.of_computable hclK) (.of_computable hdrop))
  have hnameJ_comp : Computable₂ (Joint.nameJ cl) :=
    RC.plain (r_Joint_nameJ (.of_computable (hcl_comp.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd))) (.of_computable .fst) (.of_computable .snd))
  have hcl_sound : ∀ {f P i}, cl f P = some i → ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := fun {f P i} h => by
    rcases Compose.Tm.orElse_cases h with h | h
    · exact clauseK_sound h
    · split at h
      next e =>
        obtain ⟨x, b, c⟩ := blkNmOp_sound hmul hpow hleafA_sound _ h
        exact ⟨x, by rw [e]; exact b.rank, c.1⟩
      next => cases h
  have hcl_settles : ∀ {P}, Valid P → Wide.WideA P → Some' fun f => cl f P := fun {P} v h => by
    rcases h with h | ⟨U, rfl, b⟩
    · obtain ⟨N, a⟩ := clauseK_settles v h
      exact ⟨N, fun f l => orElse_some' (a f l)⟩
    · obtain ⟨hit, _⟩ := blkNmOp_hit hmul hpow hleafA_sound
        (fun h => h.elim (fun h => let ⟨x, bx, _⟩ := LeafC.block h; ⟨x, bx⟩)
          (fun h => let ⟨x, bx, _⟩ := Wide.wide_low h; ⟨x, bx⟩))
        hleafA_halts b
      obtain ⟨N, a⟩ := hit (stem ++ U).length (by simp [show stem.length = 3 from rfl])
      refine ⟨N, fun f l => orElse_some ?_⟩
      rw [show (stem ++ U).drop 3 = U from rfl, if_pos rfl]
      exact a f l
  refine ⟨run (Joint.nameJ cl), run_partrec hnameJ_comp, ?_⟩
  intro P x kP _ rP _
  have hlow := Wide.OrdA.low kP
  obtain ⟨N, hN⟩ := Joint.nameJ_halts (g := cl) (K := fun Q => Valid Q ∧ Joint.Low Q ∧ Wide.WideA Q)
    Joint.low_closed (fun _ h => hcl_sound h) (fun h => hcl_settles h.1 h.2.2)
    (Joint.low_leaves kP hlow) hlow
  obtain ⟨i, hi, _, heq⟩ := run_spec ⟨N, hN N le_rfl⟩
  obtain ⟨_, y, rP', di⟩ := Joint.nameJ_sound Joint.all_closed (fun _ h => hcl_sound h) trivial heq
  exact ⟨i, hi, hasRankRaw_unique rP' rP ▸ di⟩

/-- Corollary: computable `CutAddr` multiplication/exponentiation plus `Names Wide.OrdW` imply `NamesA`. -/
theorem namesA_of_mul_pow_and_ordW (h : HasNameMulPow) (hW : Names Wide.OrdW) : NamesA :=
  namesA_of_mul_pow_and_wideT h (hW.mono fun _ ⟨_, e, hw⟩ => e ▸ .block hw)

/-! ## 5. Closure of `Names` under unions with partial-recursive tests -/

/-- If `K₁` has a partial-recursive test on valid ranked tapes, then `Names K₁ ∧ Names K₂ → Names (K₁ ∪ K₂)`. -/
theorem names_union_of_test {K₁ K₂ : Pat → Prop}
    (htest : ∃ t : Pat →. Bool, Partrec t ∧ (∀ P, Valid P → Ranked P → (t P).Dom) ∧
      ∀ P, ∀ b ∈ t P, b = true ↔ K₁ P)
    (h1 : Names K₁) (h2 : Names K₂) :
    Names (fun P => K₁ P ∨ K₂ P) := by
  obtain ⟨t, ht, hdom, hspec⟩ := htest
  obtain ⟨f1, hf1, hby1⟩ := h1
  obtain ⟨f2, hf2, hby2⟩ := h2
  let f : Pat →. CutAddr := fun P => (t P).bind fun b => if b then f1 P else f2 P
  refine ⟨f, ?_, ?_⟩
  · have hbranch : Partrec fun p : Pat × Bool => if p.2 then f1 p.1 else f2 p.1 := by
      have hc : Partrec fun p : Pat × Bool => cond p.2 (f1 p.1) (f2 p.1) :=
        Partrec.cond Computable.snd (hf1.comp Computable.fst.partrec) (hf2.comp Computable.fst.partrec)
      exact hc.of_eq fun p => by cases p.2 <;> rfl
    exact ht.bind hbranch
  · intro P x kP vP rP lx
    have hd : (t P).Dom := hdom P vP ⟨x, rP⟩
    cases hb : (t P).get hd with
    | true =>
      have hm : true ∈ t P := hb ▸ Part.get_mem hd
      have hk1 : K₁ P := (hspec P true hm).mp rfl
      obtain ⟨i, hi, di⟩ := hby1 P x hk1 vP rP lx
      exact ⟨i, Part.mem_bind hm (by simpa using hi), di⟩
    | false =>
      have hm : false ∈ t P := hb ▸ Part.get_mem hd
      have hnk1 : ¬ K₁ P := fun h => Bool.false_ne_true ((hspec P false hm).mpr h)
      have hk2 : K₂ P := kP.resolve_left hnk1
      obtain ⟨i, hi, di⟩ := hby2 P x hk2 vP rP lx
      exact ⟨i, Part.mem_bind hm (by simpa using hi), di⟩

/-- `NamesC` and `Names Wide.OrdW` combine into `Names (OrdC ∪ Wide.OrdW)`. -/
theorem names_ordC_union_ordW (hC : NamesC) (hW : Names Wide.OrdW) :
    Names (fun P => OrdC P ∨ Wide.OrdW P) :=
  names_union_of_test ordC_test hC hW

end LogicUnity.CrossRepo.GeminiCrossRootNamesBridge

#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_iff_comparesAgainstCones
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_iff_comparesOn
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesC_iff_comparesOn
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesA_iff_comparesOn
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.mainQuestion_iff_comparesOn
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.compareC_implies_namesC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.compareA_implies_namesA
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.compareA_implies_names_ordW
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.nameCl_computable_of
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_namedC_of_computable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesC_of_full_table
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesC_of_mul_pow
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesA_of_mul_pow_and_wideT
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesA_of_mul_pow_and_ordW
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_union_of_test
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_ordC_union_ordW

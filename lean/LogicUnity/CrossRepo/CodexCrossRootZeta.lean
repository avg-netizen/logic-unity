import LogicUnity.CrossRepo.CodexCrossRootWindows

/-!
# CROSS-ROOT. A program for the next fixed point of epsilon

Above C a derivative window over the epsilon base starts at every
fixed point. Below C use paired closures. In both cases, the epsilon
program verifies the starting rank using the two endpoints alone.
-/

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk
open RoadCrossRoot (rootAt)
open RoadCrossRoot.Calc.Gen (prefix_lt)
open RoadCrossRoot.Comp
open RoadCrossRoot.Calc.Gen (zet zet_fix zet_mono zet_next zet_between zet_core isName isName_iff)
open RoadCrossRoot.CtoA (eq_of eq_self beq_comp low ex_name om_low lt_of ord_lt)
open RoadCrossRoot.Plain.PlainArith (total_search)
open RoadCrossRoot.Compose.EpsLow (core_height)
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (base_fix_of_sec)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P U V : Pat} {x y z d π α : O} {k m n f : ℕ} {T : ℕ → Pat} {i j : CutAddr} {F : O → O}


def zetaStep (b : Bool) (U : Pat) : Pat :=
  cond b (U ++ Product.upgrade epsStep (slot U)) (closeAt U (feedTwo (slot U)))

theorem zetaStep_prefix (b : Bool) (U : Pat) : U <+: zetaStep b U := by
  cases b
  · exact (List.prefix_append ..).trans (List.prefix_append ..)
  · exact List.prefix_append ..

theorem zetaStep_rank (b : Bool) (h : Block U x) (a : ε_ x = x) :
    Block (zetaStep b U) (nextOf zet x) := by
  obtain ⟨c,f⟩ := (mem_range_deriv epsilon_jump.normal).mpr a
  change zet c = x at f
  subst x
  have l := RoadCrossRoot.Jump.len_pos (W:=U) (d:=zet c) (by rw [a]; exact h)
  rw [next_at (show Order.IsNormal zet from isNormal_deriv εF) c]
  cases b
  · exact GeminiCrossRootFreeBaseVeblen.close_rank_step 1 h l
  · exact epsilon_jump.derivative.advances.step h l

theorem zetaStep_exists (a : ε_ x = x) (l : x < height εF) :
    ∃ b U, Block U x ∧ InCone epsStep (zetaStep b U) := by
  rcases lt_or_ge x coreBound with p|p
  · obtain ⟨c,f⟩ := (mem_range_deriv epsilon_jump.normal).mpr a
    change zet c = x at f
    subst x
    obtain ⟨U,h,q⟩ := free_closed p
    exact ⟨false,U,by rw [← a]; exact h.block,q⟩
  · obtain ⟨n,W,d,w,_,_,e,q,t⟩ := Windows.derivative_window epsilon_jump p l
    have b : d = x := e.eq_of_not_lt fun z =>
      q.not_ge ((next_spec (isNormal_deriv εF) d).2 ⟨z,(mem_range_deriv epsilon_jump.normal).mpr a⟩)
    exact ⟨true,W,b ▸ w,n,t⟩

abbrev ZInput := Bool × Pat × ℕ × ℕ

def zetaPair (q : ZInput) : Option (CutAddr × CutAddr) :=
  let U := q.2.1
  let f := q.2.2.1
  let m := q.2.2.2
  if blkB f U then
    (endpointE epsStep f (stem++U)).bind fun i =>
      (endpointE epsStep m (stem++zetaStep q.1 U)).map fun j => (i,j)
  else none

@[rcomp] theorem c_zetaStep : Computable fun p : Bool × Pat => zetaStep p.1 p.2 := by
  unfold zetaStep
  comp

theorem zetaPair_comp : Computable zetaPair := by unfold zetaPair; comp

theorem zetaPair_sound {q : ZInput} (z : zetaPair q = some (i,j)) :
    ∃ x, Nm i x ∧ (ε_ x = x → Nm j (nextOf zet x)) := by
  unfold zetaPair at z
  dsimp only at z
  split_ifs at z with b
  obtain ⟨x,h⟩ := blockOk_sound (V:=q.2.1) (f:=q.2.2.1) epsilon_jump b
  obtain ⟨u,a,c⟩ := Option.bind_eq_some_iff.mp z
  obtain ⟨v,e,r⟩ := Option.map_eq_some_iff.mp c
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
  exact ⟨x,endpointE_rank epsilon_jump a h.rank,fun t =>
    endpointE_rank epsilon_jump e (zetaStep_rank _ h t).rank⟩

theorem zetaPair_all (a : ε_ x = x) (l : x < height εF) :
    ∃ q i j, zetaPair q = some (i,j) ∧ Nm i x ∧ Nm j (nextOf zet x) := by
  obtain ⟨b,U,h,c⟩ := zetaStep_exists a l
  obtain ⟨f,t⟩ := blockOk_of_inCone epsilon_jump h
    (inCone_prefix epsilon_jump (zetaStep_prefix b U) c)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp t).2
  obtain ⟨n,s⟩ := c
  obtain ⟨_,m,j,r⟩ := endpoint_reports s (zetaStep_rank b h a).rank
  have u : blkB f U = true := t
  exact ⟨(b,U,f,m),i,j,by simp [zetaPair,u,e,r],endpointE_rank epsilon_jump e h.rank,
    endpointE_rank epsilon_jump r (zetaStep_rank b h a).rank⟩


theorem zeta_bracket (l : zet 0 ≤ x) (u : x < height εF) :
    ∃ q j k d, zetaPair q = some (j,k) ∧ Nm j d ∧ Nm k (nextOf zet d) ∧
      ε_ d = d ∧ d ≤ x ∧ x < nextOf zet d := by
  obtain ⟨d,h,w,f⟩ := RoadCrossRoot.Open.last_fixed x
  have nz : 0 < zet 0 := (epsilon_pos _).trans_eq (zet_fix 0)
  have a : ε_ d = d := h.resolve_left fun e => f _ (e.trans_lt nz) l (zet_fix 0)
  obtain ⟨q,j,k,t,m,n⟩ := zetaPair_all a (w.trans_lt u)
  have p := next_spec (show Order.IsNormal zet from isNormal_deriv εF) d
  exact ⟨q,j,k,d,t,m,n,a,w,lt_of_not_ge fun r =>
    f _ p.1.1 r ((mem_range_deriv epsilon_jump.normal).mp p.1.2)⟩

def zetaCheck (E : CutAddr → CutAddr) (i : CutAddr) (p : CutAddr × CutAddr) :
    Option CutAddr :=
  cond ((ord3 (E p.1,p.1) == 1) && (!(ord3 (i,p.1) == 0) && (ord3 (i,p.2) == 0))) (some p.2) none

def zetaFind (E : CutAddr → CutAddr) (o i : CutAddr) (n : ℕ) : Option CutAddr :=
  cond (ord3 (i,o) == 0) (some o)
    (((Encodable.decode n).bind zetaPair).bind (zetaCheck E i))

variable {E : CutAddr → CutAddr} {o : CutAddr}

theorem zetaFind_comp (h : Computable E) (o : CutAddr) :
    Computable fun q : CutAddr × ℕ => zetaFind E o q.1 q.2 := by
  have z : Computable fun q : (CutAddr × ℕ) × CutAddr × CutAddr =>
      zetaCheck E q.1.1 q.2 := by
    have i : Computable fun q : (CutAddr × ℕ) × CutAddr × CutAddr => q.1.1 := Computable.fst.comp .fst
    have j : Computable fun q : (CutAddr × ℕ) × CutAddr × CutAddr => q.2.1 := Computable.fst.comp .snd
    have k : Computable fun q : (CutAddr × ℕ) × CutAddr × CutAddr => q.2.2 := Computable.snd.comp .snd
    exact Computable.cond (Primrec.and.to_comp.comp
      (beq_comp (ord3_computable.comp ((h.comp j).pair j)) 1)
      (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (i.pair j)) 0))
        (beq_comp (ord3_computable.comp (i.pair k)) 0)))
      (Computable.option_some.comp k) (.const _)
  exact Computable.cond (beq_comp (ord3_computable.comp (Computable.fst.pair (Computable.const o))) 0)
    (.const _) (Computable.option_bind (Computable.option_bind (Computable.decode.comp .snd)
      (zetaPair_comp.comp .snd).to₂) z.to₂)

theorem zetaFind_sound (h : ∀ i x, Nm i x → Nm (E i) (ε_ x))
    (ho : Nm o (zet 0)) (d : Nm i x) (e : zetaFind E o i n = some j) :
    Nm j (nextOf zet x) := by
  have nz : Order.IsNormal zet := isNormal_deriv εF
  unfold zetaFind at e
  cases b : ord3 (i,o) == 0 with
  | true =>
    rw [b,cond_true] at e
    rw [← Option.some.inj e,next_first nz (lt_of (beq_iff_eq.mp b) d ho)]
    exact ho
  | false =>
    rw [b,cond_false] at e
    obtain ⟨⟨a,k⟩,t,f⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨q,_,m⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨y,v,g⟩ := zetaPair_sound m
    unfold zetaCheck at f
    dsimp only at f
    cases r : (ord3 (E a,a) == 1) && (!(ord3 (i,a) == 0) && (ord3 (i,k) == 0)) with
    | false => rw [r] at f; cases f
    | true =>
      rw [r,cond_true] at f
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at r
      have p := g (eq_of r.1 (h _ _ v) v)
      have l : y ≤ x := not_lt.mp fun u => r.2.1 (ord_lt u d v)
      rw [← Option.some.inj f,nextOf_window nz l (lt_of r.2.2 d p)]
      exact p


theorem zetaFind_all (h : ∀ i x, Nm i x → Nm (E i) (ε_ x))
    (ho : Nm o (zet 0)) (d : Nm i x) :
    ∃ n, (zetaFind E o i n).isSome = true := by
  rcases lt_or_ge x (zet 0) with l|l
  · exact ⟨0,by simp [zetaFind,ord_lt l d ho]⟩
  obtain ⟨q,j,k,y,t,u,v,a,b,c⟩ := zeta_bracket l (low d)
  have no : ord3 (i,o) ≠ 0 := fun e => l.not_gt (lt_of e d ho)
  have no' : ord3 (i,j) ≠ 0 := fun e => b.not_gt (lt_of e d u)
  have w := h _ _ u
  rw [a] at w
  exact ⟨Encodable.encode q,by simp [zetaFind,zetaCheck,t,beq_eq_false_iff_ne.mpr no,beq_eq_false_iff_ne.mpr no',eq_self w u,ord_lt c d v]⟩

/-- On every accepted chain name, return a name of the least fixed
point of epsilon strictly above the input. -/
theorem nextZeta : ∃ f : CutAddr → CutAddr, Computable f ∧
    ∀ i x, Nm i x → Nm (f i) (nextOf zet x) := by
  obtain ⟨E,c,h⟩ := epsP
  obtain ⟨o,u⟩ := ex_name (((zet_mono zero_lt_two).trans zet_core).trans core_height)
  have ci : Computable fun i : CutAddr => isName i := by comp
  obtain ⟨f,g,a⟩ := total_search (zetaFind_comp c o) ci (d:=fun i => i) .id fun i t => by
    obtain ⟨x,d⟩ := isName_iff.mp t
    exact zetaFind_all h u d
  refine ⟨f,g,fun i x d => ?_⟩
  obtain ⟨n,b⟩ := a i (isName_iff.mpr ⟨x,d⟩)
  exact zetaFind_sound h u d b

end LogicUnity.CrossRepo.CodexCrossRoot


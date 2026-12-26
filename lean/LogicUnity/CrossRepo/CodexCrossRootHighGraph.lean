import LogicUnity.CrossRepo.CodexCrossRootHighCode

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk
open RoadCrossRoot (rootAt)
open RoadCrossRoot.Calc.Gen (prefix_lt)
open RoadCrossRoot.CtoA (ex_name)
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
variable {P U V : Pat} {x y z d π α : O} {k m n f : ℕ} {T : ℕ → Pat} {F : O → O}

variable {S : CutAddr × CutAddr → CutAddr} {o : CutAddr}

def Indexed (S : CutAddr × CutAddr → CutAddr) (o : CutAddr) (U : Pat) : Prop :=
  ∃ cs i, evalCmds S o cs = some (U,i)

theorem Indexed.next (u : Indexed S o U)
    (a : ∀ i, ∃ c j, exec S (U,i) c = some (V,j)) : Indexed S o V := by
  obtain ⟨cs,i,h⟩ := u
  obtain ⟨c,j,e⟩ := a i
  exact ⟨cs ++ [c],j,by rw [evalCmds_snoc,h,Option.bind_some,e]⟩

theorem Indexed.feed_step (u : Indexed S o U) (v : InCone epsStep U) :
    Indexed S o (U ++ feed epsStep (slot U)) := by
  obtain ⟨n,r⟩ := v
  obtain ⟨m,h⟩ := endpointE_halts epsilon_jump r
  obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp (h m le_rfl)
  refine u.next fun i => ⟨(0,[],0,0,m),S (i,j),?_⟩
  simp only [exec,feedAt,e]
  rfl

theorem Indexed.digit_step (u : Indexed S o U) (v : blockOk epsStep f V = true) :
    Indexed S o (U ++ Product.placed epsStep V (slot U)) := by
  obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp v).2
  have b : blkB f V = true := v
  refine u.next fun i => ⟨(1,V,0,0,f),S (i,j),?_⟩
  simp only [exec,digitAt,b,e,if_true]
  rfl

theorem Indexed.higher_step {s : EpsStep} (u : Indexed S o U)
    (ok : stepOk epsStep m s = true) (h : higher s = true)
    (v : InCone epsStep (evalStep epsStep U s)) :
    Indexed S o (evalStep epsStep U s) := by
  obtain ⟨f,n,hf⟩ := decodeEpsStep_onto s
  obtain ⟨a,w⟩ := v
  obtain ⟨k,d⟩ := endpointE_halts epsilon_jump w
  obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp (d (max m k) (le_max_right ..))
  have b : stepB (max m k) f n = true := by
    rw [← stepB_eq,hf f le_rfl]
    exact stepOk_mono (le_max_left ..) ok
  have a : higherB f n = true := by rw [← higherB_eq,hf f le_rfl,h]
  have g : stepE f U n = evalStep epsStep U s := by rw [← stepE_eq,hf f le_rfl]
  by_cases z : U = evalStep epsStep U s
  · exact z ▸ u
  refine u.next fun i => ⟨(2,[],f,n,max m k),j,?_⟩
  change higherAt (U,i) f n (max m k) = _
  simp only [higherAt,b,a,g,Bool.and_self,if_true,if_neg z,e]
  rfl

theorem Indexed.repeat {T : ℕ → Pat} (seg : Segment T)
    (step : ∀ {X}, Indexed S o X → InCone epsStep X → Indexed S o (X++T (slot X)))
    (u : Indexed S o U) (l : 0 < U.length)
    (v : InCone epsStep (Product.sequence U (T (slot U)) n)) :
    Indexed S o (Product.sequence U (T (slot U)) n) := by
  induction n with
  | zero => rwa [Product.sequence_zero]
  | succ n ih =>
    rw [seg.repeat_step l] at v ⊢
    have p := inCone_prefix epsilon_jump (List.prefix_append ..) v
    exact step (ih p) p

theorem Indexed.digits (u : Indexed S o U) (l : 0 < U.length)
    {ds : Digits} (d : digitsOk epsStep f ds = true)
    (v : InCone epsStep (emitDigits epsStep U ds)) : Indexed S o (emitDigits epsStep U ds) := by
  induction ds generalizing U with
  | nil => exact u
  | cons r ds ih =>
    obtain ⟨V,n⟩ := r
    rw [digitsOk,List.all_cons,Bool.and_eq_true] at d
    obtain ⟨h,k⟩ := d
    rw [emitDigits] at v ⊢
    have p := inCone_prefix epsilon_jump (digit_prefix ..) v
    exact ih (Indexed.repeat (epsilon_jump.toSegment.placed V) (fun w _ => w.digit_step h)
      u l p) (by simp only [Product.sequence,List.length_append]; omega) k v

theorem Indexed.step (u : Indexed S o U) (l : 0 < U.length) {s : EpsStep}
    (ok : stepOk epsStep f s = true) (v : InCone epsStep (evalStep epsStep U s)) :
    Indexed S o (evalStep epsStep U s) := by
  by_cases h : higher s = true
  · exact u.higher_step ok h v
  cases s with
  | feed b n =>
    cases b <;> first | exact (h rfl).elim | exact Indexed.repeat epsilon_jump.toSegment.feed (fun r a => r.feed_step a) u l v
  | emit b ds =>
    obtain ⟨_,hd⟩ := Bool.and_eq_true_iff.mp ok
    cases b <;> first | exact (h rfl).elim | exact u.digits l hd v
  | _ => exact (h rfl).elim

theorem prog_pre (U : Pat) (s : List EpsStep) : U <+: runProgFrom epsStep U s := by
  induction s generalizing U with
  | nil => exact List.prefix_refl _
  | cons t ts ih => exact (step_pre U t).trans (ih _)

theorem Indexed.prog (u : Indexed S o U) (l : 0 < U.length) {s : List EpsStep}
    (ok : progOk epsStep f s = true) (v : InCone epsStep (runProgFrom epsStep U s)) :
    Indexed S o (runProgFrom epsStep U s) := by
  induction s generalizing U with
  | nil => exact u
  | cons t ts ih =>
    rw [runProgFrom] at v ⊢
    rw [progOk,List.all_cons,Bool.and_eq_true] at ok
    exact ih (u.step l ok.1 (inCone_prefix epsilon_jump (prog_pre ..) v))
      (l.trans_le (step_pre U t).length_le) ok.2 v


theorem above_indexed (S : CutAddr × CutAddr → CutAddr) (o : CutAddr)
    (lo : coreBound ≤ ε_ x) (hi : ε_ x < height εF) :
    ∃ U, Indexed S o U ∧ InCone epsStep U ∧ Block U (ε_ x) := by
  obtain ⟨k,b⟩ := epsTab_spec.2.2 x lo hi
  unfold aboveCoreTab at b
  dsimp only at b
  split_ifs at b with t
  · obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp d
    let cs := decodeProg k.unpair.1 k.unpair.2
    let U := runProg epsStep cs
    have iv : InCone epsStep (Product.advance U) :=
      ⟨i.1,cwalk_reach (rootAt epsilon_jump _).1 (endpointE_sound epsilon_jump e).1⟩
    have v : InCone epsStep U := inCone_prefix epsilon_jump
      (by rw [advance_step]; exact List.prefix_append ..) iv
    have u : Indexed S o factorRows := ⟨[],o,rfl⟩
    exact ⟨U,u.prog (by decide) a v,v,b⟩
  · have t := hasRankRaw_unique b.rank rootZero_block.rank
    have l : ε_ (0:O) < coreBound :=
      (epsilon_jump.normal.strictMono (omega0_pos.trans (by
        have z := omega0_lt_epsilon (coreBound:O)
        rwa [core_epsilon] at z))).trans_eq core_epsilon
    exact False.elim (l.not_ge (lo.trans_eq t))

theorem graph_high : GraphOn (fun x => coreBound ≤ ε_ x ∧ ε_ x < height εF) := by
  obtain ⟨S,cS,s⟩ := sum_program
  obtain ⟨o,b⟩ := ex_name core_height
  let G : List Cmd × ℕ → Option (CutAddr × CutAddr) := fun p =>
    (evalCmds S o p.1).bind fun u =>
      (endpointE epsStep p.2 (stem++u.1)).map fun i => (u.2,i)
  have c : Computable G := by
    have a : Computable fun p : (List Cmd × ℕ) × IState =>
        (endpointE epsStep p.1.2 (stem++p.2.1)).map fun i => (p.2.2,i) := by comp
    exact Computable.option_bind ((evalCmds_comp cS o).comp .fst) a.to₂
  refine graph_from G c ?_ ?_
  · intro p i j e
    obtain ⟨u,e,h⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨a,m,r⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x,q,d⟩ := evalCmds_sound s b e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    exact ⟨x,d,endpointE_rank epsilon_jump m q.rank⟩
  · rintro x ⟨l,h⟩
    obtain ⟨U,⟨cs,i,e⟩,⟨n,w⟩,a⟩ := above_indexed S o l h
    obtain ⟨y,q,d⟩ := evalCmds_sound s b e
    obtain rfl := epsilon_jump.normal.strictMono.injective (hasRankRaw_unique q.rank a.rank)
    obtain ⟨_,m,j,t⟩ := endpoint_reports w a.rank
    exact ⟨(cs,m),i,j,by simp only [G,e,Option.bind_some,t]; rfl,d,endpointE_rank epsilon_jump t a.rank⟩

end LogicUnity.CrossRepo.CodexCrossRoot


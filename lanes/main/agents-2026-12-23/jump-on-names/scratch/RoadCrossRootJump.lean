import LogicUnity.CrossRepo.RoadCrossRootNamesOrdEJump
import LogicUnity.CrossRepo.RoadCrossRootJumpChain
import LogicUnity.CrossRepo.RoadCrossRootJumpLow
/-!
# CROSS-ROOT: all epsilon steps on names, from starting tapes

A *starting tape* for ε_a is a block W of rank ε_d with d ≤ a < d+ε_d such that W, followed by its own copy on one stub row, is in the cone (`Start true`); from C on also with the base step and a feedback row instead (`Start false`). One index run over W gives every ε_(d+y), y < ε_d.

* **`jump_of_starts`**: `NamesC`, and a starting tape for every epsilon number below H, give `JumpP` (all steps from x to the epsilon number with index ix x + am k n, on names). The tapes have to exist; no table of them is needed.
* `starts_known`: starting tapes exist for all epsilon numbers below φ(ω,φ(ω,0)) and from C to H. So `ordE_of_gap`: `NamesC` and starting tapes for [φ(ω,φ(ω,0)), C) give names for `OrdE`.
* **`ordE_of_startTab`**: one computable table of starting tapes for that gap gives `NamesC` and names for `OrdE`. `start_of_feed`: the condition with the rows [stub, back] after W is enough.
* **`jumpTab_iff`, `startTab_iff`**: a computable table for the gap is the same as `NamesC` and the bare existence of its tapes, for blocks with their ε-jump and for starting tapes. `next_of_exists`: for the next epsilon number, `NamesC` and the existence of blocks with their ε-jump are enough.
* `next_known_top`, `ordJ_of_table_top`: the statements of `RoadCrossRootNamesOrdEJump` with the smaller gap.

The part below φ(ω,φ(ω,0)) rests on `GeminiCrossRootEpsTransfinite` (by Gemini; statements read by us, N:integrate-gemini-4).
Open: `NamesC`, `JumpP`, `NextP`, and whether the tapes in the gap exist. Nothing here builds a tape there.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace LogicUnity.CrossRepo.RoadCrossRoot.Jump

open Ordinal
open LogicUnity.TrackA hiding phiOmega
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack
open BOPath.Above.Product hiding feed
open LogicUnity.CrossRepo.RoadCrossRoot
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Comp RoadCrossRoot.Open
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab RoadCrossRoot.Compose.EpsLow
open RoadCrossRoot.Compose.EpsZeta
open RoadCrossRoot.Calc.Gen
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open GeminiCrossRootFreeBaseVeblen
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
open GeminiCrossRootEpsTransfinite
open RoadCrossRoot.NOrdE (ix ix_lt lt_iff ix_cases ix_of am am_program JumpP NextP ordE_iff ordJ_iff next_table)
open RoadCrossRoot.CtoA (low ex_name eq_of eq_self lt_of ord_lt beq_comp om_low mul_pow_of_namesC)
open RoadCrossRoot.Plain.PlainArith (total_search ord3 ord3_computable sum_program)
local notation "Nm" => denotesE epsStep
variable {U V W X P : Pat} {a c d x y : O} {i j : CutAddr} {k n m f : ℕ} {t : Bool}

/-! ## Starting tapes -/

/-- W with its own copy on one stub row, or W with the base step and a feedback row. -/
def tape (t : Bool) (W : Pat) : Pat := cond t (W ++ segK 0 W (slot W)) (W ++ Product.feed epsStep (slot W))
/-- **A starting tape**: a block of rank ε_d such that `tape t W` is in the cone. -/
def Start (t : Bool) (W : Pat) (d : O) : Prop := Block W (ε_ d) ∧ ∃ n, Reaches (family epsStep n) (stem ++ tape t W)
/-- Some starting tape of rank ε_d with d ≤ a < d+ε_d. -/
def Starts (a : O) : Prop := ∃ t W d, Start t W d ∧ d ≤ a ∧ a < d+ε_ d

theorem len_pos (h : Block W (ε_ d)) : 0 < W.length := by
  by_contra! h0
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
  exact (one_lt_omega0.trans (omega0_lt_epsilon d)).ne' (hasRankRaw_unique h.rank unit.rank)
theorem tape_block (h : Block W (ε_ d)) : ∀ t, ∃ x, Block (tape t W) x
  | true => ⟨_,lift_rankK 0 h h (len_pos h)⟩
  | false => ⟨_,(fromBase_adv epsilon_jump (omega0_opow_epsilon d)).feed_rank (a:=0) (by rwa [fromBase,pre_zero]) (len_pos h)⟩
theorem tape_pre (t : Bool) (W : Pat) : W <+: tape t W := by cases t <;> exact List.prefix_append ..

/-- **The condition with `feed2`**: [stub, back] after W is enough. -/
theorem start_of_feed (h : Block W (ε_ d)) (r : Reaches (family epsStep n) (stem ++ (W ++ feed2 (slot W)))) : Start true W d := by
  have q : feed2 (slot W) = feed 1 (slot W) := rfl
  rw [q] at r
  exact ⟨h,n,r.trans (InPlace.reaches (inplace_feed_succ 0 h (len_pos h)) (step_feed_rank 0 h (len_pos h)))⟩

/-- Starting tapes for the known epsilon numbers. -/
theorem starts_known (hi : ε_ a < height εF) (h : ε_ a < phiOmTop ∨ coreBound ≤ ε_ a) : Starts a := by
  rcases h with h|h
  · obtain ⟨W,d,b,l,r,p⟩ := JumpLow.spine_below h
    exact ⟨true,W,d,⟨b,0,reached_of_inplace epsilon_jump 0 (.trans (.pre (List.prefix_append ..) (.refl _)) p)⟩,l,r⟩
  · obtain ⟨n,W,d,b,l,r,p⟩ := JumpChain.spine_above h hi
    exact ⟨false,W,d,⟨b,n,p⟩,l,r⟩

/-! ## One index run -/

/-- The index run over W. -/
def runT (t : Bool) (W : Pat) (ds : Digits) : Pat := cond t (emitK 0 W (weightDigits ds)) (emitDigits epsStep W ds)

theorem ceil_reach (l : n ≤ m) : Reaches (family epsStep m) (stem ++ ceilingRows epsStep n) :=
  reach_pre (rootAt epsilon_jump m).1 (ordered l) (by simp [stem,LogicUnity.TrackA.Raw.base])

theorem run_ok (h : Start t W d) (di : Nm i y) (yl : y < ε_ d) {r} (hr : digitsOf epsStep (i.1+1) f i = some r) :
    Block (runT t W r.1) (ε_ (d+y)) ∧ ∃ n, Reaches (family epsStep n) (stem ++ Product.advance (runT t W r.1)) := by
  obtain ⟨hW,n,rX⟩ := h
  have lW := len_pos hW
  have ez := omega0_opow_epsilon d
  have hf := digitsOf_sound epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _)) hr
  set N := max n (i.1+1)
  have hR : Block (ceilingRows epsStep N) (ceilingAt (stage εF N)) := ceiling_block (support epsilon_jump N)
  have acc := raw_calls_accessible hR.rank
  obtain ⟨x,hX⟩ := tape_block hW t
  have rX' : Reaches (stem ++ ceilingRows epsStep N) (stem ++ tape t W) := (ceil_reach (le_max_left n (i.1+1))).trans rX
  have dX : InPlace (ceilingRows epsStep N) (tape t W) := inplace_complete _ acc hR (.refl _) hX.linked rX'
  have hS : Block (ceilingRows epsStep (i.1+1)) (ceilingAt (stage εF (i.1+1))) := ceiling_block (support epsilon_jump (i.1+1))
  have dS : InPlace (ceilingRows epsStep N) (ceilingRows epsStep (i.1+1)) :=
    inplace_complete _ acc hR (.refl _) hS.linked (ceil_reach (le_max_right n (i.1+1)))
  have dW : InPlace (ceilingRows epsStep N) W := dX.trans (.pre (tape_pre t W) (.refl _))
  have fin : ∀ {V}, InPlace (tape t W) (Product.advance V) → ∃ n, Reaches (family epsStep n) (stem ++ Product.advance V) :=
    fun q => ⟨n,rX.trans (InPlace.reaches q hX)⟩
  cases t with
  | true =>
    have yl' : (ω:O)*y < ε_ d := by
      have m := isPrincipal_mul_omega0_opow_opow (ε_ d)
      rw [omega0_opow_epsilon, omega0_opow_epsilon] at m
      exact m (omega0_lt_epsilon _) yl
    have qf := weightFits hR (.pre (List.prefix_append ..) (.refl _)) hf.fits dS hf.pos hW dW yl'
    obtain ⟨b,_,p⟩ := QFits.closeK 0 (a:=d) qf hW lW hW lW
    rw [closeAt_feed_zero] at p
    exact ⟨b,fin p⟩
  | false =>
    have ff : Fits W r.1 y := by
      have pos := hf.pos
      revert pos yl
      rcases r with ⟨ds,_⟩
      cases hf.fits with
      | nil => exact fun _ _ => .nil _
      | @cons _ X x z k ds v c g =>
        intro yl pos
        have kp : 1 ≤ k := pos (X,k) List.mem_cons_self
        have xl : x ≤ x*(k:O)+z := (Ordinal.le_mul_left _ (by exact_mod_cast kp)).trans le_self_add
        exact .cons v (initial_below hR hW v dW (dS.trans c) (xl.trans_lt yl)) g
    obtain ⟨b,p⟩ := ff.spare (fromBase_adv epsilon_jump ez) (U:=W) (α:=0) (by rwa [fromBase,pre_zero]) lW hW
    rw [zero_add,JumpChain.fromBase_eps] at b
    have q := (fed_inplace epsilon_jump hW ez lW (.refl _)).trans p
    rw [← advance_step] at q
    exact ⟨b,fin q⟩

/-! ## A computable table from starting tapes, and `NamesC` -/

/-- All index runs from the entries of B. -/
def runTab (B : ℕ → Pat) (n : ℕ) : Pat := (stepEmit 0 (B n.unpair.1) n.unpair.2.unpair.1 (nameN n.unpair.2.unpair.2)).getD rootZero
theorem runTab_computable {B : ℕ → Pat} (h : Computable B) : Computable (runTab B) := by
  obtain ⟨g,cg,hg⟩ : ∃ g : Pat × ℕ → Pat, Computable g ∧ ∀ W n, g (W,n) = (stepEmit 0 W n.unpair.1 (nameN n.unpair.2)).getD rootZero := by
    have h : Computable fun q : Pat × ℕ => (stepEmit 0 q.1 q.2.unpair.1 (nameN q.2.unpair.2)).getD rootZero := by comp
    exact ⟨_,h,fun _ _ => rfl⟩
  have u : Computable Nat.unpair := Primrec.unpair.to_comp
  exact (cg.comp ((h.comp (Computable.fst.comp u)).pair (Computable.snd.comp u))).of_eq fun n => hg _ _
theorem runTab_ok {B : ℕ → Pat} (h : ∀ k, ∃ d, Start true (B k) d) : AtomsOk epsStep (runTab B) := by
  intro n
  unfold runTab
  cases e : stepEmit 0 (B n.unpair.1) n.unpair.2.unpair.1 (nameN n.unpair.2.unpair.2) with
  | none => exact zero_atom epsilon_jump
  | some U =>
    obtain ⟨d,s⟩ := h n.unpair.1
    generalize B n.unpair.1 = W at e s
    generalize nameN n.unpair.2.unpair.2 = i at e
    unfold stepEmit at e
    split_ifs at e with q
    · obtain ⟨y,di⟩ := isName_iff.mp q
      cases hm : endpointE epsStep n.unpair.2.unpair.1 (stem ++ W) with
      | none => simp [hm] at e
      | some m =>
        cases hr : digitsOf epsStep (i.1+1) n.unpair.2.unpair.1 i with
        | none => simp [hm,hr] at e
        | some r =>
          simp only [hm,hr] at e
          split_ifs at e with l
          · cases e
            have yl := (comparisonE epsilon_jump di (endpointE_rank epsilon_jump hm s.1.rank)).mp l
            obtain ⟨b,n,p⟩ := run_ok s di yl hr
            exact ⟨_,n,b,p⟩
theorem run_ex (s : Start true W d) (l : d ≤ a) (r : a < d+ε_ d) (hi : ε_ a < height εF) : ∃ f i U, stepEmit 0 W f i = some U ∧ Block U (ε_ a) := by
  obtain ⟨y,rfl⟩ := exists_add_of_le l
  have yl : y < ε_ d := (add_lt_add_iff_left d).mp r
  obtain ⟨i,di⟩ := ex_name (((le_add_self).trans (isNormal_veblen 1).strictMono.le_apply).trans_lt hi)
  obtain ⟨M,q,hq⟩ := digitsOf_halts epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _))
  obtain ⟨n,rX⟩ := s.2
  have rW : Reaches (family epsStep n) (stem ++ W) := rX.trans (reach_pre ((rootAt epsilon_jump n).1.reached rX)
    ((List.prefix_append_right_inj _).mpr (tape_pre true W)) (by simp [stem,LogicUnity.TrackA.Raw.base]))
  obtain ⟨N,hN⟩ := endpointE_halts epsilon_jump rW
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (hN _ (le_max_left N M))
  have lt := (comparisonE epsilon_jump di (endpointE_rank epsilon_jump hm s.1.rank)).mpr yl
  obtain ⟨Q,hQ,_⟩ := id di
  refine ⟨max N M,i,_,?_,(run_ok s di yl (hq M le_rfl)).1⟩
  unfold stepEmit
  rw [if_pos (by rw [hQ]; rfl),hm,hq _ (le_max_right N M)]
  dsimp only
  rw [if_pos lt]; rfl

/-- **The condition on a table for the epsilon numbers in [φ(ω,φ(ω,0)), C).** It is a hypothesis; no such table is known. -/
def StartTab : Prop := ∃ B : ℕ → Pat, Computable B ∧
    (∀ k, ∃ d n, Block (B k) (ε_ d) ∧ Reaches (family epsStep n) (stem ++ (B k ++ segK 0 (B k) (slot (B k))))) ∧
    ∀ a : O, phiOmTop ≤ ε_ a → ε_ a < coreBound → ∃ k d, Block (B k) (ε_ d) ∧ d ≤ a ∧ a < d+ε_ d

theorem namesC_of_startTab (h : StartTab) : NamesC := by
  obtain ⟨B,cB,ok,all⟩ := h
  refine namesC_of_phiOmTop_gap ⟨runTab B,runTab_computable cB,runTab_ok fun k => ?_,fun a lo hi => ?_⟩
  · obtain ⟨d,n,b,r⟩ := ok k; exact ⟨d,b,n,r⟩
  · obtain ⟨k,d,b,l,r⟩ := all a lo hi
    obtain ⟨_,n,_,p⟩ := ok k
    obtain ⟨f,i,U,e,u⟩ := run_ex ⟨b,n,p⟩ l r (hi.trans core_height)
    refine ⟨Nat.pair k (Nat.pair f (Encodable.encode i)),?_⟩
    have e' : EpsLow.nameN (Encodable.encode i) = i := by rw [EpsLow.nameN,Encodable.encodek]; rfl
    rw [runTab]
    simp only [Nat.unpair_pair,e',e]
    exact u

/-! ## Index runs on names -/

def runR (s : ℕ) (t : Bool) (W : Pat) (i : CutAddr) : Option CutAddr :=
  if isName i = true then (endpointE epsStep s (stem ++ W)).bind fun m =>
    if ltE epsStep i m = true then (digitsOf epsStep (i.1+1) s i).bind fun r => endpointE epsStep s (stem ++ runT t W r.1) else none
  else none
def seen (s : ℕ) (t : Bool) (W : Pat) : Bool := W.all formOK && (endpointE epsStep s (stem ++ tape t W)).isSome
theorem runR_computable : Computable fun q : ℕ × (Bool × Pat) × CutAddr => runR q.1 q.2.1.1 q.2.1.2 q.2.2 := by comp
theorem seen_computable : Computable fun q : ℕ × (Bool × Pat) × CutAddr => seen q.1 q.2.1.1 q.2.1.2 := by comp

theorem runR_sound (s : Start t W d) (e : runR f t W i = some j) : ∃ y, Nm i y ∧ y < ε_ d ∧ Nm j (ε_ (d+y)) := by
  unfold runR at e
  split_ifs at e with q
  obtain ⟨y,di⟩ := isName_iff.mp q
  obtain ⟨m,hm,e⟩ := Option.bind_eq_some_iff.mp e
  split_ifs at e with l
  obtain ⟨r,hr,e⟩ := Option.bind_eq_some_iff.mp e
  have yl := (comparisonE epsilon_jump di (endpointE_rank epsilon_jump hm s.1.rank)).mp l
  exact ⟨y,di,yl,endpointE_rank epsilon_jump e (run_ok s di yl hr).1.rank⟩
theorem pre_reach (r : Reaches (family epsStep n) (stem ++ V)) (p : W <+: V) : Reaches (family epsStep n) (stem ++ W) :=
  r.trans (reach_pre ((rootAt epsilon_jump n).1.reached r) ((List.prefix_append_right_inj _).mpr p) (by simp [stem,LogicUnity.TrackA.Raw.base]))
theorem Start.reach (s : Start t W d) : ∃ n, Reaches (family epsStep n) (stem ++ W) := s.2.imp fun _ r => pre_reach r (tape_pre t W)
theorem runR_halts (s : Start t W d) (di : Nm i y) (yl : y < ε_ d) : ∃ N, ∀ f, N ≤ f → ∃ j, runR f t W i = some j := by
  obtain ⟨n,rW⟩ := s.reach
  obtain ⟨N1,h1⟩ := endpointE_halts epsilon_jump rW
  obtain ⟨N2,r,h2⟩ := digitsOf_halts epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _))
  obtain ⟨b,m,rV⟩ := run_ok s di yl (h2 N2 le_rfl)
  obtain ⟨N3,h3⟩ := endpointE_halts epsilon_jump (pre_reach rV (W:=runT t W r.1) (by rw [advance_step]; exact List.prefix_append ..))
  refine ⟨max N1 (max N2 N3),fun f l => ?_⟩
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (h1 f (by omega))
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (h3 f (by omega))
  have lt := (comparisonE epsilon_jump di (endpointE_rank epsilon_jump hm s.1.rank)).mpr yl
  refine ⟨j,?_⟩
  unfold runR
  rw [if_pos (isName_iff.mpr ⟨y,di⟩),hm,Option.bind_some,if_pos lt,h2 f (by omega),Option.bind_some]
  exact hj

/-- **The index runs as one program.** It answers only at starting tapes, always rightly, and at every one of them. -/
theorem run_program (h : NamesC) : ∃ R : ℕ × (Bool × Pat) × CutAddr → Option CutAddr, Computable R ∧
    (∀ s t W i u, R (s,(t,W),i) = some u → ∃ d y, Start t W d ∧ Nm i y ∧ y < ε_ d ∧ Nm u (ε_ (d+y))) ∧
    ∀ t W d i y, Start t W d → Nm i y → y < ε_ d → ∃ N, ∀ s, N ≤ s → ∃ u, R (s,(t,W),i) = some u := by
  obtain ⟨_,p,_,cp,_,hp⟩ := mul_pow_of_namesC h
  obtain ⟨w,hw⟩ := ex_name om_low
  have cm : Computable fun q : ℕ × (Bool × Pat) × CutAddr => endpointE epsStep q.1 (stem ++ q.2.1.2) := by comp
  have cq : Computable fun m : CutAddr => ord3 (p (w,m),m) == 1 :=
    beq_comp (ord3_computable.comp ((cp.comp ((Computable.const w).pair .id)).pair .id)) 1
  have cc : Computable fun q : (ℕ × (Bool × Pat) × CutAddr) × CutAddr => cond (seen q.1.1 q.1.2.1.1 q.1.2.1.2 && ord3 (p (w,q.2),q.2) == 1) (runR q.1.1 q.1.2.1.1 q.1.2.1.2 q.1.2.2) none :=
    Computable.cond (Primrec.and.to_comp.comp (seen_computable.comp .fst) (cq.comp .snd)) (runR_computable.comp .fst) (Computable.const none)
  refine ⟨fun q => (endpointE epsStep q.1 (stem ++ q.2.1.2)).bind fun m => cond (seen q.1 q.2.1.1 q.2.1.2 && ord3 (p (w,m),m) == 1) (runR q.1 q.2.1.1 q.2.1.2 q.2.2) none,
    Computable.option_bind cm cc.to₂,fun s t W i u e => ?_,fun t W d i y st di yl => ?_⟩
  · obtain ⟨m,hm,e⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at hm e
    cases q : seen s t W && ord3 (p (w,m),m) == 1 with
    | false => rw [q] at e; cases e
    | true =>
      rw [q] at e
      simp only [Bool.and_eq_true,beq_iff_eq,seen] at q
      obtain ⟨⟨q1,q2⟩,q3⟩ := q
      obtain ⟨_,rt,x,hx,dx⟩ := endpointE_sound epsilon_jump hm
      obtain ⟨d,rfl⟩ := eps_index (eq_of q3 (hp _ _ _ _ hw dx) dx)
      obtain ⟨m',hm'⟩ := Option.isSome_iff_exists.mp q2
      have st : Start t W d := ⟨⟨links_iff.mp q1,rt,hx⟩,m'.1,cwalk_reach (rootAt epsilon_jump _).1 (endpointE_sound epsilon_jump hm').1⟩
      obtain ⟨y,a,b,c⟩ := runR_sound st e
      exact ⟨d,y,st,a,b,c⟩
  · obtain ⟨n,rW⟩ := st.reach
    obtain ⟨N1,h1⟩ := endpointE_halts epsilon_jump rW
    obtain ⟨_,rT⟩ := st.2
    obtain ⟨N2,h2⟩ := endpointE_halts epsilon_jump rT
    obtain ⟨N3,h3⟩ := runR_halts st di yl
    refine ⟨max N1 (max N2 N3),fun s l => ?_⟩
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (h1 s (by omega))
    obtain ⟨u,hu⟩ := h3 s (by omega)
    have dm := endpointE_rank epsilon_jump hm st.1.rank
    have q3 : ord3 (p (w,m),m) = 1 := by
      have := hp _ _ _ _ hw dm
      rw [omega0_opow_epsilon] at this
      exact eq_self this dm
    refine ⟨u,?_⟩
    dsimp only
    rw [hm,Option.bind_some,seen,links_iff.mpr st.1.linked,h2 s (by omega),q3]
    exact hu

theorem add_eps (h : x < ε_ d) (k : y < ε_ d) : x+y < ε_ d := by
  have p := isPrincipal_add_omega0_opow (ε_ d)
  rw [omega0_opow_epsilon] at p
  exact p h k
theorem am_eps (k n : ℕ) (d : O) : am k n < ε_ d := by
  have nl : ∀ n : ℕ, (n:O) < ε_ d := fun n => (natCast_lt_omega0 n).trans (omega0_lt_epsilon d)
  have ml : (ω:O)*(k:O) < ε_ d := by
    have m := isPrincipal_mul_omega0_opow_opow (ε_ d)
    rw [omega0_opow_epsilon, omega0_opow_epsilon] at m
    exact m (omega0_lt_epsilon d) (nl k)
  refine (NOrdE.am_le k n).trans_lt ?_
  calc (ω:O)^(ω*(k:O)+(n:O)) < ω^(ε_ d) := (isNormal_opow one_lt_omega0).strictMono (add_eps ml (nl n))
    _ = ε_ d := omega0_opow_epsilon d

/-- **All epsilon steps on names, from `NamesC` and starting tapes.** That the tapes exist is enough; no table of them is needed. -/
theorem jump_of_starts (h : NamesC) (all : ∀ a, ε_ a < height εF → Starts a) : JumpP := by
  obtain ⟨R,cR,sR,tR⟩ := run_program h
  obtain ⟨A,cA,hA⟩ := am_program h
  obtain ⟨S,cS,hS⟩ := sum_program
  obtain ⟨o,ho⟩ := ex_name (one_lt_omega0.trans om_low)
  have e0 : ε_ (0:O) < height εF := Wide.height_index (omega0_pos.trans om_low)
  obtain ⟨z,hz⟩ := ex_name e0
  obtain ⟨t0,W0,d0,s0,l0,_⟩ := all 0 e0
  obtain rfl := nonpos_iff_eq_zero.mp l0
  let G : (CutAddr × ℕ × ℕ) × ℕ × (Bool × Pat) × CutAddr → Option CutAddr := fun q =>
    (R (q.2.1,q.2.2.1,q.2.2.2)).bind fun u => (R (q.2.1,q.2.2.1,S (q.2.2.2,o))).bind fun v =>
      cond (!(ord3 (q.1.1,u) == 0) && ord3 (q.1.1,v) == 0) (R (q.2.1,q.2.2.1,S (S (q.2.2.2,o),A q.1.2))) none
  have cG : Computable G := by
    have a1 : Computable fun q : (CutAddr × ℕ × ℕ) × ℕ × (Bool × Pat) × CutAddr => S (q.2.2.2,o) := cS.comp ((Computable.snd.comp (Computable.snd.comp .snd)).pair (Computable.const o))
    have r (g : (CutAddr × ℕ × ℕ) × ℕ × (Bool × Pat) × CutAddr → CutAddr) (c : Computable g) : Computable fun q : (CutAddr × ℕ × ℕ) × ℕ × (Bool × Pat) × CutAddr => R (q.2.1,q.2.2.1,g q) :=
      cR.comp ((Computable.fst.comp .snd).pair ((Computable.fst.comp (Computable.snd.comp .snd)).pair c))
    have r1 := r _ (Computable.snd.comp (Computable.snd.comp .snd))
    have r2 := r _ a1
    have r3 := r _ (cS.comp (a1.pair (cA.comp (Computable.snd.comp .fst))))
    have i1 : Computable fun q : (((CutAddr × ℕ × ℕ) × ℕ × (Bool × Pat) × CutAddr) × CutAddr) × CutAddr => q.1.1.1.1 := Computable.fst.comp (Computable.fst.comp (Computable.fst.comp .fst))
    have last : Computable fun q : (((CutAddr × ℕ × ℕ) × ℕ × (Bool × Pat) × CutAddr) × CutAddr) × CutAddr =>
        cond (!(ord3 (q.1.1.1.1,q.1.2) == 0) && ord3 (q.1.1.1.1,q.2) == 0) (R (q.1.1.2.1,q.1.1.2.2.1,S (S (q.1.1.2.2.2,o),A q.1.1.1.2))) none :=
      Computable.cond (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (i1.pair (Computable.snd.comp .fst))) 0))
        (beq_comp (ord3_computable.comp (i1.pair .snd)) 0)) (r3.comp (Computable.fst.comp .fst)) (Computable.const none)
    have mid : Computable fun q : ((CutAddr × ℕ × ℕ) × ℕ × (Bool × Pat) × CutAddr) × CutAddr => (R (q.1.2.1,q.1.2.2.1,S (q.1.2.2.2,o))).bind fun v =>
        cond (!(ord3 (q.1.1.1,q.2) == 0) && ord3 (q.1.1.1,v) == 0) (R (q.1.2.1,q.1.2.2.1,S (S (q.1.2.2.2,o),A q.1.1.2))) none :=
      Computable.option_bind (r2.comp .fst) last.to₂
    exact Computable.option_bind r1 mid.to₂
  let p : CutAddr × ℕ × ℕ → ℕ → Option CutAddr := fun q s => cond (ord3 (q.1,z) == 0) (R (s,(t0,W0),A q.2)) ((Encodable.decode (α:=ℕ × (Bool × Pat) × CutAddr) s).bind fun c => G (q,c))
  have cp : Computable fun q : (CutAddr × ℕ × ℕ) × ℕ => p q.1 q.2 :=
    Computable.cond (beq_comp (ord3_computable.comp ((Computable.fst.comp .fst).pair (Computable.const z))) 0)
      (cR.comp (Computable.snd.pair ((Computable.const (t0,W0)).pair (cA.comp (Computable.snd.comp .fst)))))
      (Computable.option_bind (Computable.decode.comp .snd) (cG.comp ((Computable.fst.comp .fst).pair .snd)).to₂)
  have right : ∀ i x k n s u, Nm i x → p (i,k,n) s = some u → Nm u (ε_ (ix x+am k n)) := by
    intro i x k n s u d e
    dsimp only [p] at e
    cases q : ord3 (i,z) == 0 with
    | true =>
      rw [q] at e
      have x0 := lt_iff.mp (lt_of (beq_iff_eq.mp q) d hz)
      obtain ⟨d',y,s1,a,_,b⟩ := sR _ _ _ _ _ e
      have := epsilon_jump.normal.strictMono.injective (hasRankRaw_unique s1.1.rank s0.1.rank)
      rw [nonpos_iff_eq_zero.mp x0]
      rwa [this,denotesE_unique a (hA k n)] at b
    | false =>
      rw [q] at e
      obtain ⟨⟨s,⟨t,W⟩,j⟩,_,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨u1,h1,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨u2,h2,e⟩ := Option.bind_eq_some_iff.mp e
      dsimp only at h1 h2 e
      cases v : !(ord3 (i,u1) == 0) && ord3 (i,u2) == 0 with
      | false => rw [v] at e; cases e
      | true =>
        rw [v] at e
        obtain ⟨d1,y1,s1,a1,_,b1⟩ := sR _ _ _ _ _ h1
        obtain ⟨d2,y2,s2,a2,_,b2⟩ := sR _ _ _ _ _ h2
        obtain ⟨d3,y3,s3,a3,_,b3⟩ := sR _ _ _ _ _ e
        obtain rfl := epsilon_jump.normal.strictMono.injective (hasRankRaw_unique s2.1.rank s1.1.rank)
        obtain rfl := epsilon_jump.normal.strictMono.injective (hasRankRaw_unique s3.1.rank s2.1.rank)
        have o1 := hS _ _ _ _ a1 ho
        rw [denotesE_unique a2 o1] at b2
        rw [denotesE_unique a3 (hS _ _ _ _ o1 (hA k n))] at b3
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at v
        rw [ix_of (y:=d3+y1) (not_lt.mp fun l => v.1 (ord_lt l d b1)) (by rw [add_assoc]; exact lt_of v.2 d b2)]
        simpa only [add_assoc] using b3
  have ci : Computable fun q : CutAddr × ℕ × ℕ => isName q.1 := by
    have h : Computable fun i : CutAddr => isName i := by comp
    exact h.comp .fst
  obtain ⟨g,cg,hg⟩ := total_search cp ci (d:=fun q => q.1) .fst fun ⟨i,k,n⟩ e => by
    obtain ⟨x,d⟩ := isName_iff.mp e
    dsimp only [p]
    cases q : ord3 (i,z) == 0 with
    | true =>
      obtain ⟨N,hN⟩ := tR _ _ _ _ _ s0 (hA k n) (am_eps k n 0)
      obtain ⟨u,hu⟩ := hN N le_rfl
      exact ⟨N,by rw [cond_true,hu]; rfl⟩
    | false =>
      rcases ix_cases x with h|⟨c,h,l⟩
      · rw [ord_lt (lt_iff.mpr h.le) d hz] at q; cases q
      · obtain ⟨t,W,d1,s1,l1,r1⟩ := all c (l.trans_lt (low d))
        obtain ⟨y,rfl⟩ := exists_add_of_le l1
        have yl : y < ε_ d1 := (add_lt_add_iff_left d1).mp r1
        obtain ⟨j,dj⟩ := ex_name (((le_add_self.trans (isNormal_veblen 1).strictMono.le_apply).trans l).trans_lt (low d))
        have o1 := hS _ _ _ _ dj ho
        have l2 : y+1 < ε_ d1 := add_eps yl (one_lt_omega0.trans (omega0_lt_epsilon d1))
        obtain ⟨N1,h1⟩ := tR _ _ _ _ _ s1 dj yl
        obtain ⟨N2,h2⟩ := tR _ _ _ _ _ s1 o1 l2
        obtain ⟨N3,h3⟩ := tR _ _ _ _ _ s1 (hS _ _ _ _ o1 (hA k n)) (add_eps l2 (am_eps k n d1))
        obtain ⟨u1,e1⟩ := h1 (max N1 (max N2 N3)) (by omega)
        obtain ⟨u2,e2⟩ := h2 (max N1 (max N2 N3)) (by omega)
        obtain ⟨u3,e3⟩ := h3 (max N1 (max N2 N3)) (by omega)
        obtain ⟨_,_,p1,q1,_,b1⟩ := sR _ _ _ _ _ e1
        obtain ⟨_,_,p2,q2,_,b2⟩ := sR _ _ _ _ _ e2
        rw [epsilon_jump.normal.strictMono.injective (hasRankRaw_unique p1.1.rank s1.1.rank),denotesE_unique q1 dj] at b1
        rw [epsilon_jump.normal.strictMono.injective (hasRankRaw_unique p2.1.rank s1.1.rank),denotesE_unique q2 o1] at b2
        refine ⟨Encodable.encode (max N1 (max N2 N3),(t,W),j),?_⟩
        have a : ord3 (i,u1) ≠ 0 := fun k => absurd (lt_of k d b1) l.not_gt
        have b : ord3 (i,u2) = 0 := ord_lt (by rw [← add_assoc,← h]; exact ix_lt x) d b2
        have v : (!(ord3 (i,u1) == 0) && ord3 (i,u2) == 0) = true := by rw [beq_eq_false_iff_ne.mpr a,beq_iff_eq.mpr b]; rfl
        rw [cond_false,Encodable.encodek,Option.bind_some]
        dsimp only [G]
        rw [e1,Option.bind_some,e2,Option.bind_some,v,cond_true,e3]; rfl
  refine ⟨g,cg,fun i x k n _ d => ?_⟩
  obtain ⟨s,e⟩ := hg (i,k,n) (isName_iff.mpr ⟨x,d⟩)
  exact right i x k n s _ d e

/-- **What `JumpP` still needs beside `NamesC`**: starting tapes for the epsilon numbers in [φ(ω,φ(ω,0)), C). A hypothesis. -/
theorem jump_of_gap (h : NamesC) (gap : ∀ a, phiOmTop ≤ ε_ a → ε_ a < coreBound → Starts a) : JumpP :=
  jump_of_starts h fun a hi => by
    by_cases q : ε_ a < phiOmTop ∨ coreBound ≤ ε_ a
    · exact starts_known hi q
    · rw [not_or,not_lt,not_le] at q; exact gap a q.1 q.2
theorem ordE_of_gap (h : NamesC) (gap : ∀ a, phiOmTop ≤ ε_ a → ε_ a < coreBound → Starts a) : Names OutsideFour.OrdE :=
  ordE_iff.mpr ⟨h,jump_of_gap h gap⟩
/-- **One table settles all classes up to `OrdE`.** -/
theorem ordE_of_startTab (h : StartTab) : Names OutsideFour.OrdE :=
  ordE_of_gap (namesC_of_startTab h) fun a lo hi => by
    obtain ⟨B,_,ok,all⟩ := h
    obtain ⟨k,d,b,l,r⟩ := all a lo hi
    obtain ⟨_,n,_,p⟩ := ok k
    exact ⟨true,B k,d,⟨b,n,p⟩,l,r⟩

/-! ## With `NamesC`, a table is the same as the existence of the tapes -/

/-- With names for `OrdC`, all blocks W of epsilon rank with `F W` in the cone can be listed. -/
theorem list_program (h : NamesC) {F : Pat → Pat} (cF : Computable F) (pF : ∀ W, W <+: F W) {W₀ : Pat}
    (h0 : ∃ d n, Block W₀ (ε_ d) ∧ Reaches (family epsStep n) (stem ++ F W₀)) : ∃ B : ℕ → Pat, Computable B ∧
    (∀ k, ∃ d n, Block (B k) (ε_ d) ∧ Reaches (family epsStep n) (stem ++ F (B k))) ∧
    ∀ W d n, Block W (ε_ d) → Reaches (family epsStep n) (stem ++ F W) → ∃ k, B k = W := by
  obtain ⟨_,p,_,cp,_,hp⟩ := mul_pow_of_namesC h
  obtain ⟨w,hw⟩ := ex_name om_low
  let t : Pat × ℕ → Option Pat := fun q => (endpointE epsStep q.2 (stem ++ q.1)).bind fun m =>
    cond ((q.1.all formOK && (endpointE epsStep q.2 (stem ++ F q.1)).isSome) && ord3 (p (w,m),m) == 1) (some q.1) none
  have ct : Computable t := by
    have c1 : Computable fun q : Pat × ℕ => endpointE epsStep q.2 (stem ++ q.1) := by comp
    have c2 : Computable fun q : Pat × ℕ => (endpointE epsStep q.2 (stem ++ q.1)).isSome := by comp
    have c3 : Computable fun q : Pat => q.all formOK := by comp
    have c4 : Computable fun q : Pat × ℕ => (endpointE epsStep q.2 (stem ++ F q.1)).isSome := c2.comp ((cF.comp .fst).pair .snd)
    have cq : Computable fun m : CutAddr => ord3 (p (w,m),m) == 1 :=
      beq_comp (ord3_computable.comp ((cp.comp ((Computable.const w).pair .id)).pair .id)) 1
    have c5 : Computable fun q : (Pat × ℕ) × CutAddr => cond ((q.1.1.all formOK && (endpointE epsStep q.1.2 (stem ++ F q.1.1)).isSome) && ord3 (p (w,q.2),q.2) == 1) (some q.1.1) none :=
      Computable.cond (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (c3.comp (Computable.fst.comp .fst)) (c4.comp .fst)) (cq.comp .snd))
        (Computable.option_some.comp (Computable.fst.comp .fst)) (Computable.const none)
    exact Computable.option_bind c1 c5.to₂
  have right : ∀ W f V, t (W,f) = some V → V = W ∧ ∃ d n, Block W (ε_ d) ∧ Reaches (family epsStep n) (stem ++ F W) := by
    intro W f V e
    obtain ⟨m,hm,e⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at hm e
    cases q : (W.all formOK && (endpointE epsStep f (stem ++ F W)).isSome) && ord3 (p (w,m),m) == 1 with
    | false => rw [q] at e; cases e
    | true =>
      rw [q] at e
      simp only [Bool.and_eq_true,beq_iff_eq] at q
      obtain ⟨⟨q1,q2⟩,q3⟩ := q
      obtain ⟨_,rt,x,hx,dx⟩ := endpointE_sound epsilon_jump hm
      obtain ⟨d,rfl⟩ := eps_index (eq_of q3 (hp _ _ _ _ hw dx) dx)
      obtain ⟨m',hm'⟩ := Option.isSome_iff_exists.mp q2
      exact ⟨(Option.some.inj e).symm,d,m'.1,⟨links_iff.mp q1,rt,hx⟩,cwalk_reach (rootAt epsilon_jump _).1 (endpointE_sound epsilon_jump hm').1⟩
  refine ⟨fun k => (t ((Encodable.decode (α:=Pat) k.unpair.1).getD [],k.unpair.2)).getD W₀,?_,fun k => ?_,fun W d n b r => ?_⟩
  · have u : Computable Nat.unpair := Primrec.unpair.to_comp
    exact Computable.option_getD (ct.comp ((Computable.option_getD (Computable.decode.comp (Computable.fst.comp u)) (Computable.const [])).pair (Computable.snd.comp u))) (Computable.const W₀)
  · dsimp only
    cases e : t ((Encodable.decode (α:=Pat) k.unpair.1).getD [],k.unpair.2) with
    | none => exact h0
    | some V => obtain ⟨rfl,x⟩ := right _ _ _ e; exact x
  · obtain ⟨N1,h1⟩ := endpointE_halts epsilon_jump r
    obtain ⟨N2,h2⟩ := endpointE_halts epsilon_jump (pre_reach r (pF W))
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (h2 _ (le_max_right N1 N2))
    have dm := endpointE_rank epsilon_jump hm b.rank
    have q3 : ord3 (p (w,m),m) = 1 := by
      have := hp _ _ _ _ hw dm
      rw [omega0_opow_epsilon] at this
      exact eq_self this dm
    refine ⟨Nat.pair (Encodable.encode W) (max N1 N2),?_⟩
    have e : t (W,max N1 N2) = some W := by
      dsimp only [t]
      rw [hm,Option.bind_some,links_iff.mpr b.linked,h1 _ (le_max_left _ _),q3]; rfl
    simp only [Nat.unpair_pair,Encodable.encodek,Option.getD_some,e]

/-- `ordJ_of_table` with the smaller gap. The table is a hypothesis. -/
theorem ordJ_of_table_top (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a : O, phiOmTop ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : Names Entry.OrdJ := by
  obtain ⟨B,c,ok,all⟩ := h
  refine NOrdE.ordJ_of_table ⟨zipTab phiOmTopTab B,zipTab_comp phiOmTopTab_computable c,zipTab_ok phiOmTopTab_ok ok,fun a _ hi => ?_⟩
  rcases lt_or_ge (ε_ a) phiOmTop with l|l
  · obtain ⟨n,b⟩ := phiOmTopTab_all l; exact ⟨2*n,by rw [zipTab_left]; exact b⟩
  · obtain ⟨n,b⟩ := all a l hi; exact ⟨2*n+1,by rw [zipTab_right]; exact b⟩
/-- The table asked for by `namesC_of_phiOmTop_gap`. -/
def JumpTab : Prop := ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a : O, phiOmTop ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)
/-- **That table is `NamesC` and the bare existence of its blocks.** -/
theorem jumpTab_iff : JumpTab ↔ NamesC ∧ ∀ a : O, phiOmTop ≤ ε_ a → ε_ a < coreBound →
    ∃ U n, Block U (ε_ a) ∧ Reaches (family epsStep n) (stem ++ Product.advance U) := by
  constructor
  · intro h
    refine ⟨namesC_of_phiOmTop_gap h,fun a lo hi => ?_⟩
    obtain ⟨B,_,ok,all⟩ := h
    obtain ⟨k,b⟩ := all a lo hi
    obtain ⟨_,n,_,r⟩ := ok k
    exact ⟨B k,n,b,r⟩
  · rintro ⟨h,ex⟩
    have ca : Computable fun U : Pat => Product.advance U := by comp
    obtain ⟨B,cB,ok,all⟩ := list_program h ca (fun W => by rw [advance_step]; exact List.prefix_append ..) (zero_atom epsilon_jump)
    refine ⟨B,cB,ok,fun a lo hi => ?_⟩
    obtain ⟨U,n,b,r⟩ := ex a lo hi
    obtain ⟨k,e⟩ := all U a n b r
    exact ⟨k,by rw [e]; exact b⟩
/-- **The condition `StartTab` is `NamesC` and the bare existence of starting tapes.** -/
theorem startTab_iff : StartTab ↔ NamesC ∧ ∀ a : O, phiOmTop ≤ ε_ a → ε_ a < coreBound → ∃ W d, Start true W d ∧ d ≤ a ∧ a < d+ε_ d := by
  constructor
  · intro h
    refine ⟨namesC_of_startTab h,fun a lo hi => ?_⟩
    obtain ⟨B,_,ok,all⟩ := h
    obtain ⟨k,d,b,l,r⟩ := all a lo hi
    obtain ⟨_,n,_,p⟩ := ok k
    exact ⟨B k,d,⟨b,n,p⟩,l,r⟩
  · rintro ⟨h,ex⟩
    have ca : Computable fun W : Pat => W ++ segK 0 W (slot W) := by comp
    obtain ⟨W₀,d₀,b₀,_,_,p₀⟩ := JumpLow.spine_below (a:=0) (by
      have : ε_ (0:O) < ε_ phiOmTop := (fVeb_normal 0).strictMono (omega0_pos.trans (by simpa [phiOmTop,fVeb_fix_fVebOm] using omega0_lt_fVeb 0 (fVebOm phiOmega)))
      rwa [show ε_ phiOmTop = phiOmTop from fVebOm_eps_fix _] at this)
    obtain ⟨B,cB,ok,all⟩ := list_program h ca (fun W => List.prefix_append ..)
      ⟨d₀,0,b₀,reached_of_inplace epsilon_jump 0 (.trans (.pre (List.prefix_append ..) (.refl _)) p₀)⟩
    refine ⟨B,cB,ok,fun a lo hi => ?_⟩
    obtain ⟨W,d,⟨b,n,r⟩,l,q⟩ := ex a lo hi
    obtain ⟨k,e⟩ := all W d n b r
    exact ⟨k,d,by rw [e]; exact b,l,q⟩
/-- **The next epsilon number needs even less**: `NamesC` and, for the epsilon numbers in the gap, some block with its ε-jump in the cone. -/
theorem next_of_exists (h : NamesC) (ex : ∀ a : O, phiOmTop ≤ ε_ a → ε_ a < coreBound →
    ∃ U n, Block U (ε_ a) ∧ Reaches (family epsStep n) (stem ++ Product.advance U)) : NextP :=
  (ordJ_iff.mp (ordJ_of_table_top (jumpTab_iff.mpr ⟨h,ex⟩))).2

/-! ## The newer table in the statements on the next epsilon number -/

/-- `next_known` with the table `tabTrans`: the exceptions are only the x whose last epsilon number up to x is in [φ(ω,φ(ω,0)), C). -/
theorem next_known_top : ∃ g : CutAddr →. CutAddr, Partrec g ∧ (∀ i x j, Nm i x → j ∈ g i → Nm j (ε_ (ix x))) ∧
    ∀ i x a, Nm i x → ε_ a ≤ x → x < ε_ (a+1) → (ε_ a < phiOmTop ∨ coreBound ≤ ε_ a) → (g i).Dom := by
  obtain ⟨c,ok,all⟩ := tabTrans_spec
  obtain ⟨g,cg,s,t⟩ := next_table c ok
  refine ⟨g,cg,s,fun i x a d l r h => ?_⟩
  obtain ⟨n,b⟩ := all a (l.trans_lt (low d)) h
  exact t i x n a d b l r
end LogicUnity.CrossRepo.RoadCrossRoot.Jump
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.starts_known
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.jump_of_starts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.ordE_of_startTab
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.ordE_of_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.startTab_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.jumpTab_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.next_of_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.start_of_feed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.next_known_top
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Jump.ordJ_of_table_top

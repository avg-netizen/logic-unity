import LogicUnity.CrossRepo.RoadCrossRootPlainRun
import LogicUnity.CrossRepo.RoadCrossRootPlainArithProof
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteFast
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLt

/-! # Runs of a tape: proofs

`run_iff`: the plain runs are `stepsK` and `runK` of the library. `fast_iff`: the plain relation `Fast` is the iteration of `CNam.fast`. `runResults` proves all statements of
`RoadCrossRootPlainRun`. -/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRun

open PlainMain hiding isName_iff
open PlainMore PlainArith
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open Function (iterate_succ_apply iterate_succ_apply')
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
private abbrev LValid := RawBLPWellFormed.Valid
variable {P Q : Tape} {x y ρ : O} {t d k n m s r j L : ℕ} {u v : CNam}

/-! ## Runs -/

theorem rule_of (v : LValid P) {c : Raw.Case} : rule P = number c ↔ Raw.case P = c := ⟨fun h => rule_case v h,fun h => by rw [rule_eq v,h]⟩
/-- One step of the plain run is one step of the library. -/
theorem run_step (v : LValid P) (h : Run t d P k s r) : Raw.case P = .zero ∧ s = 0 ∧ r = k ∨
    ∃ Q k' s', Raw.case P ≠ .zero ∧ (∃ i, rawStep P i = some Q) ∧ rstep t d (P,k) = (Q,k') ∧ s = s'+1 ∧ Run t d Q k' s' r := by
  cases h with
  | stop h => exact .inl ⟨(rule_of v (c:=.zero)).mp h,rfl,rfl⟩
  | @quiet _ Q _ s _ h e w =>
    rw [call_eq v] at e
    refine .inr ⟨Q,_,s,?_,⟨0,e⟩,?_,rfl,w⟩ <;> rcases h with h|h
    · rw [(rule_of v (c:=.del)).mp h]; decide
    · rw [(rule_of v (c:=.M)).mp h]; decide
    · have c := (rule_of v (c:=.del)).mp h
      rw [rstep_del c]; simp [rawStep,c] at e; rw [e]
    · have c := (rule_of v (c:=.M)).mp h
      exact rstep_M c (by simpa [rawStep,c] using e) k
  | @down _ Q _ s _ h e w =>
    rw [call_eq v] at e
    have c := (rule_of v (c:=.successor)).mp h
    refine .inr ⟨Q,_,s,by rw [c]; decide,⟨0,e⟩,?_,rfl,w⟩
    rw [rstep_succ c]; simp [rawStep,c] at e; rw [e]
  | @limit _ Q _ s _ h e w =>
    rw [call_eq v] at e
    have c := (rule_of v (c:=.limit)).mp h
    exact .inr ⟨Q,_,s,by rw [c]; decide,⟨k,e⟩,rstep_lim c e,rfl,w⟩
theorem run_eq (r' : Ranked P) (v : LValid P) (h : Run t d P k s r) : s = stepsK t d P r' k ∧ r = runK t d P r' k := by
  induction s generalizing P k with
  | zero =>
    rcases run_step v h with ⟨c,_,e⟩|⟨_,_,_,_,_,_,e,_⟩
    · obtain ⟨a,b⟩ := run_zero (t:=t) (d:=d) r' c k
      exact ⟨a.symm,e.trans b.symm⟩
    · omega
  | succ s ih =>
    rcases run_step v h with ⟨_,e,_⟩|⟨Q,k',s',c,⟨i,e⟩,st,hs,w⟩
    · omega
    obtain rfl : s = s' := by omega
    obtain ⟨a,b⟩ := run_next r' (ranked_call r' e) c st
    obtain ⟨p,q⟩ := ih (ranked_call r' e) (RawBLPWellFormed.raw_call_valid v e) w
    exact ⟨by rw [a,← p],by rw [b,← q]⟩
theorem run_ex (r : HasRankRaw P x) (v : LValid P) : ∀ k, ∃ s e, Run t d P k s e := by
  have next {Q : Tape} {i : ℕ} (e : rawStep P i = some Q) : call P i = some Q := (call_eq v i).trans e
  have val {Q : Tape} {i : ℕ} (e : rawStep P i = some Q) : LValid Q := RawBLPWellFormed.raw_call_valid v e
  induction r with
  | zero c => exact fun k => ⟨0,k,.stop ((rule_of v (c:=.zero)).mpr c)⟩
  | @del P _ c _ ih =>
    intro k
    have e : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
    have w := RawBLPWellFormed.raw_call_valid v e
    obtain ⟨s,e',h⟩ := ih w (fun e => (call_eq w _).trans e) (fun e => RawBLPWellFormed.raw_call_valid w e) (k+t)
    exact ⟨_,_,.quiet (.inl ((rule_of v (c:=.del)).mpr c)) (next e) h⟩
  | @succ P _ c _ ih =>
    intro k
    have e : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
    have w := RawBLPWellFormed.raw_call_valid v e
    obtain ⟨s,e',h⟩ := ih w (fun e => (call_eq w _).trans e) (fun e => RawBLPWellFormed.raw_call_valid w e) (k+1)
    exact ⟨_,_,.down ((rule_of v (c:=.successor)).mpr c) (next e) h⟩
  | @trans P Q _ c m _ ih =>
    intro k
    have e : rawStep P 0 = some Q := by simp [rawStep,c,m]
    have w := RawBLPWellFormed.raw_call_valid v e
    obtain ⟨s,e',h⟩ := ih w (fun e => (call_eq w _).trans e) (fun e => RawBLPWellFormed.raw_call_valid w e) (k+t)
    exact ⟨_,_,.quiet (.inr ((rule_of v (c:=.M)).mpr c)) (next e) h⟩
  | @lim P f q c a _ ih =>
    intro k
    have e : rawStep P k = some (q k) := by simpa [rawStep,c] using a k
    have w := RawBLPWellFormed.raw_call_valid v e
    obtain ⟨s,e',h⟩ := ih k w (fun e => (call_eq w _).trans e) (fun e => RawBLPWellFormed.raw_call_valid w e) (k+d)
    exact ⟨_,_,.limit ((rule_of v (c:=.limit)).mpr c) (next e) h⟩
/-- **The plain run is the run of the library.** -/
theorem run_iff (r' : Ranked P) (v : LValid P) : Run t d P k s r ↔ s = stepsK t d P r' k ∧ r = runK t d P r' k := by
  refine ⟨run_eq r' v,fun ⟨a,b⟩ => ?_⟩
  obtain ⟨s',e,h⟩ := run_ex (t:=t) (d:=d) r'.choose_spec v k
  obtain ⟨p,q⟩ := run_eq r' v h
  rwa [a,b,← p,← q]

theorem runEnds : RunEnds := fun P x v p => by
  have w := valid_iff.mp v
  have q : Ranked P := ⟨x,(PlainMain.rank_iff w).mp p⟩
  refine ⟨fun t d k => ⟨_,_,(run_iff q w).mpr ⟨rfl,rfl⟩,fun s r h => (run_iff q w).mp h⟩,fun k s r h => ?_⟩
  obtain ⟨a,b⟩ := (run_iff q w).mp h
  rw [a,b]; exact run_full q k
/-- A tape of the chain with its name. -/
theorem chain_name (c : InChain P) (p : PlainRank P x) : ∃ u : CNam, u.ord = x ∧ (∃ m, RawLiteralReach.Reaches (family epsStep m) P) ∧ HasRankRaw P u.ord := by
  have r := (chain_rank c).mp p
  have w := inChain_iff.mp c
  obtain ⟨m,w'⟩ := w
  obtain ⟨u,rfl⟩ := CNam.name_of w' r
  exact ⟨u,rfl,⟨m,w'⟩,r⟩
theorem runHardy : RunHardy := fun P x n s r c p => by
  obtain ⟨u,rfl,w,q⟩ := chain_name c p
  have v := chain_valid c
  refine ⟨fun h => ?_,fun h a b ha hb => ?_⟩
  · rw [hardy_iff,((run_iff ⟨_,q⟩ v).mp h).2]; exact run_name w q n
  · rw [hardy_iff.mp ha,hardy_iff.mp hb,((run_iff ⟨_,q⟩ v).mp h).2]; exact run_name_between w q n
theorem stepsHardy : StepsHardy := fun P x n s r m c p h hm => by
  obtain ⟨u,rfl,w,q⟩ := chain_name c p
  obtain ⟨a,b⟩ := (run_iff ⟨_,q⟩ (chain_valid c)).mp h
  rw [hardy_iff.mp hm,b,run_full]; exact steps_name w q n
theorem stepsNotRank : StepsNotRank := by
  obtain ⟨a,b,r,s,h⟩ := full_not_rank
  have a := inChain_iff.mpr a
  have b := inChain_iff.mpr b
  refine ⟨_,_,b,a,(chain_rank b).mpr s,(chain_rank a).mpr r,fun n s₁ r₁ s₂ r₂ h₁ h₂ => ?_⟩
  have l := h n
  rw [run_full,run_full,← ((run_iff ⟨_,s⟩ (chain_valid b)).mp h₁).1,← ((run_iff ⟨_,r⟩ (chain_valid a)).mp h₂).1] at l
  omega

/-! ## Fast-growing functions -/

theorem fast_run (u : CNam) : ∀ j n, Fast u.ord j n ((fast u)^[j] n) := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro j
    induction j with
    | zero => exact fun n => .none n
    | succ j ihj =>
      intro n
      rw [iterate_succ_apply]
      cases k : u.kindC with
      | zero => obtain rfl := zero_iff.mp k; have := ihj (n+1); rw [fast_zero]; rw [ord_zero] at this ⊢; exact .zero this
      | succ =>
        obtain ⟨w,rfl⟩ := succ_iff.mp k
        have a := ih w (lt_succ.mpr le_rfl) (n+1) n
        have b := ihj (fast (w+1) n)
        rw [← fast_succ] at a
        rw [ord_add,ord_one] at b ⊢
        exact .succ a b
      | limit =>
        have a := ih _ (fs_lt (CNam.limit_iff.mp k).1 n) 1 n
        rw [iterate_succ_apply,Function.iterate_zero_apply,← fast_limit k] at a
        exact .limit ((u.kindC_spec _).mp k) (entry_fs u n) a (ihj _)
theorem fast_eq (h : Fast x j n m) : ∀ u : CNam, u.ord = x → m = (fast u)^[j] n := by
  induction h with
  | none n => exact fun u _ => rfl
  | @zero j n m _ ih =>
    intro u e
    obtain rfl : u = 0 := ord_inj (e.trans ord_zero.symm)
    rw [iterate_succ_apply,fast_zero]; exact ih _ e
  | @succ x j n a m _ _ ih₁ ih₂ =>
    intro u e
    obtain ⟨v,rfl⟩ := name_ord ((lt_add_one x).trans (e ▸ ord_low u))
    obtain rfl : u = v+1 := ord_inj (by rw [e,ord_add,ord_one])
    rw [iterate_succ_apply,fast_succ,← ih₁ v rfl]; exact ih₂ _ e
  | @limit x y j n a m l b _ _ ih₁ ih₂ =>
    intro u e
    subst e
    have := ih₁ _ (entry_iff.mp b).symm
    rw [iterate_succ_apply,fast_limit (kind_limit l)]
    rw [iterate_succ_apply,Function.iterate_zero_apply] at this
    rw [← this]; exact ih₂ _ rfl
/-- **The plain relation is the function of the library.** -/
theorem fast_iff : Fast u.ord 1 n m ↔ m = fast u n := ⟨fun h => fast_eq h u rfl,fun h => h ▸ fast_run u 1 n⟩

attribute [local irreducible] addCalls nextOf
/-- One step of the program: a stack of names with numbers of applications, and the present argument. -/
def gpick (q : (List (CutAddr × ℕ) × ℕ) × ((CutAddr × ℕ) × CutAddr)) : ℕ ⊕ (List (CutAddr × ℕ) × ℕ) :=
  match q.1.1 with
  | [] => .inl q.1.2
  | c::st => if c.2 = 0 then .inr (st,q.1.2) else if q.2.1.2 = 1 then .inr ((c.1,c.2-1)::st,q.1.2+1)
      else if q.2.1.2 = 3 then .inr ((q.2.2,q.1.2+1)::(c.1,c.2-1)::st,q.1.2) else .inr ((q.2.2,1)::(c.1,c.2-1)::st,q.1.2)
theorem gpick_computable : Computable gpick := by
  have h : Computable fun q : (List (CutAddr × ℕ) × ℕ) × ((CutAddr × ℕ) × CutAddr) => gpick q := by comp
  exact h
def topOf (q : List (CutAddr × ℕ) × ℕ) : CutAddr := (q.1.head?.getD ((0,[]),0)).1
theorem topOf_computable : Computable topOf := (Primrec.fst.comp (Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.fst) (Primrec.const _))).to_comp
def gstep (f : CutAddr → CutAddr × ℕ) (q : List (CutAddr × ℕ) × ℕ) : ℕ ⊕ (List (CutAddr × ℕ) × ℕ) := gpick (q,f (topOf q),nextOf (f (topOf q),q.2))
theorem gstep_computable {f : CutAddr → CutAddr × ℕ} (cf : Computable f) : Computable (gstep f) :=
  gpick_computable.comp (Computable.id.pair ((cf.comp topOf_computable).pair (nextOf_computable.comp ((cf.comp topOf_computable).pair .snd))))

theorem fastKnown : FastKnown := by
  refine ⟨fun x l n => ?_,fun x l n n' m m' h a b => ?_,?_⟩
  · obtain ⟨u,rfl⟩ := name_ord l
    exact ⟨_,fast_iff.mpr rfl,fun m h => fast_iff.mp h⟩
  · obtain ⟨u,rfl⟩ := name_ord l
    rw [fast_iff.mp a,fast_iff.mp b]; exact fast_strict u h
  · obtain ⟨f,cf,h⟩ := settle_program
    let F : List (CutAddr × ℕ) × ℕ →. ℕ := PFun.fix (fun q => Part.some (gstep f q))
    have go : ∀ {q q' : List (CutAddr × ℕ) × ℕ} {e : ℕ}, gstep f q = .inr q' → e ∈ F q' → e ∈ F q := fun g h =>
      PFun.mem_fix_iff.mpr (.inr ⟨_,Part.mem_some_iff.mpr g.symm,h⟩)
    have run : ∀ x j n m, Fast x j n m → ∀ i, denotesE epsStep i x → ∀ st e, e ∈ F (st,m) → e ∈ F ((i,j)::st,n) := by
      intro x j n m hd
      induction hd with
      | none n => intro i _ st e h; exact go (by simp [gstep,gpick]) h
      | @zero j n m _ ih =>
        intro i dn st e h'
        obtain ⟨Q,s⟩ := h i _ dn
        rcases s.next (n:=n) with ⟨r,_⟩|⟨_,y,e,_⟩|⟨_,l,_⟩
        · exact go (by simp [gstep,gpick,topOf,r]) (ih i dn st e h')
        · exact absurd e.symm (Order.succ_ne_bot y)
        · exact absurd rfl (limit_ne l)
      | @succ x j n a m _ _ ih₁ ih₂ =>
        intro i dn st e h'
        obtain ⟨Q,s⟩ := h i _ dn
        rcases s.next (n:=n) with ⟨_,e⟩|⟨r,y,e,d'⟩|⟨_,l,_⟩
        · exact absurd e (Order.succ_ne_bot x)
        · obtain rfl : x = y := Order.succ_injective e
          exact go (by simp [gstep,gpick,topOf,r]; exact congrArg (fun c => nextOf (((f i).1,c),n)) r) (ih₁ _ d' _ _ (ih₂ i dn st _ h'))
        · exact (succ_ne_limit l).elim
      | @limit x y j n a m l b _ _ ih₁ ih₂ =>
        intro i dn st e h'
        obtain ⟨Q,s⟩ := h i _ dn
        rcases s.next (n:=n) with ⟨_,e⟩|⟨_,z,e,_⟩|⟨r,_,z,b',d'⟩
        · exact absurd e (limit_ne l)
        · rw [e] at l; exact (succ_ne_limit l).elim
        · obtain ⟨u,rfl⟩ := name_ord (name_low (ofAddr i) ((isName_of i).mpr dn))
          obtain rfl := (entry_iff.mp b).trans (entry_iff.mp b').symm
          exact go (by simp [gstep,gpick,topOf,r]; exact congrArg (fun c => nextOf (((f i).1,c),n)) r) (ih₁ _ d' _ _ (ih₂ i dn st _ h'))
    refine ⟨fun q => F ([(toAddr q.1,1)],q.2),?_,fun i n x d => ?_⟩
    · exact (Partrec.fix (gstep_computable cf).partrec).comp ((Computable.list_cons.comp ((toAddr_computable.comp .fst).pair (.const 1)) (.const [])).pair .snd)
    · obtain ⟨u,rfl⟩ := name_ord (name_low i d)
      refine ⟨_,run _ _ _ _ (fast_run u 1 n) _ ((PlainMain.isName_iff i).mp d) [] _ ?_,fast_run u 1 n⟩
      exact PFun.mem_fix_iff.mpr (.inl (Part.mem_some_iff.mpr rfl))

theorem fastRows : FastRows := by
  constructor
  · intro n b one
    rw [← fast_sharp one b]
    constructor
    · intro H u v l k
      obtain ⟨P,h⟩ := least_ex v
      exact H _ (ord_low u) _ (lt_ord.mp l) P _ _ h (by rw [least_rows h]; exact k) (fast_iff.mpr rfl) (fast_iff.mpr rfl)
    · intro H x l y ly P m m' h k a b
      obtain ⟨u,rfl⟩ := name_ord l
      obtain ⟨v,rfl⟩ := name_ord (ly.trans l)
      rw [fast_iff.mp a,fast_iff.mp b]
      exact H u v (lt_ord.mpr ly) (by rw [← least_rows h]; exact k)
  · intro x l
    obtain ⟨u,rfl⟩ := name_ord l
    exact fast_iff.mpr (fast_at_zero u).symm
theorem fastMathlib : FastMathlib := fun o N n m h => by
  have e := ord_ofN N
  rw [← e] at h
  obtain rfl := fast_iff.mp h
  have lt : (ofN o).ord < ε₀ := by rw [e]; exact note_lt ⟨o,N⟩
  constructor
  · have := mathlib_le_fast lt n; rwa [e,fN_repr N] at this
  · intro inf
    have := (fast_between lt (by rw [e]; exact inf) n).2.2; rwa [e,fN_repr N] at this
theorem runFast : RunFast := fun P x k s r g c p inf h hg => by
  obtain ⟨u,rfl,⟨m,w⟩,q⟩ := chain_name c p
  rw [fast_iff.mp hg,((run_iff ⟨_,q⟩ (chain_valid c)).mp h).2]
  exact (run_chain_name w q (by rw [le_ord,ord_mulW,ord_one,one_mul]; exact inf) k).2

/-! ## The longest run -/

theorem few_iff : Few ρ L P x ↔ InRows ρ L P x :=
  ⟨fun ⟨c,p,l,n⟩ => ⟨inChain_iff.mp c,(chain_rank c).mp p,l,n⟩,fun ⟨c,p,l,n⟩ => ⟨inChain_iff.mpr c,(chain_rank (inChain_iff.mpr c)).mpr p,l,n⟩⟩
theorem few_valid (h : InRows ρ L P x) : LValid P := chain_valid (inChain_iff.mpr h.1)
theorem longest_great (z : 0 < ρ) (hL : 2 ≤ L) : IsGreatest {r | ∃ P x s, Few ρ L P x ∧ Run t d P k s r} (longest t d ρ L k) := by
  obtain ⟨⟨P,x,h,e⟩,g⟩ := longest_max (ρ:=ρ) z hL t d k
  refine ⟨⟨P,x,_,few_iff.mpr h,(run_iff ⟨x,h.2.1⟩ (few_valid h)).mpr ⟨rfl,e⟩⟩,?_⟩
  rintro r ⟨P,x,s,h,w⟩
  have h := few_iff.mp h
  rw [((run_iff ⟨x,h.2.1⟩ (few_valid h)).mp w).2]
  exact g P x h
theorem longestRun : LongestRun := fun ρ M L k hL ⟨⟨P,h⟩,g⟩ => by
  have h := few_iff.mp h
  obtain ⟨u,rfl,_⟩ := chain_name (inChain_iff.mpr h.1) ((chain_rank (inChain_iff.mpr h.1)).mpr h.2.1)
  have T : TopRows ρ L u := ⟨⟨P,h⟩,fun Q x w => g ⟨Q,few_iff.mpr w⟩⟩
  have z : 0 < ρ := (zero_le (a:=u.ord)).trans_lt h.2.2.1
  constructor
  · intro l m hm
    rw [hardy_iff.mp hm,← (longest_norm T hL l).1]
    exact longest_great z hL
  · intro inf
    obtain ⟨a,b⟩ := longest_all T hL inf k
    exact ⟨_,longest_great z hL,fun m hm => by rw [hardy_iff.mp hm]; exact a,fun m hm => by rw [fast_iff.mp hm]; exact b⟩
theorem tower_tt : ∀ n : ℕ, PlainArith.tower n 1 = tt (n+1)
  | 0 => by rw [PlainArith.tower,tt,tt,opow_zero]
  | n+1 => by rw [PlainArith.tower,tower_tt n]; rfl
theorem longestTower : LongestTower := fun n => by
  rw [tower_tt]
  obtain ⟨M,hM⟩ : ∃ M : CNam, M.ord = tt (n+1) := name_of (towerT_cone 0 n) (towerT_rank n)
  obtain ⟨⟨P,h⟩,g⟩ := top_eps0 n hM
  rw [← hM]
  exact ⟨⟨P,few_iff.mpr h⟩,fun x ⟨Q,w⟩ => g Q x (few_iff.mp w)⟩

/-- **All statements of `RoadCrossRootPlainRun` hold.** -/
theorem runResults : RunResults := ⟨runEnds,⟨runHardy,stepsHardy,stepsNotRank⟩,⟨fastKnown,fastRows,fastMathlib,runFast⟩,longestRun,longestTower⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRun

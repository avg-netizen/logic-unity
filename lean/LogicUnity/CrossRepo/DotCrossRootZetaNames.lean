import LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootZetaNames
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose
open DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile DotCrossRootGapEmit
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem zeta_exp : (ω:O)^zeta=zeta := by rw [←zeta_fixed,omega0_opow_epsilon]

theorem zeta_add {a b : O} (p : a<zeta) (q : b<zeta) : a+b<zeta := by
  have h := isPrincipal_add_omega0_opow zeta
  rw [zeta_exp] at h
  exact h p q

theorem zeta_mul {a b : O} (p : a<zeta) (q : b<zeta) : a*b<zeta := by
  have h := isPrincipal_mul_omega0_opow_opow zeta
  rw [zeta_exp,zeta_exp] at h
  exact h p q

theorem zeta_pow {a : O} (p : a<zeta) : (ω:O)^a<zeta :=
  ((isNormal_opow one_lt_omega0).strictMono p).trans_eq zeta_exp

theorem zeta_eps {a : O} (p : a<zeta) : ε_ a<zeta :=
  (base_step.normal.strictMono p).trans_eq zeta_fixed

def zetaAddr : CutAddr := (zetaName 100).get (by decide)

theorem zetaAddr_sound : denotesE epsStep zetaAddr zeta :=
  zetaName_sound (Option.some_get (by decide)).symm

def good (i : CutAddr) : Bool :=
  (cwalk (family epsStep i.1) i.2).isSome && ltE epsStep i zetaAddr

theorem good_iff (i : CutAddr) : good i=true ↔ ∃ x,denotesE epsStep i x ∧ x<zeta := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨Q,e⟩ := Option.isSome_iff_exists.mp p
    obtain ⟨x,r⟩ := ((rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 e)).ranked
    have d : denotesE epsStep i x := ⟨Q,e,r⟩
    exact ⟨x,d,(comparisonE epsilon_jump d zetaAddr_sound).mp q⟩
  · rintro ⟨x,d,l⟩
    obtain ⟨Q,e,r⟩ := d
    exact Bool.and_eq_true_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨Q,e⟩,
      (comparisonE epsilon_jump (show denotesE epsStep i x from ⟨Q,e,r⟩) zetaAddr_sound).mpr l⟩

abbrev GN := {i : CutAddr // good i=true}

noncomputable def rank (i : GN) : O := Classical.choose ((good_iff i.1).mp i.2)

theorem rank_spec (i : GN) : denotesE epsStep i.1 (rank i) ∧ rank i<zeta :=
  Classical.choose_spec ((good_iff i.1).mp i.2)

theorem rank_eq {i : GN} {x : O} (d : denotesE epsStep i.1 x) : rank i=x :=
  denotesE_unique (rank_spec i).1 d

def ofAddr (i : CutAddr) (h : ∃ x,denotesE epsStep i x ∧ x<zeta) : GN :=
  ⟨i,(good_iff i).mpr h⟩

theorem ofAddr_rank {i : CutAddr} {x : O} (d : denotesE epsStep i x) (l : x<zeta) :
    rank (ofAddr i ⟨x,d,l⟩)=x := rank_eq d

def ltG (i j : GN) : Bool := ltE epsStep i.1 j.1

theorem ltG_spec (i j : GN) : ltG i j=true ↔ rank i<rank j :=
  comparisonE epsilon_jump (rank_spec i).1 (rank_spec j).1

/-- Totalize an eventually returning verified program; proof of
termination is erased, the executable search is over the fuel. -/
def finish {α : Type} (p : ℕ→Option α) (h : ∃ n,(p n).isSome=true) : α :=
  (p (Nat.find h)).get (Nat.find_spec h)

theorem finish_spec {α : Type} (p : ℕ→Option α) (h : ∃ n,(p n).isSome=true) :
    ∃ n,p n=some (finish p h) := ⟨Nat.find h,(Option.some_get (Nat.find_spec h)).symm⟩

theorem eps_exists (i : GN) : ∃ n,(epsilonZeta n i.1).isSome=true := by
  obtain ⟨j,⟨N,h⟩,d⟩ := epsilonZeta_total (rank_spec i).1 (rank_spec i).2
  have e : epsilonZeta N i.1 = some j := h N le_rfl
  exact ⟨N,by rw [e];rfl⟩

def epsG (i : GN) : GN :=
  let j := finish (fun n=>epsilonZeta n i.1) (eps_exists i)
  ofAddr j (by
    obtain ⟨n,h⟩ := finish_spec (fun n=>epsilonZeta n i.1) (eps_exists i)
    exact ⟨_,epsilonZeta_sound (rank_spec i).1 h,zeta_eps (rank_spec i).2⟩)

theorem epsG_rank (i : GN) : rank (epsG i)=ε_ (rank i) := by
  obtain ⟨n,h⟩ := finish_spec (fun n=>epsilonZeta n i.1) (eps_exists i)
  exact rank_eq (epsilonZeta_sound (rank_spec i).1 h)

theorem add_exists (i j : GN) : ∃ n,(addR epsStep n i.1 j.1).isSome=true := by
  obtain ⟨k,⟨N,h⟩,d⟩ := addR_settles epsilon_jump (rank_spec i).1 (rank_spec j).1
  have e : addR epsStep N i.1 j.1 = some k := h N le_rfl
  exact ⟨N,by rw [e];rfl⟩

def addG (i j : GN) : GN :=
  let k := finish (fun n=>addR epsStep n i.1 j.1) (add_exists i j)
  ofAddr k (by
    obtain ⟨n,h⟩ := finish_spec (fun n=>addR epsStep n i.1 j.1) (add_exists i j)
    exact ⟨_,addR_sound epsilon_jump (rank_spec i).1 (rank_spec j).1 h,
      zeta_add (rank_spec i).2 (rank_spec j).2⟩)

theorem addG_rank (i j : GN) : rank (addG i j)=rank i+rank j := by
  obtain ⟨n,h⟩ := finish_spec (fun n=>addR epsStep n i.1 j.1) (add_exists i j)
  exact rank_eq (addR_sound epsilon_jump (rank_spec i).1 (rank_spec j).1 h)

theorem cut_exists (lt : CutAddr→Bool) (h : ∃ x,x<zeta ∧ Cut epsStep x lt) :
    ∃ n,(nameOfCut epsStep lt n).isSome=true := by
  obtain ⟨x,l,c⟩ := h
  obtain ⟨i,⟨N,e⟩,d⟩ := nameOfCut_settles epsilon_jump c
    (l.trans (denotesE_lt epsilon_jump zetaAddr_sound))
  exact ⟨N,by rw [e N le_rfl];rfl⟩

def cutG (lt : CutAddr→Bool) (h : ∃ x,x<zeta ∧ Cut epsStep x lt) : GN :=
  let i := finish (nameOfCut epsStep lt) (cut_exists lt h)
  ofAddr i (by
    have h0 := h
    obtain ⟨x,l,c⟩ := h0
    obtain ⟨n,e⟩ := finish_spec (nameOfCut epsStep lt) (cut_exists lt h)
    exact ⟨x,nameOfCut_sound epsilon_jump c e,l⟩)

theorem cutG_rank (lt : CutAddr→Bool) (h : ∃ x,x<zeta ∧ Cut epsStep x lt)
    {x : O} (c : Cut epsStep x lt) : rank (cutG lt h)=x := by
  obtain ⟨n,e⟩ := finish_spec (nameOfCut epsStep lt) (cut_exists lt h)
  exact rank_eq (nameOfCut_sound epsilon_jump c e)

theorem not_good_above {i : CutAddr} {x : O} (d : denotesE epsStep i x)
    (h : ¬good i=true) : zeta≤x :=
  le_of_not_gt fun l=>h ((good_iff i).mpr ⟨x,d,l⟩)

/-- Invert ordinal left addition by a cut on accepted names. -/
def subOracle (a b : GN) (i : CutAddr) : Bool :=
  if h : good i=true then ltG b (addG a ⟨i,h⟩) else true

theorem subOracle_cut (a b : GN) (l : rank a≤rank b) :
    Cut epsStep (rank b-rank a) (subOracle a b) := by
  intro i x d
  unfold subOracle
  split
  next h =>
    rw [ltG_spec,addG_rank,rank_eq (i:=⟨i,h⟩) d]
    conv_lhs => rw [←Ordinal.add_sub_cancel_of_le l]
    exact (isNormal_add_right (rank a)).strictMono.lt_iff_lt
  next no =>
    simp only [true_iff]
    exact (show rank b-rank a≤rank b from Ordinal.sub_le_self _ _).trans_lt
      ((rank_spec b).2.trans_le (not_good_above d no))

def subG (a b : GN) (h : rank a≤rank b) : GN :=
  cutG (subOracle a b) ⟨_, (show rank b-rank a≤rank b from Ordinal.sub_le_self _ _).trans_lt (rank_spec b).2,
    subOracle_cut a b h⟩

theorem subG_rank (a b : GN) (h : rank a≤rank b) :
    rank (subG a b h)=rank b-rank a := cutG_rank _ _ (subOracle_cut a b h)

theorem epsilon_index_exists (x : O) (h : ε₀≤x) (l : x<zeta) :
    ∃ a,ε_ a≤x ∧ x<ε_ (a+1) := by
  obtain ⟨n,z⟩ := stage_exists l
  exact index_interval h z.2

def floorOracle (x : GN) (i : CutAddr) : Bool :=
  if h : good i=true then ltG x (epsG ⟨i,h⟩) else true

theorem floorOracle_cut (x : GN) {a : O} (lo : ε_ a≤rank x) (hi : rank x<ε_ (a+1)) :
    Cut epsStep a (floorOracle x) := by
  intro i c d
  unfold floorOracle
  split
  next h =>
    rw [ltG_spec,epsG_rank,rank_eq (i:=⟨i,h⟩) d]
    constructor
    · intro t
      exact base_step.normal.strictMono.lt_iff_lt.mp (lo.trans_lt t)
    · intro t
      exact hi.trans_le (base_step.normal.monotone (Order.add_one_le_iff.mpr t))
  next no =>
    simp only [true_iff]
    exact ((base_step.normal.strictMono.le_apply.trans lo).trans_lt (rank_spec x).2).trans_le
      (not_good_above d no)

def floorG (x : GN) (h : ε₀≤rank x) : GN :=
  cutG (floorOracle x) (by
    obtain ⟨a,lo,hi⟩ := epsilon_index_exists _ h (rank_spec x).2
    exact ⟨a,(base_step.normal.strictMono.le_apply.trans lo).trans_lt (rank_spec x).2,
      floorOracle_cut x lo hi⟩)

theorem floorG_spec (x : GN) (h : ε₀≤rank x) :
    ε_ (rank (floorG x h))≤rank x ∧ rank x<ε_ (rank (floorG x h)+1) := by
  obtain ⟨a,lo,hi⟩ := epsilon_index_exists _ h (rank_spec x).2
  have e := cutG_rank (floorOracle x) (by
    obtain ⟨a,lo,hi⟩ := epsilon_index_exists _ h (rank_spec x).2
    exact ⟨a,(base_step.normal.strictMono.le_apply.trans lo).trans_lt (rank_spec x).2,
      floorOracle_cut x lo hi⟩) (floorOracle_cut x lo hi)
  change rank (floorG x h)=a at e
  rw [e]
  exact ⟨lo,hi⟩

theorem endpoint_exists (U : Pat) (h : ∃ x,Block U x ∧ InPlace factorRows U ∧ x<zeta) :
    ∃ n,(endpointE epsStep n (stem++U)).isSome=true := by
  obtain ⟨x,b,p,l⟩ := h
  have d : InPlace (ceilingRows epsStep 0) U := .pre (List.prefix_append ..) p
  obtain ⟨N,e⟩ := endpointE_halts epsilon_jump (d.reaches (ceiling_block (support epsilon_jump 0)))
  exact ⟨N,e N le_rfl⟩

def endpointG (U : Pat) (h : ∃ x,Block U x ∧ InPlace factorRows U ∧ x<zeta) : GN :=
  let i := finish (fun n=>endpointE epsStep n (stem++U)) (endpoint_exists U h)
  ofAddr i (by
    obtain ⟨x,b,p,l⟩ := h
    obtain ⟨n,e⟩ := finish_spec (fun n=>endpointE epsStep n (stem++U)) (endpoint_exists U ⟨x,b,p,l⟩)
    exact ⟨x,endpointE_rank epsilon_jump e b.rank,l⟩)

theorem endpointG_rank (U : Pat) (h : ∃ x,Block U x ∧ InPlace factorRows U ∧ x<zeta)
    {x : O} (b : Block U x) : rank (endpointG U h)=x := by
  obtain ⟨n,e⟩ := finish_spec (fun n=>endpointE epsStep n (stem++U)) (endpoint_exists U h)
  exact rank_eq (endpointE_rank epsilon_jump e b.rank)

def zeroAddr : CutAddr := (endpointE epsStep 100 base).get (by decide)

theorem zeroAddr_sound : denotesE epsStep zeroAddr 0 :=
  endpointE_rank epsilon_jump (Option.some_get (by decide)).symm (.zero rfl)

def zeroG : GN := ofAddr zeroAddr ⟨0,zeroAddr_sound,(epsilon_pos 0).trans_le
  ((base_step.normal.monotone zero_le).trans_eq zeta_fixed)⟩

theorem zeroG_rank : rank zeroG=0 := rank_eq zeroAddr_sound

def firstEpsG : GN :=
  endpointG rootZero ⟨_,rootZero_block,DotCrossRootGapEmit.zero_place,(a_lt_zeta 1)⟩

theorem firstEpsG_rank : rank firstEpsG=ε₀ := endpointG_rank _ _ rootZero_block

theorem digits_exists (i : GN) : ∃ n,(digitsOf epsStep (i.1.1+1) n i.1).isSome=true := by
  obtain ⟨N,r,h⟩ := digitsOf_halts epsilon_jump (rank_spec i).1
    (below_root epsilon_jump (rank_spec i).1 (Nat.lt_succ_self _))
  exact ⟨N,by rw [h N le_rfl];rfl⟩

def digitsG (i : GN) : Digits :=
  (finish (fun n=>digitsOf epsStep (i.1.1+1) n i.1) (digits_exists i)).1

theorem digitsG_spec (i : GN) :
    Fits (ceilingRows epsStep (i.1.1+1)) (digitsG i) (rank i) ∧ NonemptyDigits (digitsG i) := by
  obtain ⟨n,h⟩ := finish_spec (fun n=>digitsOf epsStep (i.1.1+1) n i.1) (digits_exists i)
  have f := digitsOf_sound epsilon_jump (rank_spec i).1
    (below_root epsilon_jump (rank_spec i).1 (Nat.lt_succ_self _)) h
  exact ⟨f.fits,f.pos⟩

theorem stageG_exists (i : GN) : ∃ n,(pickStage n i.1).isSome=true := by
  obtain ⟨k,⟨N,h⟩,d⟩ := pickStage_settles (rank_spec i).1 (rank_spec i).2
  have e : pickStage N i.1 = some k := h N le_rfl
  exact ⟨N,by rw [e];rfl⟩

def stageG (i : GN) : ℕ := finish (fun n=>pickStage n i.1) (stageG_exists i)

theorem stageG_spec (i : GN) : Stage (stageG i) (rank i) := by
  obtain ⟨n,h⟩ := finish_spec (fun n=>pickStage n i.1) (stageG_exists i)
  exact pickStage_sound (rank_spec i).1 h

structure SpareBlock (a : O) where
  tape : Pat
  block : Block tape a
  spare : InPlace factorRows (Product.advance tape)

def epsBlockG (i : GN) : SpareBlock (ε_ (rank i)) where
  tape := emitAt (stageG i) (digitsG i)
  block := (emitAt_spec (ceiling_block (support epsilon_jump (i.1.1+1)))
    (.pre (List.prefix_append ..) (.refl _)) (digitsG_spec i).1 (digitsG_spec i).2 (stageG_spec i)).1
  spare := by
    have hR := ceiling_block (support epsilon_jump (i.1.1+1))
    have fr : InPlace (ceilingRows epsStep (i.1.1+1)) factorRows := .pre (List.prefix_append ..) (.refl _)
    obtain ⟨y,p,yp,e⟩ := obtain_digits hR fr (digitsG_spec i).1 (digitsG_spec i).2 (stageG_spec i)
    have h := lib_rank (stageG i)
    have yl : y<ε_ (a (stageG i)) := (show y≤rank i from e ▸ le_add_self).trans_lt (stageG_spec i).2
    have yl' : (ω:O)*y<ε_ (a (stageG i)) := by
      have m := isPrincipal_mul_omega0_opow_opow (ε_ (a (stageG i)))
      rw [omega0_opow_epsilon,omega0_opow_epsilon] at m
      exact m (omega0_lt_epsilon _) yl
    have wf := weightFits hR fr p (.refl _) yp h (fr.trans (lib_place (stageG i))) yl'
    have l : 0<(lib (stageG i)).length := by simp [lib,Product.sequence,atomRows]
    exact (lib_absorbed (stageG i)).trans (wf.advance h l h l).2

#print axioms endpointG_rank
#print axioms digitsG_spec
#print axioms epsBlockG
#print axioms epsG_rank
#print axioms addG_rank
#print axioms subG_rank
#print axioms floorG_spec
end LogicUnity.CrossRepo.DotCrossRootZetaNames

namespace LogicUnity.CrossRepo.DotCrossRootZetaPower
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk
open DotCrossRootZetaNames DotCrossRootIterEpsLibrary
open BOGainMultiplication (stub)
open scoped Ordinal
private abbrev O := Ordinal.{0}

structure PowerBlock (i : GN) where
  tape : Pat
  block : Block tape ((ω:O)^rank i)
  place : InPlace factorRows (initial tape)

def PowerBlock.addr {i : GN} (p : PowerBlock i) : GN :=
  endpointG p.tape ⟨_,p.block,p.place.forget,zeta_pow (rank_spec i).2⟩

theorem PowerBlock.addr_rank {i : GN} (p : PowerBlock i) : rank p.addr=ω^rank i :=
  endpointG_rank _ _ p.block

def PowerRec (i : GN) := ∀ j : GN,rank j<rank i→PowerBlock j

theorem atom_spare : InPlace factorRows (Product.advance atomRows) := by
  have u : Upper (BOGainLimit.rooted 6) :=
    ⟨by simp [RawFrozenSuffixCopy.High,BOGainLimit.rooted],by decide⟩
  have m : M (stem++(Calc.ready atomRows++[BOGainLimit.rooted 6])) =
      some (stem++Product.advance atomRows) := by decide
  have p : Calc.ready atomRows++[BOGainLimit.rooted 6] <+: factorRows :=
    ⟨[([5,6,7,8],1),nodeRow 6 8],rfl⟩
  exact .pre p (.upper u m (.refl _))

structure BaseZ (e : GN) where
  name : GN
  tape : Pat
  block : Block tape (ω^((ω:O)^rank name))
  spare : InPlace factorRows (Product.advance tape)
  low : rank name≤rank e
  zone : ∃ cap : O, (ω:O)^cap=cap ∧ cap<zeta ∧ rank e<cap ∧
    ∀ x:O, rank name<x → (ω:O)^x=x → cap≤x

noncomputable def BaseZ.cap {e : GN} (B : BaseZ e) : O := Classical.choose B.zone

theorem BaseZ.cap_eps {e : GN} (B : BaseZ e) : (ω:O)^B.cap=B.cap := (Classical.choose_spec B.zone).1
theorem BaseZ.cap_le {e : GN} (B : BaseZ e) : B.cap<zeta := (Classical.choose_spec B.zone).2.1
theorem BaseZ.high {e : GN} (B : BaseZ e) : rank e<B.cap := (Classical.choose_spec B.zone).2.2.1
theorem BaseZ.least {e : GN} (B : BaseZ e) :
    ∀ x:O, rank B.name<x → (ω:O)^x=x → B.cap≤x := (Classical.choose_spec B.zone).2.2.2

theorem zeta_limit : Order.IsSuccLimit zeta := eps_limit zeta_exp

theorem eps_next_lt_zeta {a : O} (l : a<zeta) : ε_ (a+1)<zeta :=
  zeta_eps (zeta_limit.succ_lt l)

/-- The largest epsilon atom in the zone of e, or the omega base
when e is below epsilon zero. -/
def baseOf (e : GN) : BaseZ e :=
  if h : ltG e firstEpsG=true then
    { name := zeroG, tape := atomRows
      block := by rw [zeroG_rank,opow_zero,opow_one];exact atom_block
      spare := atom_spare
      low := by rw [zeroG_rank];exact zero_le
      zone := by
        have p := (ltG_spec e firstEpsG).mp h
        rw [firstEpsG_rank] at p
        exact ⟨ε₀,omega0_opow_epsilon 0,a_lt_zeta 1,p,
          fun x _ r=>epsilon_zero_le_of_omega0_opow_le r.le⟩ }
  else
    let lo : ε₀≤rank e := by
      rw [←firstEpsG_rank]
      exact le_of_not_gt fun p=>h ((ltG_spec _ _).mpr p)
    let f := floorG e lo
    let a := epsG f
    let b := epsBlockG f
    { name := a, tape := b.tape
      block := by rw [epsG_rank,omega0_opow_epsilon,omega0_opow_epsilon];exact b.block
      spare := b.spare
      low := by rw [epsG_rank];exact (floorG_spec e lo).1
      zone := by
        refine ⟨ε_ (rank f+1),omega0_opow_epsilon _,eps_next_lt_zeta (rank_spec f).2,(floorG_spec e lo).2,?_⟩
        intro x p q
        rw [epsG_rank] at p
        by_contra! l
        exact p.not_ge (fixed_before_next l q) }

noncomputable def eSeq (b : O) : ℕ→O
  | 0 => b
  | n+1 => eSeq b n + ω^(eSeq b n)

theorem eSeq_strict (b : O) : StrictMono (eSeq b) :=
  strictMono_nat_of_lt_succ fun n => lt_add_of_pos_right _ (opow_pos _ omega0_pos)

theorem eSeq_cap {e : GN} (B : BaseZ e) : ∀ n,eSeq (rank B.name) n<B.cap
  | 0 => B.low.trans_lt B.high
  | n+1 => by
    have p := eSeq_cap B n
    have w := isPrincipal_add_omega0_opow B.cap
    rw [B.cap_eps] at w
    exact w p (((isNormal_opow one_lt_omega0).strictMono p).trans_eq B.cap_eps)

theorem eSeq_sup {e : GN} (B : BaseZ e) : (⨆ n,eSeq (rank B.name) n)=B.cap := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun n=>(eSeq_cap B n).le
  · have fp : (ω:O)^(⨆ n,eSeq (rank B.name) n)=⨆ n,eSeq (rank B.name) n := by
      apply le_antisymm _ (right_le_opow _ one_lt_omega0)
      rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
      exact Ordinal.iSup_le fun n=>(show (ω:O)^eSeq (rank B.name) n≤eSeq (rank B.name) (n+1) from le_add_self).trans (Ordinal.le_iSup _ (n+1))
    exact B.least _ ((eSeq_strict _ (Nat.zero_lt_succ 0)).trans_le (Ordinal.le_iSup _ 1)) fp

def tower (U : Pat) (n : ℕ) : Pat := diagonalRun U n

theorem base_pos {e : GN} (B : BaseZ e) : 0<B.tape.length := by
  by_contra! n
  have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero n)
  have x := B.block.rank
  rw [eq] at x
  have eq' := hasRankRaw_unique x unit.rank
  have p : (1:O)<ω^(ω^rank B.name) :=
    one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos _ omega0_pos).ne'⟩
  exact p.ne' eq'

theorem tower_pos {e : GN} (B : BaseZ e) (n : ℕ) : 0<(tower B.tape n).length := by
  have := base_pos B
  simp [tower,diagonalRun,Product.sequence]
  omega

theorem tower_rank {e : GN} (B : BaseZ e) : ∀ n, Block (tower B.tape n) (ω^((ω:O)^eSeq (rank B.name) n))
  | 0 => by rw [tower,diagonalRun,sequence_zero];exact B.block
  | n+1 => by
    rw [tower,diagonalRun_step (base_pos B),eSeq]
    have h := (tower_rank B n).diagonal_rank (tower_pos B n)
    rw [←opow_mul,←opow_add] at h
    exact h

theorem tower_ready {e : GN} (B : BaseZ e) (n : ℕ) :
    InPlace factorRows (Calc.ready (tower B.tape n)) := by
  have l := base_pos B
  unfold tower
  rw [←diagonalRun_step l]
  rw [diagonalRun]
  refine B.spare.trans (inplace_close (B.block.diagonal_rank l) (by simp) l n ?_)
  exact .pre (sequence_mono (Nat.lt_two_pow_self (n:=n+1)).le) (.refl _)

#print axioms eSeq_sup
#print axioms tower_rank
#print axioms tower_ready
end LogicUnity.CrossRepo.DotCrossRootZetaPower

namespace LogicUnity.CrossRepo.DotCrossRootZetaPower
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk
open DotCrossRootZetaNames DotCrossRootIterEpsLibrary
open BOGainMultiplication (stub)
open scoped Ordinal

variable {i e : GN}

structure Located (e start : GN) where
  n : ℕ
  cur : GN
  exact_rank : rank cur=eSeq (rank start) n
  lo : rank cur≤rank e
  hi : rank e<rank cur+ω^rank cur

/-- Bounded search for the correct tower, calling the recursive
power-block supplier only at a strictly smaller argument. -/
def probe (rec : PowerRec i) (e : GN) (he : rank e<rank i) (start : GN) :
    (k n : ℕ) → (cur : GN) → rank cur=eSeq (rank start) n → rank cur≤rank e →
      Option (Located e start)
  | 0,_,_,_,_ => none
  | k+1,n,cur,eq,lo =>
    let p := rec cur (lo.trans_lt he)
    let next := addG cur p.addr
    have next_rank : rank next=rank cur+ω^rank cur := by
      rw [addG_rank,p.addr_rank]
    if h : ltG e next=true then
      some ⟨n,cur,eq,lo,next_rank ▸ (ltG_spec e next).mp h⟩
    else
      probe rec e he start k (n+1) next
        (by rw [next_rank,eq,eSeq]) (le_of_not_gt fun l=>h ((ltG_spec _ _).mpr l))

theorem probe_enough (rec : PowerRec i) (e : GN) (he : rank e<rank i) (start : GN) :
    ∀ (k n : ℕ) (cur : GN) (eq : rank cur=eSeq (rank start) n) (lo : rank cur≤rank e),
      rank e<eSeq (rank start) (n+k) →
      (probe rec e he start k n cur eq lo).isSome=true := by
  intro k
  induction k with
  | zero =>
    intro n cur eq lo h
    simp only [Nat.add_zero,←eq] at h
    exact (h.not_ge lo).elim
  | succ k ih =>
    intro n cur eq lo h
    unfold probe
    dsimp only
    split
    next yes => rfl
    next no =>
      apply ih
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using h

theorem locate_exists (rec : PowerRec i) (e : GN) (he : rank e<rank i) (B : BaseZ e) :
    ∃ k,(probe rec e he B.name k 0 B.name rfl B.low).isSome=true := by
  have h := B.high
  rw [←eSeq_sup B] at h
  obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.mp h
  exact ⟨k,probe_enough rec e he B.name k 0 B.name rfl B.low (by simpa using hk)⟩

def locate (rec : PowerRec i) (e : GN) (he : rank e<rank i) (B : BaseZ e) : Located e B.name :=
  finish (fun k=>probe rec e he B.name k 0 B.name rfl B.low) (locate_exists rec e he B)

structure Summand (e : GN) where
  tape : Pat
  block : Block tape (ω^((ω:O)^rank e))
  fourth : InPlace factorRows (tape++[nodeRow 4 (slot tape)])

def summand (rec : PowerRec i) (e : GN) (lt : rank e<rank i) : Summand e :=
  let B := baseOf e
  let loc := locate rec e lt B
  let y := subG loc.cur e loc.lo
  have yl : rank loc.cur+rank y=rank e := by
    rw [subG_rank];exact Ordinal.add_sub_cancel_of_le loc.lo
  have ys : rank y<(ω:O)^rank loc.cur :=
    (isNormal_add_right _).strictMono.lt_iff_lt.mp (yl.symm ▸ loc.hi)
  have ylt : rank y<rank i := by
    rw [subG_rank]
    exact (show rank e-rank loc.cur≤rank e from Ordinal.sub_le_self _ _).trans_lt lt
  let q := rec y ylt
  let T := tower B.tape loc.n
  have tpos : 0<T.length := tower_pos B _
  have tblock : Block T (ω^((ω:O)^rank loc.cur)) := by
    rw [loc.exact_rank]; exact tower_rank B loc.n
  have rdy := tower_ready B loc.n
  have tplace : InPlace factorRows T := rdy.trans (.pre (List.prefix_append ..) (.refl _))
  let L := layer 1 T q.tape
  have blockL : Block L (ω^((ω:O)^rank e)) := by
    have b := tblock.opow q.block tpos
    rw [←opow_mul,←opow_add,yl] at b
    exact b
  have qplace := initial_below factor_block tblock q.block tplace q.place
    ((isNormal_opow one_lt_omega0).strictMono ys)
  have d := InPlace.layered (pivot:=1) tblock qplace tblock
  have fourth : InPlace factorRows (L++[nodeRow 4 (slot L)]) := by
    rw [pow_initial tpos] at d
    exact rdy.trans (inplace_stub tblock tpos d)
  ⟨L,blockL,fourth⟩

/-- Read the leading exponent by a cut, with all ω-power queries
strictly smaller than the enclosing input. -/
def logOracle (i : GN) (rec : PowerRec i) (x : GN) (c : CutAddr) : Bool :=
  if h : good c=true then
    let j : GN := ⟨c,h⟩
    if k : ltG j i=true then ltG x (rec j ((ltG_spec j i).mp k)).addr else true
  else true

theorem logOracle_cut (i : GN) (rec : PowerRec i) (x : GN) {e : O}
    (h : rank x=ω^e) (l : e<rank i) : Cut epsStep e (logOracle i rec x) := by
  intro c y d
  unfold logOracle
  split
  next ok =>
    dsimp only
    split
    next k =>
      rw [ltG_spec,PowerBlock.addr_rank,rank_eq (i:=⟨c,ok⟩) d,h,(isNormal_opow one_lt_omega0).strictMono.lt_iff_lt]
    next no =>
      simp only [true_iff]
      exact l.trans_le (le_of_not_gt fun v=>no ((ltG_spec ⟨c,ok⟩ i).mpr ((rank_eq (i:=⟨c,ok⟩) d).symm ▸ v)))
  next no =>
    simp only [true_iff]
    exact l.trans ((rank_spec i).2.trans_le (not_good_above d no))

def logG (i : GN) (rec : PowerRec i) (x : GN)
    (h : ∃ e,rank x=ω^e ∧ e<rank i) : GN :=
  cutG (logOracle i rec x) (by
    obtain ⟨e,q,l⟩ := h
    exact ⟨e,l.trans (rank_spec i).2,logOracle_cut i rec x q l⟩)

theorem logG_rank (i : GN) (rec : PowerRec i) (x : GN)
    (h : ∃ e,rank x=ω^e ∧ e<rank i) {e : O} (q : rank x=ω^e) (l : e<rank i) :
    rank (logG i rec x h)=e := cutG_rank _ _ (logOracle_cut i rec x q l)

#print axioms probe_enough
#print axioms logG_rank
#print axioms summand
end LogicUnity.CrossRepo.DotCrossRootZetaPower

namespace LogicUnity.CrossRepo.DotCrossRootZetaPower
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk
open DotCrossRootZetaNames DotCrossRootIterEpsLibrary
open BOGainMultiplication (stub)
open RawTransientClosure RawFrozenSuffixCopy RawIsolatedProduct RoadCrossRoot.Compose.Tm
open scoped Ordinal

theorem head_le {c y : O} {k : ℕ} (p : 0<k) : c≤c*(k:O)+y :=
  (Ordinal.le_mul_left _ (by exact_mod_cast p)).trans le_self_add

theorem head_exp_lt {i : GN} {e : O} (nf : (ω:O)^rank i≠rank i)
    (h : (ω:O)^e≤rank i) : e<rank i := by
  have l := (right_le_opow e one_lt_omega0).trans h
  rcases l.eq_or_lt with eq|lt
  · subst e
    exact (nf (le_antisymm h (right_le_opow _ one_lt_omega0))).elim
  · exact lt

/-- Any principal digit of a name can itself be named under factorRows
by transporting its initial node into the already ranked zeta block. -/
theorem digit_reach {R S X : Pat} {r c : O} (hR : Block R r)
    (fr : InPlace R factorRows) (sr : InPlace R S)
    (h : Block X c) (p : InPlace S (initial X)) (l : c<zeta) :
    InPlace factorRows (initial X) :=
  zeta_place.trans (initial_below hR zeta_rank h (fr.trans zeta_place) (sr.trans p) l)

structure DigitPower (S : Pat) (ds : Digits) where
  tape : Pat
  block : ∀ x, Fits S ds x → Block tape (ω^x)
  place : InPlace factorRows (initial tape)

theorem copies_rank {L : Pat} {c : O} (h : Block L (ω^c)) :
    ∀ k : ℕ, Block (RawTransientClosure.copies 4 L k) (ω^(c*(k:O)))
  | 0 => by simpa [RawTransientClosure.copies] using unit
  | k+1 => by
    rw [copies_step,Nat.cast_succ,mul_add_one,opow_add]
    exact (copies_rank h k).mul h

theorem fits_cons_inv {S X : Pat} {k : ℕ} {ds : Digits} {x : O}
    (d : Fits S ((X,k)::ds) x) :
    ∃ c y, Block X c ∧ InPlace S (initial X) ∧ Fits X ds y ∧ x=c*(k:O)+y := by
  cases d with
  | cons h p q => exact ⟨_,_,h,p,q,rfl⟩

def assemble {i : GN} (rec : PowerRec i) (nf : (ω:O)^rank i≠rank i)
    {R : Pat} (hR : ∃ r,Block R r) (fr : InPlace R factorRows) :
    (S : Pat) → (ds : Digits) → InPlace R S → NonemptyDigits ds →
      (∃ x,Fits S ds x ∧ x≤rank i) → DigitPower S ds
  | S,[],sr,pos,hh =>
    { tape := [], block := by intro x d;cases d; simpa using unit
      place := .pre (by decide) (.refl _) }
  | S,(X,k)::ds,sr,pos,hh =>
    let kp := pos (X,k) List.mem_cons_self
    have w : ∃ c,Block X c ∧ InPlace S (initial X) ∧ c≤rank i := by
      obtain ⟨x,d,l⟩ := hh
      obtain ⟨c,y,b,p,t,rfl⟩ := fits_cons_inv d
      exact ⟨c,b,p,(head_le kp).trans l⟩
    let a := endpointG X (by
      obtain ⟨c,b,p,l⟩ := w
      have z := l.trans_lt (rank_spec i).2
      obtain ⟨r,br⟩ := hR
      exact ⟨c,b,(digit_reach br fr sr b p z).forget,z⟩)
    have e_exists : ∃ e,rank a=ω^e ∧ e<rank i := by
      obtain ⟨c,b,p,l⟩ := w
      obtain ⟨e,q⟩ := (RankLinked.ofBlock b).power
      exact ⟨e,(endpointG_rank _ _ b).trans q,head_exp_lt nf (q ▸ l)⟩
    let e := logG i rec a e_exists
    have el : rank e<rank i := by
      have ex := e_exists
      obtain ⟨u,q,l⟩ := ex
      rwa [logG_rank i rec a e_exists q l]
    let L := summand rec e el
    let tail := assemble rec nf hR fr X ds
      (by obtain ⟨c,b,p,l⟩ := w; exact sr.trans p.forget)
      (fun z m=>pos z (List.mem_cons_of_mem _ m))
      (by
        obtain ⟨x,d,l⟩ := hh
        obtain ⟨c,y,b,p,t,rfl⟩ := fits_cons_inv d
        exact ⟨y,t,le_add_self.trans l⟩)
    let P := RawTransientClosure.copies 4 L.tape k
    have bL : Block L.tape (ω^rank a) := by
      have ex := e_exists
      obtain ⟨u,q,l⟩ := ex
      rw [q,←logG_rank i rec a e_exists q l]
      exact L.block
    have pL : 0<L.tape.length := by
      by_contra! le
      have z := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
      have h := L.block.rank
      rw [z] at h
      have eq := hasRankRaw_unique h unit.rank
      exact (one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos _ omega0_pos).ne'⟩).ne' eq
    have bP : Block P (ω^(rank a*(k:O))) := copies_rank bL k
    { tape := product P tail.tape
      block := by
        intro x d
        obtain ⟨c,y,b,p,t,rfl⟩ := fits_cons_inv d
        have eq : rank a=c := endpointG_rank _ _ b
        have h := bP.mul (tail.block _ t)
        rw [←opow_add,eq] at h
        exact h
      place := by
        obtain ⟨x,d,l⟩ := hh
        obtain ⟨c,y,b,p,t,rfl⟩ := fits_cons_inv d
        have eq : rank a=c := endpointG_rank _ _ b
        have ylt : ω^y<ω^rank a := (isNormal_opow one_lt_omega0).strictMono
          (eq.symm ▸ t.lt b)
        have loc := initial_below factor_block bL (tail.block _ t)
          (L.fourth.trans (.pre (List.prefix_append ..) (.refl _))) tail.place ylt
        have h := InPlace.layered (pivot:=0) bP loc bL
        rw [layer_mul,initial_product] at h
        exact L.fourth.trans ((fourth_copy bL pL (k+1)).trans (by
          rw [copies_step]; exact h)) }

def nonfixedPower (i : GN) (rec : PowerRec i) (nf : (ω:O)^rank i≠rank i) : PowerBlock i :=
  let R := ceilingRows epsStep (i.1.1+1)
  have hR := ceiling_block (support epsilon_jump (i.1.1+1))
  let d := assemble rec nf ⟨_,hR⟩ (.pre (List.prefix_append ..) (.refl _)) R (digitsG i)
    (.refl _) (digitsG_spec i).2 ⟨_,(digitsG_spec i).1,le_rfl⟩
  ⟨d.tape,d.block _ (digitsG_spec i).1,d.place⟩

def powerStep (i : GN) (rec : PowerRec i) : PowerBlock i :=
  if h : ltG i firstEpsG=true then
    nonfixedPower i rec (by
      intro eq
      have l := (ltG_spec _ _).mp h
      rw [firstEpsG_rank] at l
      exact l.not_ge (epsilon_zero_le_of_omega0_opow_le eq.le))
  else
    let lo : ε₀≤rank i := by
      rw [←firstEpsG_rank]
      exact le_of_not_gt fun l=>h ((ltG_spec _ _).mpr l)
    let f := floorG i lo
    let a := epsG f
    if l : ltG a i=true then
      nonfixedPower i rec (by
        intro eq
        have p := (ltG_spec _ _).mp l
        rw [epsG_rank] at p
        exact p.not_ge (fixed_before_next (floorG_spec i lo).2 eq))
    else
      let b := epsBlockG f
      have eq : rank i=ε_ (rank f) := le_antisymm
        (le_of_not_gt fun p=>l ((ltG_spec _ _).mpr (by rwa [epsG_rank]))) (floorG_spec i lo).1
      { tape := b.tape
        block := by rw [eq,omega0_opow_epsilon];exact b.block
        place := by
          have p := b.spare.trans (.pre (by unfold Product.advance;exact List.prefix_append ..) (.refl _))
          exact p.trans (ready_initial b.block (DotCrossRootGapEmit.block_fronted b.block
            (by
              by_contra! n
              have z := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero n)
              have br := b.block.rank
              rw [z] at br
              exact (one_lt_omega0.trans (omega0_lt_epsilon (rank f))).ne' (hasRankRaw_unique br unit.rank)))) }

def powerBlock (i : GN) : PowerBlock i :=
  powerStep i (fun j h=>powerBlock j)
termination_by rank i

def omegaG (i : GN) : GN := (powerBlock i).addr

theorem omegaG_rank (i : GN) : rank (omegaG i)=(ω:O)^rank i := (powerBlock i).addr_rank

#print axioms assemble
#print axioms powerBlock
#print axioms omegaG_rank
end LogicUnity.CrossRepo.DotCrossRootZetaPower
namespace LogicUnity.CrossRepo.DotCrossRootZetaPower
open DotCrossRootZetaNames
#eval (ltG zeroG (omegaG zeroG), ltG (omegaG firstEpsG) firstEpsG)
end LogicUnity.CrossRepo.DotCrossRootZetaPower

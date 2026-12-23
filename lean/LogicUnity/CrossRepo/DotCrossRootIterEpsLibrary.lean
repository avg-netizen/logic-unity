import LogicUnity.CrossRepo.DotCrossRootGapAll
import LogicUnity.CrossRepo.DotCrossRootGapTermAll
set_option maxHeartbeats 1500000
namespace LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Product
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk
open DotCrossRootGapScalar DotCrossRootGapLift
open BOGainMultiplication (stub)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

def feed2 (j : ℕ) : Pat := [stub j,back j (j+1)]

theorem feed2_segment : Segment feed2 := by
  refine ⟨fun j _=>⟨[back j (j+1)],rfl⟩,?_⟩
  intro j g c e l d
  simp [feed2,stub,back,liftAt,mapRow,sh,show 3<c by omega,show 4<c by omega,
    show ¬j<c by omega,show ¬j+1<c by omega,show ¬j+2<c by omega]
  omega

theorem feed2_copy {U : Pat} {a : O} (h : Block U (ε_ a)) (l : 0<U.length) :
    Block (U++feed2 (slot U)) (phi a (ε_ a)) := by
  have base : Block (ready U) ((ε_ a)^(ε_ a)) := h.diagonal_rank l
  have w := lift_rank h h l
  rw [shift_eq] at w
  have c : copied (stem++(U++[stub (slot U)])++[back (slot U) (slot (U++[stub (slot U)]))]) =
      some (lay (slot U-3) (ready U) U) := copy_back h.root.valid base.root.valid l (by simp)
  have g := slot_gt l
  have e : slot U < slot (U++[stub (slot U)]) := by rw [slot_add];simp
  have t : U++feed2 (slot U) = (ready U)++[back (slot U) (slot (ready U))] := by
    simp [feed2,Calc.ready,slot_add,List.append_assoc]
  rw [t]
  exact transient_rank base (back_upper g e) (back_at g e)
    (back_stable l base.root.stable ⟨[],rfl⟩ _) c w.root w.rank

theorem omega_eps (a : O) : (ω:O)*ε_ a=ε_ a := by
  calc
    ω*ε_ a = (ω:O)^1*ω^(ε_ a) := by rw [opow_one,omega0_opow_epsilon]
    _ = ω^(1+ε_ a) := (opow_add _ _ _).symm
    _ = ε_ a := by rw [one_add_of_omega0_le (omega0_lt_epsilon a).le,omega0_opow_epsilon]

theorem feed2_rank {U : Pat} {a : O} (h : Block U (ε_ a)) (l : 0<U.length) (lt : a<ε_ a) :
    Block (U++feed2 (slot U)) (ε_ (ε_ a)) := by
  have r := feed2_copy h l
  have eq : a+ε_ a=ε_ a := by
    have w := add_omega0_opow (show a < (ω:O)^(ε_ a) by rwa [omega0_opow_epsilon])
    rwa [omega0_opow_epsilon] at w
  rw [←omega_eps a,phi_mul (epsilon_pos a),eq] at r
  exact r

/-- The library roots are literal repetitions of one two-row segment,
not nested guesses at unrelated tape ranks. -/
def lib (n : ℕ) : Pat := Product.sequence atomRows (feed2 (slot atomRows)) (n+1)

def zetaTape : Pat := closeAt atomRows (feed2 (slot atomRows))

theorem zeta_walk : clips (stem++factorRows) [7,7,7,7] = some (stem++zetaTape) := by decide

theorem lib_zero : lib 0 = rootZero := by decide

theorem lib_step (n : ℕ) : lib (n+1) = lib n++feed2 (slot (lib n)) := by
  exact feed2_segment.repeat_step (U:=atomRows) (by decide) (n+1)

noncomputable def a (n : ℕ) : O := (fun x : O=>ε_ x)^[n] 0

noncomputable def zeta : O := deriv (fun x : O=>ε_ x) 0

theorem zeta_fixed : ε_ zeta=zeta := deriv_fp (isNormal_veblen (1:O)) 0

theorem a_succ (n : ℕ) : a (n+1)=ε_ (a n) := Function.iterate_succ_apply' _ _ _

theorem a_lt_zeta : ∀ n,a n<zeta
  | 0 => by
    have h := right_le_veblen (1:O) 0
    exact (epsilon_pos 0).trans_le ((isNormal_veblen 1).monotone zero_le |>.trans_eq zeta_fixed)
  | n+1 => by rw [a_succ,←zeta_fixed];exact (isNormal_veblen 1).strictMono (a_lt_zeta n)

theorem a_strict : StrictMono a := strictMono_nat_of_lt_succ fun n=>by
  induction n with
  | zero => rw [a_succ];exact epsilon_pos _
  | succ n ih =>
    calc
      a (n+1) = ε_ (a n) := a_succ n
      _ < ε_ (a (n+1)) := (isNormal_veblen (1:O)).strictMono ih
      _ = a (n+1+1) := (a_succ (n+1)).symm

theorem lib_rank : ∀ n,Block (lib n) (ε_ (a n))
  | 0 => by rw [lib_zero];exact rootZero_block
  | n+1 => by
    rw [lib_step,a_succ]
    have h := lib_rank n
    have l : 0<(lib n).length := by simp [lib,Product.sequence,atomRows]
    exact feed2_rank h l (by rw [←a_succ];exact a_strict (Nat.lt_succ_self n))

theorem zeta_eq_veblen : zeta=veblen (2:O) 0 := by
  change deriv (veblen 1) 0 = veblen 2 0
  simpa only [one_add_one_eq_two] using (congrFun (veblen_add_one (1:O)) 0).symm

theorem zeta_sup : (⨆ n:ℕ,a (n+1))=zeta := by
  -- epsilon's first fixed point is its iterated supremum
  have s : (⨆ n:ℕ,a n)=zeta := by
    rw [zeta,deriv_zero_right]
    exact iSup_iterate_eq_nfp _ _
  apply le_antisymm
  · exact Ordinal.iSup_le fun n=> (a_lt_zeta (n+1)).le
  · rw [←s]
    exact Ordinal.iSup_le fun n=>(a_strict (Nat.lt_succ_self n)).le.trans (Ordinal.le_iSup _ n)

theorem zeta_rank : Block zetaTape zeta := by
  have e : (⨆ m:ℕ,ε_ (a (2^(m+1)-1)))=zeta := by
    rw [←zeta_sup]
    apply le_antisymm
    · exact Ordinal.iSup_le fun m=>by
        rw [←a_succ]
        exact Ordinal.le_iSup _ (2^(m+1)-1)
    · exact Ordinal.iSup_le fun n=>by
        have h : n+1≤2^(n+1)-1+1 := by
          have := Nat.lt_two_pow_self (n:=n+1)
          omega
        have q := a_strict.monotone h
        rw [a_succ (2^(n+1)-1)] at q
        exact q.trans (Ordinal.le_iSup _ n)
  rw [←e]
  apply Block.close (U:=atomRows) (V:=feed2 (slot atomRows)) (lib_rank 0) (by decide)
  intro m
  have x := lib_rank (2^(m+1)-1)
  simpa [lib,Nat.sub_add_cancel (Nat.one_le_two_pow)] using x

theorem zeta_place : InPlace factorRows zetaTape := by
  have w := clips_reach factor_block.root zeta_walk
  exact inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _)
    zeta_rank.linked w

theorem lib_place (n : ℕ) : InPlace factorRows (lib n) :=
  zeta_place.trans (inplace_close (lib_rank 0) (by decide) (by decide) n
    (.pre (sequence_mono (Nat.lt_two_pow_self (n:=n+1)).le) (.refl _)))

/-- A fresh full absorbed library is available above every stage.
This closes the apparent failure of the naive nested mount. -/
theorem lib_absorbed (n : ℕ) : InPlace factorRows (lib n++seg (lib n) (slot (lib n))) := by
  have h := lib_rank n
  have l : 0<(lib n).length := by simp [lib,Product.sequence,atomRows]
  have d := lib_place (n+1)
  rw [lib_step] at d
  have base : Block (ready (lib n)) ((ε_ (a n))^(ε_ (a n))) := h.diagonal_rank l
  have t : lib n++feed2 (slot (lib n)) =
      (ready (lib n))++[back (slot (lib n)) (slot (ready (lib n)))] := by
    simp [feed2,Calc.ready,slot_add,List.append_assoc]
  rw [t] at d
  rw [shift_eq]
  exact d.trans (inplace_back h base l (by simp) (.refl _))

theorem lib_initial (n : ℕ) : InPlace factorRows (initial (lib n)) := by
  have h := lib_rank n
  have p := DotCrossRootGapEmit.block_fronted h (by simp [lib,Product.sequence,atomRows])
  have l := List.IsPrefix.length_le p
  exact (lib_absorbed n).trans (.pre (ready_prefix (seg_segment (lib n)) l) (ready_initial h p))

def libName (fuel n : ℕ) : Option CutAddr := endpointE epsStep fuel (stem++lib n)

theorem libName_sound {fuel n : ℕ} {i : CutAddr} (e : libName fuel n=some i) :
    denotesE epsStep i (ε_ (a n)) := endpointE_rank epsilon_jump e (lib_rank n).rank

theorem libName_total (n : ℕ) : RoadCrossRoot.Compose.Some' fun fuel=>libName fuel n := by
  have d : InPlace (ceilingRows epsStep 0) (lib n) := .pre (List.prefix_append ..) (lib_place n)
  exact endpointE_halts epsilon_jump (d.reaches (PointerCover.Stack.ceiling_block (PointerCover.Stack.support epsilon_jump 0)))

def zetaName (fuel : ℕ) : Option CutAddr := endpointE epsStep fuel (stem++zetaTape)

theorem zetaName_sound {fuel : ℕ} {i : CutAddr} (e : zetaName fuel=some i) :
    denotesE epsStep i zeta := endpointE_rank epsilon_jump e zeta_rank.rank

theorem zetaName_total : RoadCrossRoot.Compose.Some' zetaName := by
  have d : InPlace (ceilingRows epsStep 0) zetaTape := .pre (List.prefix_append ..) zeta_place
  exact endpointE_halts epsilon_jump (d.reaches (PointerCover.Stack.ceiling_block (PointerCover.Stack.support epsilon_jump 0)))

#print axioms lib_initial
#print axioms zetaName_total
#print axioms feed2_rank
#print axioms lib_rank
#print axioms zeta_rank
#print axioms lib_absorbed
end LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary

namespace LogicUnity.CrossRepo.DotCrossRootIterEpsDigits
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Product
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose.Tm
open DotCrossRootGapEmit DotCrossRootGapCompile
open DotCrossRootIterEpsLibrary
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R B X S : Pat} {r b x : O}

theorem finite_len (k : ℕ) : (finitePowerBlocks k).length=k := by
  simp [finitePowerBlocks,RawTransientClosure.copies_len,atomRows]

theorem finite_init_place (k : ℕ) : InPlace factorRows (initial (finitePowerBlocks k)) := by
  rw [finite_initial]
  exact finitePowerBlocks_place _

/-- Left multiplication by ω changes only finite exponents.
The canonical initial-node uniqueness theorem makes this literal
test exhaustive; no search or exponent reader is necessary. -/
def weightBlock (X : Pat) : Pat :=
  if X=finitePowerBlocks X.length then finitePowerBlocks (X.length+1) else X

theorem weightBlock_spec (hR : Block R r) (fr : InPlace R factorRows) (h : Block X x)
    (p : InPlace R (initial X)) :
    Block (weightBlock X) (ω*x) ∧ InPlace R (initial (weightBlock X)) := by
  unfold weightBlock
  split
  next e =>
    have k := finitePowerBlocks_rank X.length
    have rank := hasRankRaw_unique h.rank (e.symm ▸ k.rank)
    have q : (ω:O)*ω^(X.length:O) = ω^((X.length+1:ℕ):O) := by
      calc
        ω*ω^(X.length:O) = ω^1*ω^(X.length:O) := by rw [opow_one]
        _ = ω^(1+(X.length:O)) := (opow_add _ _ _).symm
        _ = _ := by congr 1; exact_mod_cast Nat.add_comm 1 X.length
    rw [rank,q]
    exact ⟨finitePowerBlocks_rank _,fr.trans (finite_init_place _)⟩
  next e =>
    obtain ⟨c,rfl⟩ := (RankLinked.ofBlock h).power
    have l : (ω:O)≤c := by
      by_contra! lt
      obtain ⟨n,rfl⟩ := lt_omega0.mp lt
      have q := initial_unique hR h (finitePowerBlocks_rank n) p (fr.trans (finite_init_place n))
      exact e (by rw [q,finite_len])
    have eq : (ω:O)*ω^c=ω^c := by
      calc
        ω*ω^c=ω^1*ω^c := by rw [opow_one]
        _=ω^(1+c) := (opow_add _ _ _).symm
        _=ω^c := by rw [one_add_of_omega0_le l]
    rw [eq]
    exact ⟨h,p⟩

def weightDigits (ds : Digits) : Digits :=
  ds.map fun d=>(weightBlock d.1,d.2)

theorem weightFits (hR : Block R r) (fr : InPlace R factorRows) {ds : Digits}
    (d : Fits S ds x) (sr : InPlace R S) (pos : NonemptyDigits ds)
    (hB : Block B b) (br : InPlace R B) (l : ω*x<b) :
    QFits B (weightDigits ds) x := by
  induction d generalizing B b with
  | nil => exact .nil _
  | @cons S X x y k ds h p d ih =>
    have pR := sr.trans p
    obtain ⟨w,wr⟩ := weightBlock_spec hR fr h pR
    have kp := pos (X,k) List.mem_cons_self
    have xy : x≤x*(k:O)+y := (Ordinal.le_mul_left _ (by exact_mod_cast kp)).trans le_self_add
    have wlt : (ω:O)*x<b := ((isNormal_mul_right omega0_pos).monotone xy).trans_lt l
    have loc := initial_below hR hB w br wr wlt
    have q := ih pR.forget (fun z m=>pos z (List.mem_cons_of_mem _ m)) w wr.forget
      ((isNormal_mul_right omega0_pos).strictMono (d.lt h))
    exact .cons h.positive w loc q

/-- Remove exactly one leading copy of a specified canonical epsilon
block. When the first digit is larger, the left addend is absorbed. -/
def stripDigit (B : Pat) : Digits → Digits
  | [] => []
  | (X,k)::ds => if X=B then if k≤1 then ds else (X,k-1)::ds else (X,k)::ds

theorem stripDigit_spec (hR : Block R r) (hB : Block B b) (ep : (ω:O)^b=b)
    (big : ω<b) (bp : InPlace R (initial B)) {ds : Digits}
    (d : Fits R ds x) (pos : NonemptyDigits ds) (l : b≤x) :
    ∃ y, Fits R (stripDigit B ds) y ∧ NonemptyDigits (stripDigit B ds) ∧ b+y=x := by
  cases d with
  | nil =>
    exact False.elim (not_le_of_gt (show (0:O)<b from omega0_pos.trans big) l)
  | @cons R X c y k ds h p q =>
    have kp := pos (X,k) List.mem_cons_self
    have yp := q.lt h
    have ppos : NonemptyDigits ds := fun z h=>pos z (List.mem_cons_of_mem _ h)
    have sumk : (k:O)=1+((k-1:ℕ):O) := by
      exact_mod_cast (show k=1+(k-1) by omega)
    have cl : b≤c := by
      by_contra! bad
      have m := isPrincipal_mul_omega0_opow_opow b
      rw [ep,ep] at m
      have s := isPrincipal_add_omega0_opow b
      rw [ep] at s
      exact (s (m bad ((natCast_lt_omega0 k).trans big)) (yp.trans bad)).not_ge l
    rcases cl.eq_or_lt with eq|lt
    · subst c
      have e := initial_unique hR h hB p bp
      subst X
      rw [stripDigit,if_pos rfl]
      split_ifs with small
      · have k1 : k=1 := by omega
        subst k
        exact ⟨y,q.liftTo p.forget,ppos,by rw [Nat.cast_one,mul_one]⟩
      · refine ⟨b*((k-1:ℕ):O)+y,.cons hB bp q,?_,?_⟩
        · intro z h
          rcases List.mem_cons.mp h with rfl|h
          · simp;omega
          · exact ppos _ h
        · rw [sumk,mul_add,mul_one,add_assoc]
    · have e : X≠B := fun e=>lt.ne' (hasRankRaw_unique h.rank (e.symm ▸ hB.rank))
        -- orient the equality in the explicit check below
      rw [stripDigit,if_neg e]
      refine ⟨_,.cons h p q,pos,?_⟩
      obtain ⟨u,rfl⟩ := (RankLinked.ofBlock h).power
      have ab := add_omega0_opow lt
      rw [sumk,mul_add,mul_one,←add_assoc,←add_assoc,ab]

#print axioms weightBlock_spec
#print axioms weightFits
#print axioms stripDigit_spec
end LogicUnity.CrossRepo.DotCrossRootIterEpsDigits

namespace LogicUnity.CrossRepo.DotCrossRootIterEpsCompile
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j : CutAddr} {x : O}

def Stage (n : ℕ) (x : O) : Prop := a n≤x ∧ x<ε_ (a n)

theorem stage_unique {n m : ℕ} {x : O} (h : Stage n x) (k : Stage m x) : n=m := by
  apply le_antisymm
  · by_contra! l
    exact k.2.not_ge (by rw [←a_succ];exact (a_strict.monotone (show m+1≤n by omega)).trans h.1)
  · by_contra! l
    exact h.2.not_ge (by rw [←a_succ];exact (a_strict.monotone (show n+1≤m by omega)).trans k.1)

def atStage (fuel : ℕ) (i : CutAddr) : ℕ → Option ℕ
  | 0 => (libName fuel 0).bind fun j=>if ltE epsStep i j then some 0 else none
  | n+1 => (libName fuel (n+1)).bind fun j=>
      if ltE epsStep i j then
        (libName fuel n).bind fun k=>if ltE epsStep i k then none else some (n+1)
      else none

def pickStage (fuel : ℕ) (i : CutAddr) : Option ℕ := firstSome (atStage fuel i) (fuel+1)

theorem atStage_sound {fuel m n : ℕ} (d : denotesE epsStep i x)
    (h : atStage fuel i m=some n) : m=n ∧ Stage n x := by
  cases m with
  | zero =>
    obtain ⟨k,e,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next l =>
      obtain rfl := Option.some.inj h
      exact ⟨rfl,zero_le,(comparisonE epsilon_jump d (libName_sound e)).mp l⟩
    next => cases h
  | succ m =>
    obtain ⟨k,e,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next l =>
      obtain ⟨j,e',h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next => cases h
      next no =>
        obtain rfl := Option.some.inj h
        refine ⟨rfl,?_,(comparisonE epsilon_jump d (libName_sound e)).mp l⟩
        rw [a_succ]
        exact le_of_not_gt fun v=>no ((comparisonE epsilon_jump d (libName_sound e')).mpr v)
    next => cases h

theorem pickStage_sound {fuel n : ℕ} (d : denotesE epsStep i x)
    (h : pickStage fuel i=some n) : Stage n x := by
  obtain ⟨m,e⟩ := firstSome_some h
  exact (atStage_sound d e).2

theorem stage_exists {x : O} (l : x<zeta) : ∃ n,Stage n x := by
  rw [←zeta_sup] at l
  obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.mp l
  have ex : ∃ n,x<ε_ (a n) := ⟨m,(a_succ m) ▸ hm⟩
  classical
  let n := Nat.find ex
  have h : x<ε_ (a n) := Nat.find_spec ex
  refine ⟨n,?_,h⟩
  cases e : n with
  | zero => exact zero_le
  | succ k =>
    rw [a_succ]
    apply le_of_not_gt
    intro t
    have nmin : Nat.find ex≤k := Nat.find_min' ex t
    change n≤k at nmin
    omega

theorem atStage_total (d : denotesE epsStep i x) {n : ℕ} (h : Stage n x) :
    ∃ N,∀ fuel,N≤fuel→atStage fuel i n=some n := by
  cases n with
  | zero =>
    obtain ⟨N,k⟩ := libName_total 0
    refine ⟨N,fun f hf=>?_⟩
    obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp (k f hf)
    have l := (comparisonE epsilon_jump d (libName_sound e)).mpr h.2
    simp [atStage,e,l]
  | succ n =>
    obtain ⟨N,k⟩ := libName_total (n+1)
    obtain ⟨M,k'⟩ := libName_total n
    refine ⟨max N M,fun f hf=>?_⟩
    obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp (k f (by omega))
    obtain ⟨p,e'⟩ := Option.isSome_iff_exists.mp (k' f (by omega))
    have l := (comparisonE epsilon_jump d (libName_sound e)).mpr h.2
    have no : ltE epsStep i p=false := by
      rw [Bool.eq_false_iff]
      intro w
      have q := (comparisonE epsilon_jump d (libName_sound e')).mp w
      exact (show ε_ (a n)≤x from (a_succ n) ▸ h.1).not_gt q
    simp [atStage,e,e',l,no]

theorem pickStage_settles (d : denotesE epsStep i x) (l : x<zeta) :
    ∃ n, Settles (fun f=>pickStage f i) n ∧ Stage n x := by
  obtain ⟨n,h⟩ := stage_exists l
  obtain ⟨N,e⟩ := atStage_total d h
  refine ⟨n,⟨max N n,fun f hf=>?_⟩,h⟩
  have ok : (pickStage f i).isSome=true := by
    unfold pickStage
    exact firstSome_hits (c:=n) (show (atStage f i n).isSome=true by rw [e f (by omega)];rfl)
      (show n<f+1 by omega)
  obtain ⟨j,p⟩ := Option.isSome_iff_exists.mp ok
  have eq := stage_unique (pickStage_sound d p) h
  exact eq ▸ p

def stripAt : ℕ→Digits→Digits
  | 0,ds => ds
  | n+1,ds => stripDigit (lib n) ds

def emitAt (n : ℕ) (ds : Digits) : Pat :=
  emit (lib n) (weightDigits (stripAt n ds))

theorem obtain_digits {R : Pat} {r : O} (hR : Block R r) (fr : InPlace R factorRows)
    {ds : Digits} (d : Fits R ds x) (pos : NonemptyDigits ds) {n : ℕ}
    (h : Stage n x) :
    ∃ y, Fits R (stripAt n ds) y ∧ NonemptyDigits (stripAt n ds) ∧ a n+y=x := by
  cases n with
  | zero => exact ⟨x,d,pos,zero_add _⟩
  | succ n =>
    have h1 : ε_ (a n)≤x := (a_succ n) ▸ h.1
    have p := stripDigit_spec hR (lib_rank n) (omega0_opow_epsilon _) (omega0_lt_epsilon _)
      (fr.trans (lib_initial n)) d pos h1
    simpa only [stripAt,a_succ] using p

theorem emitAt_spec {R : Pat} {r : O} (hR : Block R r) (fr : InPlace R factorRows)
    {ds : Digits} (d : Fits R ds x) (pos : NonemptyDigits ds) {n : ℕ}
    (st : Stage n x) :
    Block (emitAt n ds) (ε_ x) ∧ InPlace factorRows (Calc.ready (emitAt n ds)) := by
  obtain ⟨y,p,yp,e⟩ := obtain_digits hR fr d pos st
  have h := lib_rank n
  have yl : y<ε_ (a n) := (show y≤x from e ▸ le_add_self).trans_lt st.2
  have yl' : (ω:O)*y<ε_ (a n) := by
    have m := isPrincipal_mul_omega0_opow_opow (ε_ (a n))
    rw [omega0_opow_epsilon,omega0_opow_epsilon] at m
    exact m (omega0_lt_epsilon _) yl
  have wf := weightFits hR fr p (.refl _) yp h (fr.trans (lib_place n)) yl'
  have l : 0<(lib n).length := by simp [lib,Product.sequence,atomRows]
  obtain ⟨b,z⟩ := wf.place h l h
  rw [e] at b
  exact ⟨b,(lib_absorbed n).trans z⟩

/-- The epsilon function on any accepted index name strictly below
the first epsilon fixed point. Only actual digits, finite weighting,
and a uniform finite stage selection are used. -/
def epsilonZeta (fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  (pickStage fuel i).bind fun n=>
    (digitsOf epsStep (i.1+1) fuel i).bind fun r=>
      endpointE epsStep fuel (stem++emitAt n r.1)

theorem epsilonZeta_sound {fuel : ℕ} (d : denotesE epsStep i x)
    (h : epsilonZeta fuel i=some j) : denotesE epsStep j (ε_ x) := by
  obtain ⟨n,p,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,e,h⟩ := Option.bind_eq_some_iff.mp h
  have f := digitsOf_sound epsilon_jump d (below_root epsilon_jump d (Nat.lt_succ_self _)) e
  have w := emitAt_spec (ceiling_block (support epsilon_jump (i.1+1))) (.pre (List.prefix_append ..) (.refl _))
    f.fits f.pos (pickStage_sound d p)
  exact endpointE_rank epsilon_jump h w.1.rank

theorem epsilonZeta_total (d : denotesE epsStep i x) (l : x<zeta) :
    ∃ j, Settles (fun f=>epsilonZeta f i) j ∧ denotesE epsStep j (ε_ x) := by
  obtain ⟨n,⟨N,p⟩,st⟩ := pickStage_settles d l
  obtain ⟨M,r,e⟩ := digitsOf_halts epsilon_jump d (below_root epsilon_jump d (Nat.lt_succ_self _))
  have f := digitsOf_sound epsilon_jump d (below_root epsilon_jump d (Nat.lt_succ_self _)) (e M le_rfl)
  have ⟨b,z⟩ := emitAt_spec (ceiling_block (support epsilon_jump (i.1+1))) (.pre (List.prefix_append ..) (.refl _))
    f.fits f.pos st
  have rz : InPlace factorRows (emitAt n r.1) :=
    z.trans (.pre (List.prefix_append ..) (.refl _))
  have iz : InPlace (ceilingRows epsStep 0) (emitAt n r.1) := .pre (List.prefix_append ..) rz
  obtain ⟨j,⟨K,s⟩,dj⟩ := endpointE_settles epsilon_jump
    (iz.reaches (ceiling_block (support epsilon_jump 0))) b.rank
  refine ⟨j,⟨max (max N M) K,fun f hf=>?_⟩,dj⟩
  change epsilonZeta f i=some j
  have p' : pickStage f i=some n := p f (by omega)
  have s' : endpointE epsStep f (stem++emitAt n r.1)=some j := s f (by omega)
  rw [epsilonZeta,p',Option.bind_some,e f (by omega),Option.bind_some,s']

-- Actual executions at an index beyond the previous library.
set_option maxRecDepth 8192 in
theorem lib_run : (libName 100 3).map (fun a=>(a.1,a.2.length))=some (0,7) := by decide
set_option maxRecDepth 8192 in
theorem zeta_run : (zetaName 100).map (fun a=>(a.1,a.2.length))=some (0,6) := by decide

#print axioms lib_run
#print axioms zeta_run
#print axioms zeta_eq_veblen
#eval ((libName 100 1).bind (epsilonZeta 100)).map (fun a=>(a.1,a.2.length))
#eval ((libName 100 1).bind (epsilonZeta 100)).bind fun i=>
  (libName 100 2).map fun j=>cmpE epsStep i j

#print axioms stage_exists
#print axioms emitAt_spec
#print axioms epsilonZeta_sound
#print axioms epsilonZeta_total
end LogicUnity.CrossRepo.DotCrossRootIterEpsCompile

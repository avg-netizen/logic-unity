import LogicUnity.CrossRepo.RoadCrossRootWqoEname
import LogicUnity.CrossRepo.DotCrossRootGapAll

/-!
# CROSS-ROOT: letters after an absorbed ε-step

Below the first fixed point of ε the chain tapes write an ε-step with one row (`seg`), not two (`placed epsStep`): a letter of rank `ω^(1+e)` after a block
of rank `ε_a` gives `ε_(a+ω^e)`. This is where the shift at `ω^ω` comes from: `ω^(1+e)[n] = ω·(ω^e[n])` fails for `e = ω` only. `N = 2^(n+1)`.

* `LastTerm x c e`: `x = c+ω^e` and `ω^e` divides `c`.
* `letter_seg`: `ε_(a+ω^e)[n] = ε_(a+(ω^(1+e))[n]/ω)`; `quot_keep` (`e ≠ ω`), `quot_drop` (`e = ω`).
* `SegFrame U a B b`: a chain cone holds the tape of `U`, rank `ε_a`, with a letter block `B` of rank `ω·b` after it. Then for `x ≤ b`:
  **`SegFrame.keep`** `ε_(a+x)[n] = ε_(a+x[n])` for limits whose last term is not `ω^ω`; **`SegFrame.drop`** `ω^(N-1)` in place of `ω^N` if it is;
  **`SegFrame.succ`** the tower for `ε_(a+y+1)`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.DotCrossRootGapScalar LogicUnity.CrossRepo.DotCrossRootGapLift LogicUnity.CrossRepo.DotCrossRootGapEmit
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open Order (IsSuccLimit)
variable {U V W X P Q D B : Pat} {a b c d e x y z q : O} {n m k i : ℕ} {u v w : CNam} {g : ℕ → O}

/-! ## The calls of a letter -/

theorem Later.seg (l : Later X g) (h : Block U (ε_ a)) (pos : 0 < U.length) (k : Block X b) :
    Later (U++seg X (slot U)) (fun n => phi a (g n)) := by
  rw [shift_eq]
  exact l.layer (φ:=phi a) (h.diagonal_rank pos) k fun Y y e => by rw [← shift_eq]; exact lift_rank e h pos

theorem First.seg (l : First X (ω*q)) (qp : 0 < q) (h : Block U (ε_ a)) (pos : 0 < U.length) (k : Block X b) :
    Later (U++seg X (slot U)) (fun n => ε_ (a+q*((2^(n+1) : ℕ) : O))) := by
  obtain ⟨D,m,bD⟩ := l
  have w : Later (U++DotCrossRootGapScalar.seg (D++[nodeRow 3 (slot D)]) (slot U)) (fun n => ε_ (a+q*((2^(n+1) : ℕ) : O))) := by
    unfold DotCrossRootGapScalar.seg
    rw [place_first t0_segment pos]
    have s := seg_segment D
    exact closed_calls (lift_act qp bD h pos) pos (s.pos (slot_gt pos)) fun n => s.repeat_rank (lift_act qp bD) h pos _
  have r : MP (layer (slot U-3) (ready U) X) (layer (slot U-3) (ready U) (D++[nodeRow 3 (slot D)])) := m.layer (h.diagonal_rank pos) k (slot U-3)
  rw [← shift_eq,← shift_eq] at r
  exact w.before r

/-! ## Ranks of prefixes -/

theorem block_pow (k : Block X b) : ∃ e : O, b = ω^e := (RankLinked.ofBlock k).power

theorem pow_gap (h : (ω:O)^x < ω^y) : (ω:O)^x*ω ≤ ω^y := by
  rw [← opow_add_one]
  exact (opow_le_opow_iff_right one_lt_omega0).mpr (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).mp h))

/-- A proper prefix of a block has at most the `ω`-th part of its rank. -/
theorem block_grow (h : Block (U++V) b) (ne : V ≠ []) : ∃ a, Block U a ∧ a*ω ≤ b := by
  obtain ⟨a,k⟩ := blockOfPrefix h (List.prefix_append U V)
  refine ⟨a,k,?_⟩
  have g := prefix_gap h.root.valid h.root.stable h.root.free h.rank k.rank ((List.prefix_append_right_inj _).mpr (List.prefix_append U V))
    (by rw [List.length_append]; have : stem.length = 3 := rfl; omega) (by simpa using List.length_pos_iff.mpr ne)
  obtain ⟨x,rfl⟩ := block_pow k
  obtain ⟨y,rfl⟩ := block_pow h
  exact pow_gap ((lt_add_one _).trans_le g)

/-- A call keeps all rows but the last and adds others. -/
theorem Later.keeps (l : Later V g) (k : Block V b) (n : ℕ) : ∃ D R c, Block (D++R) (g n) ∧ R ≠ [] ∧ D ≠ [] ∧ Block D c ∧ (D.length = 1 → b = (ω:O)^(ω:O)) ∧ ∃ t, MP V (D++[t]) := by
  obtain ⟨D,p,m,lo,fit,r⟩ := l
  have kN := m.block k
  have s3 : stem.length = 3 := rfl
  obtain ⟨X,eX,bX⟩ := r n
  have ld : 0 < D.length := by simp only [List.length_append,s3] at fit; omega
  obtain ⟨d,kD,_⟩ := kN.prefix
  set U' := D.take (p-4) with hU
  set V' := D.drop (p-4) with hV
  have sp : D = U'++V' := (List.take_append_drop _ _).symm
  have lp : p-4 < D.length := by simp only [List.length_append,s3] at fit; omega
  have sU : slot U' = p := by
    simp only [slot,List.length_append,s3,hU,List.length_take]; omega
  have lV : 0 < V'.length := by rw [hV,List.length_drop]; omega
  have cl : D++[nodeRow p ((stem++D).length+1)] = closeAt U' V' := by
    rw [closeAt,← sp,sU]; rfl
  rw [cl,close_step (sp ▸ kD) lV] at eX
  obtain rfl := List.append_cancel_left (Option.some.inj eX)
  obtain ⟨j,hj⟩ := pow_pos_ex n
  rw [hj] at bX
  obtain ⟨i,hi⟩ : ∃ i, j = i+1 := ⟨j-1,by have := Nat.one_le_two_pow (n:=n); rw [pow_succ] at hj; omega⟩
  subst hi
  have one : sequence U' V' 1 = D := by rw [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id]; exact sp.symm
  obtain ⟨R,hR⟩ : D <+: sequence U' V' (i+1+1) := one ▸ sequence_mono (by omega)
  have ne2 : R ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hR
    have := congrArg List.length hR
    simp only [sequence_step,List.length_append,sp] at this
    have e1 := congrArg List.length one
    simp only [sequence_step,List.length_append,sp] at e1
    simp at this e1
    have q := (sequence_mono (U:=U') (V:=V') (Nat.zero_le i)).length_le
    rw [sequence_zero] at q
    omega
  rw [← hR] at bX
  refine ⟨D,R,d,bX,ne2,List.length_pos_iff.mp ld,kD,fun one => ?_,_,m⟩
  obtain ⟨T,e⟩ := block_fronted kD ld
  have p4 : p = 4 := by simp only [List.length_append,s3] at fit; omega
  subst p4
  have e' : D = [nodeRow 3 4] := by
    have := congrArg List.length e
    simp only [List.length_append,List.length_singleton] at this
    refine e.symm.trans ?_
    rw [List.length_eq_zero_iff.mp (show T.length = 0 by omega),List.append_nil]
  rw [e'] at kN
  exact hasRankRaw_unique kN.rank omega_omega.2.rank

theorem Later.large (l : Later V g) (k : Block V b) (n : ℕ) : 1 < g n := by
  obtain ⟨D,R,_,h,_,nd,_,_⟩ := l.keeps k n
  exact h.large (by rw [List.length_append]; have := List.length_pos_iff.mpr nd; omega)

/-- **The first calls are large**, except at the tape of two rows. -/
theorem Later.big (l : Later V g) (k : Block V b) (ne : b ≠ (ω:O)^(ω:O)) (n : ℕ) : (ω:O)^(3:O) ≤ g n := by
  obtain ⟨D,R,_,h,nr,nd,_,one,_⟩ := l.keeps k n
  obtain ⟨d',kD',g1⟩ := block_grow h nr
  rcases D with _|⟨t,_|⟨s,D⟩⟩
  · exact absurd rfl nd
  · exact absurd (one rfl) ne
  · obtain ⟨d1,k1,g2⟩ := block_grow (U:=[t]) (V:=s::D) kD' (by simp)
    obtain ⟨d0,k0,g3⟩ := block_grow (U:=[]) (V:=[t]) k1 (by simp)
    rw [hasRankRaw_unique k0.rank unit.rank,one_mul] at g3
    have : (ω:O)^(3:O) = ω*ω*ω := by
      rw [show (3:O) = 1+1+1 by norm_num,opow_add,opow_add,opow_one]
    rw [this]
    exact (mul_le_mul_left ((mul_le_mul_left g3 ω).trans g2) ω).trans g1

/-! ## Sums `c + ω^e` with `ω^e ∣ c` -/

/-- `x = c + ω^e` is the split of the last term. -/
def LastTerm (x c e : O) : Prop := x = c+ω^e ∧ (ω:O)^e ∣ c

theorem last_exp (h : LastTerm x c e) (k : LastTerm x d q) : e ≤ q := by
  by_contra l
  rw [not_le] at l
  obtain ⟨rfl,m,rfl⟩ := h
  obtain ⟨eq,r,rfl⟩ := k
  have w : (ω:O)^q*ω ∣ ω^e*m+ω^e := by
    rw [← opow_add_one]
    have : (ω:O)^(q+1) ∣ ω^e := opow_dvd_opow _ (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt l)
    exact dvd_add (this.mul_right _) this
  obtain ⟨s,hs⟩ := w
  rw [eq,mul_assoc,← mul_add_one] at hs
  have t := mul_left_cancel₀ (opow_pos q omega0_pos).ne' hs
  rcases eq_or_ne s 0 with rfl|z
  · rw [mul_zero] at t; exact absurd t (by simp)
  · have := isSuccLimit_mul_left (a:=ω) (b:=s) isSuccLimit_omega0 (pos_iff_ne_zero.mpr z)
    rw [← t,← Order.succ_eq_add_one] at this
    exact Order.not_isSuccLimit_succ _ this

/-- The split is unique. -/
theorem LastTerm.unique (h : LastTerm x c e) (k : LastTerm x d q) : c = d ∧ e = q := by
  obtain rfl := le_antisymm (last_exp h k) (last_exp k h)
  refine ⟨?_,rfl⟩
  obtain ⟨rfl,m,rfl⟩ := h
  obtain ⟨eq,r,rfl⟩ := k
  rw [← mul_add_one,← mul_add_one] at eq
  have t := mul_left_cancel₀ (opow_pos e omega0_pos).ne' eq
  rw [← Order.succ_eq_add_one,← Order.succ_eq_add_one] at t
  rw [Order.succ_injective t]

/-! ## The value of a letter -/

theorem nat_one (j : ℕ) : ((j+1 : ℕ) : O) = 1+(j:O) := by rw [Nat.add_comm,Nat.cast_add,Nat.cast_one]

theorem quot_omega (y : O) : ω*y/ω = y := Ordinal.mul_div_cancel _ omega0_ne_zero

theorem pow_absorb (h : ω ≤ e) (m : ℕ) : ω*((ω:O)^e*(m:O)) = ω^e*(m:O) := by
  rw [← mul_assoc]
  congr 1
  nth_rw 1 [← opow_one (ω:O)]
  rw [← opow_add,one_add_of_omega0_le h]

/-- **The calls of an absorbed letter**: for a letter of rank `ω^(1+e)`, `e ≠ 0`, over `ε_a` the calls are `ε_(a+y/ω)`, `y` the calls of the letter. -/
theorem letter_seg (p : InCone (stem++(U++seg X (slot U)))) (q : InCone (stem++X)) (h : Block U (ε_ a)) (l : 0 < U.length)
    (k : Block X (ω^(1+e))) (e0 : e ≠ 0) (ev : v.ord = ω^(1+e)) (eu : u.ord = ε_ (a+ω^e)) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (a+(CNam.fs v n).ord/ω) := by
  have ee : (ω:O)^(1+e) = ω*ω^e := by rw [opow_add,opow_one]
  have e1 : (1:O) < 1+e := by
    refine lt_of_le_of_ne le_self_add fun z => e0 ?_
    have : (1:O)+0 = 1+e := by rw [add_zero]; exact z
    exact ((add_right_inj _).mp this).symm
  have big : ω < (ω:O)^(1+e) := by
    conv_lhs => rw [← opow_one (ω:O)]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr e1
  have ne : X ≠ [] := by
    rintro rfl
    exact (one_lt_omega0.trans big).ne (hasRankRaw_unique unit.rank k.rank)
  have bu : Block (U++seg X (slot U)) (ε_ (a+ω^e)) := lift_act (opow_pos e omega0_pos) (ee ▸ k) h l
  rcases later_or_first k ne with ⟨f,L⟩|⟨d,L⟩
  · rw [((L.seg h l k).call n).name p bu eu,(L.call n).name q k ev]
    have lg := L.large k n
    obtain ⟨D,_,_,_,_,r⟩ := L
    obtain ⟨X',eX,bX⟩ := r n
    rcases block_split bX with z|⟨y,yp,z⟩
    · exact absurd z lg.ne'
    · rw [z,phi_mul yp,quot_omega]
  · obtain ⟨D,m,bD⟩ := L
    have rk : (ω:O)^(1+e) = d*ω := hasRankRaw_unique (m.block k).rank bD.first.rank
    rcases block_split bD with z|⟨y,yp,z⟩
    · rw [z,one_mul] at rk; exact absurd rk big.ne'
    · subst z
      have L : First X (ω*y) := ⟨D,m,bD⟩
      rw [((L.seg yp h l k).call n).name p bu eu,(First.callAt L n).name q (by rw [ev]; exact k.rank),mul_assoc,quot_omega]

/-- **The calls of a power above `ω^ω` are at least `ω^ω`**, and `ω·y = y` for them. -/
theorem calls_high (q : InCone (stem++X)) (k : Block X (ω^e)) (l : ω < e) (ev : v.ord = ω^e) (n : ℕ) :
    ω*(CNam.fs v n).ord = (CNam.fs v n).ord := by
  have big : ω < (ω:O)^e := (right_le_opow _ one_lt_omega0).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr l)
  have ne : X ≠ [] := by
    rintro rfl
    exact (one_lt_omega0.trans big).ne (hasRankRaw_unique unit.rank k.rank)
  rcases later_or_first k ne with ⟨f,L⟩|⟨d,L⟩
  · have hf := (L.call n).name q k ev
    obtain ⟨D,_,_,_,_,r⟩ := id L
    obtain ⟨X',eX,bX⟩ := r n
    obtain ⟨s,hs⟩ := block_pow bX
    rw [hf,hs]
    have big := L.big k (fun z => l.ne' ((opow_right_inj one_lt_omega0).mp z)) n
    obtain ⟨w,hw⟩ := CNam.ord_onto (x:=(ω:O)^(ω:O)) (((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans (ev ▸ v.ord_lt))
    have ge : (ω:O)^(ω:O) ≤ f n := by
      by_contra lt
      rw [not_le] at lt
      have b := CNam.le_ord.mp (CNam.bachmann (u:=v) (v:=w) (n:=n) (CNam.lt_ord.mpr (by rw [hf,hw]; exact lt))
        (CNam.lt_ord.mpr (by rw [ev,hw]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr l)) 0)
      rw [hf,CNam.fs_pow_lim (omega0_lt_epsilon 0) isSuccLimit_omega0 hw] at b
      have := big.trans b
      have s0 := S0_one 0
      rw [opow_one] at s0
      rw [s0,opow_le_opow_iff_right one_lt_omega0] at this
      norm_num at this
    rw [hs] at ge
    have := pow_absorb ((opow_le_opow_iff_right one_lt_omega0).mp ge) 1
    rwa [Nat.cast_one,mul_one] at this
  · obtain ⟨D,m,bD⟩ := id L
    have rk : (ω:O)^e = d*ω := hasRankRaw_unique (m.block k).rank bD.first.rank
    obtain ⟨s,rfl⟩ := block_pow bD
    rw [← opow_add_one] at rk
    obtain rfl := (opow_right_inj one_lt_omega0).mp rk
    rw [(First.callAt L n).name q (by rw [ev]; exact k.rank)]
    exact pow_absorb (by rw [← Order.succ_eq_add_one] at l; exact Order.lt_succ_iff.mp l) _

/-- **The value at a letter, in terms of the sequence of `ω^e`**, `e ≠ ω`. -/
theorem quot_keep (q : InCone (stem++X)) (k : Block X (ω^(1+e))) (e0 : e ≠ 0) (ne : e ≠ ω) (ev : v.ord = ω^(1+e)) (ew : w.ord = ω^e) (n : ℕ) :
    (CNam.fs v n).ord/ω = (CNam.fs w n).ord := by
  rcases lt_or_ge e ω with l|l
  · obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=m) (by rintro rfl; exact e0 rfl)
    have key : ∀ (i : ℕ) (z : CNam), z.ord = (ω:O)^((i+1 : ℕ) : O) → (CNam.fs z n).ord = ω^(i:O)*((2^(n+1) : ℕ) : O) := by
      intro i z hz
      obtain ⟨p,hp⟩ := CNam.ord_onto (x:=(ω:O)^(i:O)) (((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast Nat.lt_succ_self i)).trans (hz ▸ z.ord_lt))
      obtain rfl : z = p.mulW := CNam.ord_inj (by rw [CNam.ord_mulW,hz,hp,Nat.cast_succ,opow_add_one])
      rw [CNam.fs_mulW_indec (CNam.indec_pow.mpr ⟨_,hp⟩),CNam.ord_nsmul,hp]
    rw [key (j+1) v (by rw [ev,← nat_one]),key j w ew]
    have : (ω:O)^((j+1 : ℕ) : O) = ω*ω^(j:O) := by
      rw [nat_one j,opow_add,opow_one]
    rw [this,mul_assoc,quot_omega]
  · rw [one_add_of_omega0_le l] at k ev
    obtain rfl : v = w := CNam.ord_inj (ev.trans ew.symm)
    have h := calls_high q k (lt_of_le_of_ne l (Ne.symm ne)) ev n
    conv_lhs => rw [← h]
    exact quot_omega _

/-- At `e = ω` one power is lost. -/
theorem quot_drop (ev : v.ord = ω^(1+(ω:O))) (n : ℕ) : (CNam.fs v n).ord/ω = ω^((2^(n+1)-1 : ℕ) : O) := by
  rw [one_add_of_omega0_le le_rfl] at ev
  have s := S0_one n
  rw [opow_one] at s
  rw [CNam.fs_pow_lim (omega0_lt_epsilon 0) isSuccLimit_omega0 ev,s]
  obtain ⟨j,hj⟩ := pow_pos_ex n
  rw [hj,Nat.add_sub_cancel,nat_one j,opow_add,opow_one,quot_omega]

/-! ## The last letter -/

theorem last_seg : ∀ (x : O), x ≠ 0 → ∀ {B : Pat} {b : O}, Block B (ω*b) → x ≤ b → ∀ {U : Pat} {a : O}, Block U (ε_ a) → 0 < U.length →
    ∃ (U' X : Pat) (c e : O), Block U' (ε_ (a+c)) ∧ 0 < U'.length ∧ Block X (ω^(1+e)) ∧ InPlace B X ∧ LastTerm x c e ∧
      InPlace (U++seg B (slot U)) (U'++seg X (slot U')) := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro nz B b hB l U a hU lU
    have pw : ∀ y : O, ω*(ω:O)^y = ω^(1+y) := fun y => by rw [opow_add,opow_one]
    rcases l.eq_or_lt with rfl|l
    · obtain ⟨s,hs⟩ := block_pow hB
      have s1 : 1 ≤ s := by
        refine Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ?_)
        rintro rfl
        rw [opow_zero] at hs
        exact absurd hs (one_lt_omega0.trans_le (Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr nz))).ne'
      obtain ⟨y,rfl⟩ : ∃ y, s = 1+y := ⟨s-1,(Ordinal.add_sub_cancel_of_le s1).symm⟩
      have xe : x = ω^y := by
        rw [← pw] at hs
        have := congrArg (·/ω) hs
        simpa only [quot_omega] using this
      exact ⟨U,B,0,y,by rwa [add_zero],lU,hs ▸ hB,.refl _,⟨by rw [zero_add]; exact xe,dvd_zero _⟩,.refl _⟩
    set q : O := (ω:O)^(Ordinal.log ω x) with hq
    have q0 : q ≠ 0 := (opow_pos _ omega0_pos).ne'
    have qx : q ≤ x := opow_log_le_self _ nz
    have qb : (ω:O)^(1+Ordinal.log ω x) < ω*b := by
      rw [← pw]; exact (mul_lt_mul_iff_right₀ omega0_pos).mpr (qx.trans_lt l)
    obtain ⟨X,hX,dX⟩ := carries hB qb
    have hX' : Block X (ω*q) := pw _ ▸ hX
    obtain ⟨k,r⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have eq : q*(k:O)+x%q = x := by rw [← r]; exact Ordinal.div_add_mod x q
    by_cases z : x%q = 0
    · have k0 : k ≠ 0 := by rintro rfl; rw [z] at eq; exact nz (by rw [← eq]; simp)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
      obtain ⟨p,m,d⟩ := digit hU lU hB (pos_iff_ne_zero.mpr q0) hX' dX j
      refine ⟨_,X,q*(j:O),_,p,m,hX,dX.forget,⟨?_,dvd_mul_right _ _⟩,d⟩
      rw [z,add_zero] at eq
      rw [← hq,← mul_add_one,← Nat.cast_succ]; exact eq.symm
    · obtain ⟨p,m,d⟩ := digit hU lU hB (pos_iff_ne_zero.mpr q0) hX' dX k
      have lt : x%q < q := Ordinal.mod_lt x q0
      obtain ⟨U',Y,c,e,h1,h2,h3,h4,⟨h5,h6⟩,h7⟩ := ih (x%q) (lt.trans_le qx) z hX' lt.le p m
      refine ⟨U',Y,q*(k:O)+c,e,by rw [← add_assoc]; exact h1,h2,h3,dX.forget.trans h4,⟨by rw [add_assoc,← h5]; exact eq.symm,?_⟩,d.trans h7⟩
      have le : (ω:O)^e ≤ q := (le_add_self.trans_eq h5.symm).trans lt.le
      have : (ω:O)^e ∣ q := opow_dvd_opow _ ((opow_le_opow_iff_right one_lt_omega0).mp le)
      exact dvd_add (this.mul_right _) h6

/-! ## The law of an absorbed base -/

/-- The hypotheses: a base of rank `ε_a`, a block `B` of rank `ω·b`, and the base with this absorbed letter in a chain cone. -/
structure SegFrame (U : Pat) (a : O) (B : Pat) (b : O) : Prop where
  base : Block U (ε_ a)
  len : 0 < U.length
  room : Block B (ω*b)
  cone : InCone (stem++(U++seg B (slot U)))
  low : InCone (stem++B)

theorem SegFrame.top (h : SegFrame U a B b) (b0 : b ≠ 0) : Block (U++seg B (slot U)) (ε_ (a+b)) := lift_act (pos_iff_ne_zero.mpr b0) h.room h.base h.len

/-- The letter at the end of an index. -/
theorem SegFrame.letter (h : SegFrame U a B b) (x0 : x ≠ 0) (le : x ≤ b) :
    ∃ U' X c e, Block U' (ε_ (a+c)) ∧ 0 < U'.length ∧ Block X (ω^(1+e)) ∧ LastTerm x c e ∧ InCone (stem++X) ∧ InCone (stem++(U'++seg X (slot U'))) := by
  obtain ⟨U',X,c,e,h1,h2,h3,h4,h5,h6⟩ := last_seg x x0 h.room le h.base h.len
  exact ⟨U',X,c,e,h1,h2,h3,h5,h.low.place h.room h4,h.cone.place (h.top fun z => x0 (le_antisymm (z ▸ le) zero_le)) h6⟩

/-- The names used in the law. -/
theorem names_for (lt : x < height εF) (t : LastTerm x c e) : ∃ v w : CNam, v.ord = ω^(1+e) ∧ w.ord = ω^e := by
  have le : (ω:O)^e ≤ x := le_add_self.trans_eq t.1.symm
  obtain ⟨w,hw⟩ := CNam.ord_onto (x:=ω^e) (le.trans_lt lt)
  obtain ⟨v,hv⟩ := CNam.ord_onto (x:=ω^(1+e)) (by
    rw [opow_add,opow_one]
    exact height_mul (((omega0_lt_epsilon 0).trans (low_lt_core 0)).trans core_low) (le.trans_lt lt))
  exact ⟨v,w,hv,hw⟩

theorem height_low (h : ε_ (a+x) < height εF) : x < height εF :=
  (le_add_self.trans epsilon_jump.normal.strictMono.le_apply).trans_lt h

theorem last_lim (e0 : e ≠ 0) : 1 < (ω:O)^e := one_lt_opow.mpr ⟨one_lt_omega0,e0⟩

/-- The name at a letter. -/
theorem SegFrame.value (h : SegFrame U a B b) (x0 : x ≠ 0) (le : x ≤ b) (t : LastTerm x c e) (e0 : e ≠ 0)
    (eu : u.ord = ε_ (a+x)) (ev : v.ord = ω^(1+e)) (n : ℕ) : (CNam.fs u n).ord = ε_ (a+(c+(CNam.fs v n).ord/ω)) ∧
      ∃ X, Block X (ω^(1+e)) ∧ InCone (stem++X) := by
  obtain ⟨U',X,c',e',h1,h2,h3,h4,h5,h6⟩ := h.letter x0 le
  obtain ⟨rfl,rfl⟩ := t.unique h4
  refine ⟨?_,X,h3,h5⟩
  rw [letter_seg h6 h5 h1 h2 h3 e0 ev (by rw [eu,t.1,add_assoc]) n,add_assoc]

/-- **The law at limits**: `ε_(a+x)[n] = ε_(a+x[n])`, if the last term of `x` is not `ω^ω`. -/
theorem SegFrame.keep (h : SegFrame U a B b) (le : x ≤ b) (t : LastTerm x c e) (e0 : e ≠ 0) (ne : e ≠ ω)
    (ew : w.ord = x) (eu : u.ord = ε_ (a+x)) (n : ℕ) : (CNam.fs u n).ord = ε_ (a+(CNam.fs w n).ord) := by
  have x0 : x ≠ 0 := by
    rintro rfl; exact (lt_of_lt_of_le (opow_pos e omega0_pos) le_add_self).ne' t.1.symm
  obtain ⟨v,p,hv,hp⟩ := names_for (ew ▸ w.ord_lt) t
  obtain ⟨r,X,hX,q⟩ := h.value x0 le t e0 eu hv n
  rw [r,quot_keep q hX e0 ne hv hp n,fs_split (ew.trans t.1) t.2 (last_lim e0) hp n]

/-- **The exception**: `ε_(a+c+ω^ω)[n] = ε_(a+c+ω^(N-1))`, one power less than `(c+ω^ω)[n] = c+ω^N`. -/
theorem SegFrame.drop (h : SegFrame U a B b) (le : x ≤ b) (t : LastTerm x c ω) (eu : u.ord = ε_ (a+x)) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (a+(c+ω^((2^(n+1)-1 : ℕ) : O))) := by
  have x0 : x ≠ 0 := by
    rintro rfl; exact (lt_of_lt_of_le (opow_pos ω omega0_pos) le_add_self).ne' t.1.symm
  obtain ⟨v,p,hv,hp⟩ := names_for (height_low (eu ▸ u.ord_lt)) t
  rw [(h.value x0 le t omega0_ne_zero eu hv n).1,quot_drop hv n]

theorem drop_value (t : LastTerm x c ω) (ew : w.ord = x) (n : ℕ) : (CNam.fs w n).ord = c+ω^((2^(n+1) : ℕ) : O) := by
  obtain ⟨v,p,hv,hp⟩ := names_for (ew ▸ w.ord_lt) t
  have s := S0_one n
  rw [opow_one] at s
  rw [fs_split (ew.trans t.1) t.2 (last_lim omega0_ne_zero) hp n,CNam.fs_pow_lim (omega0_lt_epsilon 0) isSuccLimit_omega0 hp,s]

/-- **The law at successors**: a tower of `N+1` powers of ω with top `ε_(a+y)·2`. -/
theorem SegFrame.succ (h : SegFrame U a B b) (le : y+1 ≤ b) (eu : u.ord = ε_ (a+y+1)) (n : ℕ) :
    (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ (a+y)*2) := by
  obtain ⟨U',X,c,e,h1,h2,h3,h4,h5,h6⟩ := h.letter (x:=y+1) (by rw [← Order.succ_eq_add_one]; exact Order.succ_ne_bot _) le
  obtain ⟨rfl,rfl⟩ := h4.unique (d:=y) (q:=0) ⟨by rw [opow_zero],by rw [opow_zero]; exact one_dvd _⟩
  rw [add_zero,opow_one] at h3
  have ne : 0 < X.length := by
    by_contra z
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos z)
    exact one_lt_omega0.ne (hasRankRaw_unique unit.rank h3.rank)
  obtain ⟨R,hR⟩ := block_fronted h3 ne
  have R0 : R = [] := by
    by_contra nr
    obtain ⟨d,kd,g⟩ := block_grow (hR ▸ h3) nr
    rw [hasRankRaw_unique kd.rank atom_block.rank] at g
    exact absurd g (not_le.mpr (by conv_lhs => rw [← mul_one ω]
                                   exact (mul_lt_mul_iff_right₀ omega0_pos).mpr one_lt_omega0))
  subst R0
  obtain rfl := hR
  rw [List.append_nil,segment_atom _ (slot_gt h2)] at h6
  have bu := (eps_calls h1 h2)
  have ru := h1.next
  rw [LogicUnity.CrossRepo.RoadCrossRoot.Compose.advance_step] at ru
  exact (bu.call n).name h6 ru eu

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.SegFrame.keep
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.SegFrame.drop
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.SegFrame.succ

import LogicUnity.CrossRepo.RoadCrossRootWqoEname
import LogicUnity.CrossRepo.RoadCrossRootWqoEwide

/-!
# CROSS-ROOT: calls outside the classes, and examples

`RankP`: the ranks of the class of the descriptions (`OrdP`); `RankW`: the ranks of the wide class `OrdW`.
* **`seed_out`**: from some number on the calls of the tape of the seed `C` have ranks between `ε_(ε₀)` and `C`; there `OrdW` has no rank. This is where `seqE` gives no answer.
* **`core_om`**: `ε_(C+ω)` is a rank of `OrdP`; its calls `ε_(C+N)` are ranks of `OrdW`, but not of `OrdP`.
* **`point_om`**: `S_0(C,C,ω)` is a rank of `OrdP`; its calls `S_0(C,C,N)` are no ranks of `OrdW`. The answer of the program is a term all the same.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open Wide (RankW Tm attA attT digT small_iff large_iff rankW_eps rankW_clo Sums ordW_ranks nf_atom vat)
open Order (IsSuccLimit)
variable {w : Expr} {s : Cnf} {t : Te Ix} {n : ℕ} {x : O} {P : Pat}

/-! ## No ranks of `OrdW` between `ε_(ε₀)` and the seed -/

theorem e0_add {a b : O} {e : O} (ha : a < ε_ e) (hb : b < ε_ e) : a+b < ε_ e := by
  have p := isPrincipal_add_omega0_opow (ε_ e)
  rw [omega0_opow_epsilon] at p
  exact p ha hb
theorem e0_pow {a e : O} (ha : a < ε_ e) : (ω:O)^a < ε_ e := by
  rw [← omega0_opow_epsilon e]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr ha

theorem index_small : ∀ {c : Tm}, c.Nf → digT c = true → c.val < coreBound → c.val < ε₀
  | .z, _, _, _ => by rw [Tm.val]; exact epsilon_pos 0
  | .pw e r, h, k, l => by
    rw [digT,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true] at k
    rw [Tm.val] at l ⊢
    have le : e.val < coreBound := ((right_le_opow _ one_lt_omega0).trans le_self_add).trans_lt l
    have he : e.val < ε₀ := (small_iff h.1).mp (k.1.2.resolve_right fun q => absurd le (not_lt.mpr ((large_iff h.1).mp q)))
    exact e0_add (e0_pow he) (index_small h.2.1 k.2 (le_add_self.trans_lt l))
  | .at a r, h, k, l => by
    rw [digT,Bool.and_eq_true,Bool.and_eq_true] at k
    rw [Tm.val] at l
    have := (large_iff (nf_atom h.1)).mp k.1.2
    rw [vat] at this
    exact absurd (le_self_add.trans_lt l) (not_lt.mpr this)

theorem low_val : ∀ {t : Tm}, t.Nf → attT t = true → t.val < coreBound → t.val < ε_ (ε₀:O)
  | .z, _, _, _ => by rw [Tm.val]; exact epsilon_pos _
  | .pw e r, h, k, l => by
    rw [attT,Bool.and_eq_true] at k
    rw [Tm.val] at l ⊢
    have le : e.val < coreBound := ((right_le_opow _ one_lt_omega0).trans le_self_add).trans_lt l
    exact e0_add (e0_pow (low_val h.1 k.1 le)) (low_val h.2.1 k.2 (le_add_self.trans_lt l))
  | .at a r, h, k, l => by
    rw [attT,Bool.and_eq_true] at k
    rw [Tm.val] at l ⊢
    have la : a.val < coreBound := le_self_add.trans_lt l
    refine e0_add ?_ (low_val h.2.1 k.2 (le_add_self.trans_lt l))
    cases a with
    | sd => rw [Wide.At.val] at la; exact absurd la (lt_irrefl _)
    | mv i p q c => exact absurd ((h.1.2.2.2.1.trans (Wide.At.mv_gt i p q c).le).trans_lt la) (lt_irrefl _)
    | ix c =>
      rw [attA] at k
      rw [Wide.At.ix_fix] at la ⊢
      exact epsilon_jump.normal.strictMono (index_small h.1.1 k.1 ((epsilon_jump.normal.strictMono.le_apply).trans_lt la))

/-- **`OrdW` has no rank from `ε_(ε₀)` up to the seed.** -/
theorem gap_core (h : RankW x) (l : x < coreBound) : x < ε_ (ε₀:O) := by
  obtain ⟨t,n,k,rfl⟩ := ordW_ranks.mp h
  exact low_val n k l

theorem gap_nonempty : ε_ (ε₀:O) < coreBound := by
  have h : (ε₀:O) < coreBound := by have := low_lt_core 0; exact this
  exact (epsilon_jump.normal.strictMono h).trans_eq core_epsilon

/-- **The calls of the seed.** From some number on their ranks are no ranks of `OrdW`. -/
theorem seed_out : ∃ N, ∀ n, N ≤ n → ∀ x, CallAt (stem++factorRows) n x → x < coreBound ∧ ε_ (ε₀:O) < x ∧ ¬ RankW x := by
  obtain ⟨u,hu⟩ := CNam.ord_onto (x:=coreBound) (Wide.rankW_height rankW_clo.seed)
  obtain ⟨v,hv⟩ := CNam.ord_onto (x:=ε_ (ε₀:O)) (gap_nonempty.trans (Wide.rankW_height rankW_clo.seed))
  have l : IsSuccLimit u.ord := by rw [hu,← core_power]; exact isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans strong).ne'
  have k : u.kindC = .limit := (u.kindC_spec _).mpr l
  obtain ⟨N,hN⟩ := CNam.fs_cofinal k (v:=v) (CNam.lt_ord.mpr (by rw [hu,hv]; exact gap_nonempty))
  refine ⟨N,fun n le x c => ?_⟩
  have e := c.name (u:=u) factor_cone (by rw [hu]; exact factor_block.rank)
  have a : x < coreBound := by
    rw [← e,← hu]; exact CNam.lt_ord.mp (CNam.fs_lt (CNam.limit_iff.mp k).1 n)
  have b : ε_ (ε₀:O) < x := by
    rw [← e,← hv]; exact CNam.lt_ord.mp (hN.trans_le (CNam.fs_mono u le))
  exact ⟨a,b,fun r => absurd (gap_core r a) (not_lt.mpr b.le)⟩

/-! ## `ε_(C+ω)` -/

def oneN : NONote := ⟨.oadd 0 1 0,inferInstance⟩
theorem one_repr : oneN.repr = 1 := by show ω^(0:O)*((1:ℕ):O)+0 = 1; simp

/-- `ε_(C+ω)`. -/
def coreOm : Desc := .idx [(some .seed,0),(none,oneN)]
theorem coreOm_ok : coreOm.Ok := (Tool.okD_iff _).mp (by decide +kernel)

theorem copies_val (k : ℕ) : cnfVal εF ((some .seed,0)::List.replicate k (none,0)) = coreBound+(k:O) := by
  rw [cnfVal_cons,sum_copies,optExp,optExp,show (0:NONote).repr = 0 from rfl,add_zero,opow_zero,one_mul,Expr.val,core_power]

theorem coreOm_rank : coreOm.rank = ε_ (coreBound+ω) := by
  rw [coreOm,Desc.rank,cnfVal_cons,sum_single,optExp,optExp,show (0:NONote).repr = 0 from rfl,add_zero,one_repr,opow_one,Expr.val,core_power]

theorem coreOm_calls (n : ℕ) : CallAt (stem++tapeW coreOm) n (ε_ (coreBound+((2^(n+1) : ℕ) : O))) := by
  have h : seqS coreOm.sum n = .new ((some .seed,0)::List.replicate (2^(n+1)) (none,0)) := rfl
  have := (idx_new h).callAt
  rwa [copies_val] at this

theorem plain_clean (k : ℕ) : cnfSorted εF ((some .seed,0)::List.replicate k (none,0)) ∧ CleanSum εF ((some .seed,0)::List.replicate k (none,0)) := by
  have a : ∀ k : ℕ, Tool.okS (List.replicate k (none,0)) = true := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,Tool.okS]; exact ih
  have c : ∀ k : ℕ, cnfChain εF (List.replicate k (none,0)) := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih => cases k with
      | zero => trivial
      | succ k => exact ⟨le_rfl,ih⟩
  have b : Tool.okS ((some .seed,0)::List.replicate k (none,0)) = true := by rw [Tool.okS,a k]; rfl
  obtain ⟨u,v⟩ := (Tool.okS_iff _).mp b
  refine ⟨⟨u,?_⟩,v⟩
  cases k with
  | zero => trivial
  | succ k => exact ⟨zero_le,c (k+1)⟩

theorem succ_outP {k : ℕ} (pos : 0 < k) : ¬ RankP (ε_ (coreBound+(k:O))) := by
  intro h
  obtain ⟨D,ok,_,e⟩ := rankP_fix h (omega0_opow_epsilon _)
  cases D with
  | low f =>
    have := epsilon_jump.normal.strictMono.injective e
    exact absurd (this ▸ nonote_repr_lt_coreBound f) (not_lt.mpr le_self_add)
  | idx c =>
    have q : coreBound+(k:O) = cnfVal εF c := epsilon_jump.normal.strictMono.injective e
    rw [← copies_val] at q
    obtain ⟨g,p,_⟩ := ok
    obtain ⟨a,b⟩ := plain_clean k
    have := (unique_pair epsilon_jump _).2 _ c (Nat.lt_succ_self _) b g.clean a g.sorted q
    have m : ((none,0) : Option Expr × NONote) ∈ c := by
      rw [← this]; exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨pos.ne',rfl⟩)
    exact lt_irrefl _ (p 0 m)

theorem succ_inW (k : ℕ) : RankW (ε_ (coreBound+(k:O))) := by
  have z : ∀ k : ℕ, Sums RankW (k:O) := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]; exact .zero
    | succ k ih =>
      have := Sums.add rankW_clo.zero (.inl (epsilon_pos 0)) ih
      rwa [opow_zero,← Nat.cast_one,← Nat.cast_add,Nat.add_comm] at this
  have := Sums.add rankW_clo.seed (.inr le_rfl) (z k)
  rw [core_power] at this
  exact rankW_clo.index _ this

/-- **Calls that leave the class of the descriptions but not the wide class.** -/
theorem core_om (n : ℕ) : (coreOm.Ok ∧ HasRankRaw (stem++tapeW coreOm) (ε_ (coreBound+ω))) ∧
    CallAt (stem++tapeW coreOm) n (ε_ (coreBound+((2^(n+1) : ℕ) : O))) ∧
    RankW (ε_ (coreBound+((2^(n+1) : ℕ) : O))) ∧ ¬ RankP (ε_ (coreBound+((2^(n+1) : ℕ) : O))) :=
  ⟨⟨coreOm_ok,coreOm_rank ▸ (tapeW_reads coreOm_ok).block.rank⟩,coreOm_calls n,succ_inW _,succ_outP (Nat.two_pow_pos _)⟩

/-! ## `S_0(C,C,ω)` -/

/-- `S_0(C,C,ω)`. -/
def pointOm : Expr := .move 0 .seed .seed [(none,oneN)]
theorem pointOm_ok : (pureD pointOm).Ok := (Tool.okD_iff _).mp (by decide +kernel)

theorem pointOm_rank : (pureD pointOm).rank = sectionAfter εF coreBound coreBound ω := by
  rw [pureD_rank,pointOm,Expr.val,Expr.val,sum_single,optExp,one_repr,opow_one]; rfl

theorem pointOm_call (n : ℕ) : seqE pointOm n = some (.move 0 .seed .seed (List.replicate (2^(n+1)) (none,0))) := rfl

theorem point_val (k : ℕ) : (Expr.move 0 .seed .seed (List.replicate k (none,0))).val εF = sectionAfter εF coreBound coreBound (k:O) := by
  rw [Expr.val,Expr.val,sum_copies,optExp,show (0:NONote).repr = 0 from rfl,opow_zero,one_mul]; rfl

/-- **The points `S_0(C,C,k)`, `0 < k`, are no ranks of `OrdW`.** -/
theorem point_outW {k : ℕ} (pos : 0 < k) : ¬ RankW (sectionAfter εF coreBound coreBound (k:O)) := by
  intro h
  obtain ⟨nk,vk⟩ := Wide.natT_spec k
  have gt : coreBound < sectionAfter εF coreBound coreBound (k:O) := by
    have := seed_lt epsilon_jump 0 .seed .seed (List.replicate k (none,0))
    rw [← point_val k]; exact this
  have ev : (Wide.At.mv 0 .sd .sd (Wide.natT k)).val = sectionAfter εF coreBound coreBound (k:O) := by
    rw [Wide.At.val,Wide.At.val,vk]; rfl
  have nf : (Wide.At.mv 0 .sd .sd (Wide.natT k)).Nf := by
    rw [Wide.At.Nf,Wide.At.val,vk]
    exact ⟨trivial,trivial,nk,le_rfl,gt,((natCast_lt_omega0 k).trans ((omega0_lt_epsilon 0).trans ((low_lt_core 0)))).trans gt⟩
  rw [← ev] at h
  have a := (Wide.att_iff (nf_atom nf)).mpr (by rw [vat]; exact h)
  rw [attT,attA,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at a
  have b := (Bool.and_eq_true _ _ ▸ a.1.2).2
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ne : Wide.natT (j+1) ≠ .z := by
    intro q; rw [q,Wide.Tm.val] at vk; exact absurd vk.symm (by exact_mod_cast Nat.succ_ne_zero j)
  rw [if_neg ne,bne_iff_ne,ne_eq,Wide.cmpT_lt nk Wide.om_spec.1,Wide.om_spec.2,vk] at b
  exact b (natCast_lt_omega0 _)

/-- **Calls that leave the wide class.** The program gives them as terms. -/
theorem point_om (n : ℕ) : ((pureD pointOm).Ok ∧ HasRankRaw (stem++blkW pointOm) (sectionAfter εF coreBound coreBound ω)) ∧
    CallAt (stem++blkW pointOm) n (sectionAfter εF coreBound coreBound ((2^(n+1) : ℕ) : O)) ∧
    ¬ RankW (sectionAfter εF coreBound coreBound ((2^(n+1) : ℕ) : O)) :=
  ⟨⟨pointOm_ok,by rw [← pointOm_rank,pureD_rank]; exact (blkW_block _).1.rank⟩,
    by have := (seqE_call _ n (pointOm_call n)).callAt; rwa [point_val] at this,point_outW (Nat.two_pow_pos _)⟩

/-! ## The program in the kernel -/

/-- The first point of a step whose coefficient has answers: `S_0(C,S_0(C,C,ω),0)[0] = S_0(C,S_0(C,C,2),0)`. -/
example : seqE (.move 0 .seed pointOm []) 0 = some (.move 0 .seed (.move 0 .seed .seed [(none,0),(none,0)]) []) := rfl
/-- The next point: `S_0(C,q,1)[0] = S_0(C,q[0],S_0(C,q,0)+1)`. -/
example : seqE (.move 0 .seed pointOm [(none,0)]) 0 =
    some (.move 0 .seed (.move 0 .seed .seed [(none,0),(none,0)]) [(some (.move 0 .seed pointOm []),0),(none,0)]) := rfl
/-- No answer for the seed and for `S_0(C,C,0)`, whatever `n` is. -/
example : toSeed .seed = true ∧ toSeed (.move 0 .seed .seed []) = true ∧ toSeed pointOm = false := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.core_om
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.point_om

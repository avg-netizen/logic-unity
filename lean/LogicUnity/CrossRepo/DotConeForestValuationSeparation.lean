import LogicUnity.CrossRepo.DotConeForestValuationRank

/-! The point-dependent lower valuation cannot be turned into an exact
valuation, even for the new donor constructor. One literal positive E
branch overshoots it uniformly in the number of pending donors. -/
namespace LogicUnity.CrossRepo.DotConeForestValuationSeparation

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_one)
open LogicUnity.CrossRepo DeepStem DotConeForest DotConeForestValue
open LogicUnity.CrossRepo.DeepRequestsValue (Val pStem pchain pchain_zero pchain_succ)
open LogicUnity.CrossRepo.DeepRequestsBound (twice_le Delta_twice Delta_good Good deepStem_good)
open LogicUnity.CrossRepo.DeepRequestsLimit (Reg Delta_reg deepStem_reg)
open scoped Ordinal

noncomputable def inc (n : ℕ) (x : O) : O := donorOp n x - x

private theorem sub_strict {x a b : O} (h : x≤a) (l : a<b) : a-x<b-x := by
  by_contra! q
  have le := (isNormal_add_right x).monotone q
  rw [Ordinal.add_sub_cancel_of_le h,Ordinal.add_sub_cancel_of_le (h.trans l.le)] at le
  exact l.not_ge le

private theorem strict_increment {A : O→O} (a : StrictMono A) {g : Op} (G : Reg g) :
    StrictMono (fun s=>deepStem (A s) Delta 0 g s-s) := by
  intro x y xy
  have rs := deepStem_reg (A x) Delta_reg (raises_B 0) 0 g G
  exact (rs.2.2 xy.le).trans_lt (sub_strict ((rs.1.1 y).le)
    (stem_strict (raises_B 0) 0 G.1.1 y (a xy)))

theorem increment_strict (n : ℕ) : StrictMono (inc (n+1)) := by
  induction n with
  | zero =>
    exact strict_increment (isNormal_opow one_lt_omega0).strictMono DeepRequestsLimit.reg_action
  | succ n ih =>
    exact strict_increment ih (donor_reg (n+1))

private theorem sep_general {A : O→O} (a : StrictMono A) {g : Op} (hg : Good g) :
    deepStem (A 0+1) Delta 0 g 0 < pchain A Delta (fun _=>0) 1 g 0 := by
  let X := pStem A Delta (fun _=>0)
  have hD : Raises Delta := raises_B 0
  have hX : Raises X := DeepRequestsValue.pStem_raises A hD _
  have hXg : Exp (X g) := fun x=>(hg.1 x).trans (hX g hg.1 x)
  have c1 : X (X g) 0≤pchain A Delta (fun _=>0) 1 g 0 := by
    rw [pchain_succ,pchain_zero]
    exact twice_le (A 0) hX 0 hg.1 0
  have c2 : X g (X g 0)≤X (X g) 0 := by
    have d := Delta_twice hXg 0
    have e : Delta (X g) 0≤X (X g) 0 := by
      change Delta (X g) 0≤deepStem (A 0) Delta 0 (X g) 0
      have h0 := stem_mono hD 0 hXg 0 (A 0) zero_le
      rw [deepStem_zero] at h0
      refine le_trans ?_ h0
      change Delta (X g) 0≤LogicUnity.Lanes.AstraA2.Operators.it Delta (ω^(0+ω^(0:O))) (X g) 0
      have h1 := (it_strict hD hXg 0).monotone
        (Order.one_le_iff_pos.2 (opow_pos (0+ω^(0:O)) omega0_pos))
      rwa [iter_one] at h1
    exact d.trans e
  let t := X g 0
  have g0 : 1≤g 0 := Order.one_le_iff_pos.2 (hg.1 0)
  have pos : 1<t := g0.trans_lt (hX g hg.1 0)
  have two : (2:O)≤t := by
    rw [show (2:O)=1+1 by norm_num]
    exact Order.add_one_le_of_lt pos
  have big : A 0+1<A t := by
    have a01 : A 0<A 1 := a zero_lt_one
    have a12 : A 1<A 2 := a (by norm_num)
    exact ((Order.add_one_le_of_lt a01).trans_lt a12).trans_le (a.monotone two)
  have c3 : deepStem (A 0+1) Delta 0 g t < X g t := stem_strict hD 0 hg.1 t big
  have c4 : deepStem (A 0+1) Delta 0 g 0≤deepStem (A 0+1) Delta 0 g t :=
    (deepStem_good _ Delta_good hD 0 g hg).2 zero_le
  exact (c4.trans_lt c3).trans_le (c2.trans c1)

def wrap (n : ℕ) (b : Body) : Roots :=
  .node .nil (.node .nil (.unit .nil (.mark (.pending (n+1)) b)))
def localUnit (n : ℕ) : Items := .unit .nil (.pending (n+1))
def stuck (n : ℕ) : Roots := wrap n (.copy .nil (.node (localUnit n) .nil))
def kids (n m : ℕ) : Roots :=
  wrap n (Term.rep (fun b=>.copy b (localUnit n)) (2^m) .nil)

theorem stuck_lim (n : ℕ) : Term.Lim (stuck n) (kids n) :=
  .node (.node (.unit (.mark (.copyLeaf .nil _))))

theorem stuck_ok (n : ℕ) : (stuck n).Ok Top 0 := by cases n <;> trivial

theorem actual_limit (n m : ℕ) : Raw.case (stuck n).rows=.limit ∧
    E (stuck n).rows m=some (kids n m).rows := by
  have h := positive_or_zero_limit (stuck_lim n) (stuck_ok n)
  exact ⟨h.1,(h.2 m).1⟩

private theorem wrap_val (n : ℕ) (b : Body) :
    rootValue (wrap n b)=ω^ω^((ev b []).act (donorOp (n+1)) 0) := by
  change (0:O)+ω^((0:O)+ω^((ev b []).act ((ev (Term.pending (n+1)) []).op) 0))=_
  rw [ev_pending,zero_add,zero_add]

private theorem local_inc (n : ℕ) : incr (localUnit n) []=inc (n+1) := by
  funext s
  change (ev (Term.pending (n+1)) [s]).op s-s=_
  rw [ev_pending]
  rfl

theorem gap_at_positive_child (n : ℕ) : rootValue (stuck n)<rootValue (kids n 1) := by
  let g := donorOp (n+1)
  have sep := sep_general (increment_strict n) ((donor_reg (n+1)).1)
  unfold stuck kids
  rw [wrap_val,wrap_val]
  apply (isNormal_opow one_lt_omega0).strictMono
  apply (isNormal_opow one_lt_omega0).strictMono
  have hhead := rep_copy (.nil : Body) (localUnit n) [] 1
  change (ev (.copy .nil (.node (localUnit n) .nil)) []).act g 0 <
    (ev (Term.rep (fun b=>.copy b (localUnit n)) (1+1) .nil) []).act g 0
  rw [Val.act_zero _ rfl,copy_stem,Val.act_zero _ hhead.1,hhead.2]
  change deepStem (incr (.node (localUnit n) .nil) [] 0) Delta 0 g 0 <
    pchain (incr (localUnit n) []) Delta (fun _=>0) 1 g 0
  rw [incr_leaf,local_inc]
  exact sep

theorem not_lawful : ¬ Lawful rootValue := by
  intro L
  let t := stuck 1
  let f := kids 1
  exact ((L.lim t f (stuck_lim 1) (stuck_ok 1)).1 1).not_ge
    (gap_at_positive_child 1).le

#print axioms increment_strict
#print axioms actual_limit
#print axioms gap_at_positive_child
#print axioms not_lawful
end LogicUnity.CrossRepo.DotConeForestValuationSeparation

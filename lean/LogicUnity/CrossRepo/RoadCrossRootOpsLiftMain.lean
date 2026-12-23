import LogicUnity.CrossRepo.RoadCrossRootOpsLiftEmb
import LogicUnity.CrossRepo.RoadCrossRootOpsNestCov
/-!
# CROSS-ROOT: a relation that lets the level grow, monotone below `C`

* **`lift_rank`**: `P`, `Q` in chain cones, rank of `P` below `C`, no row `V` in `Q`, `LiftEmb P Q`: the rank of `P` is at most that of `Q`.
* `lift_refl`, `lift_trans`; for names `liftC`, `liftC_ord`, `liftC_antisymm`, `liftC_refl`, `liftC_trans`. Least tapes below `C` have no row `V` (`least_noV`).
* **`noV_needed`**: with a row `V` in `Q` it fails.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Shape (Kd NestL LiftL NestEmb LiftEmb NoV HL dep num)
open Shape.Kd
open Nest (Lx)
variable {x y z θ : O} {i j k m n b c s t W : ℕ} {P Q U : Pat} {u v : CNam} {g h : ℕ → Kd}

/-- **The tapes `pairR b` satisfy the laws**: they have no rows `S`. -/
theorem pair_lift (b : ℕ) : LiftL (b+1) pairK (5+2*b) := by
  refine ⟨pair_nest b,fun m t z y i m1 i1 mn e => ?_⟩
  exfalso
  rcases Nat.lt_or_ge m 6 with c|c
  · have : ∀ m, m < 6 → ∀ x ∈ [pairK m], (match x with | S _ _ => false | _ => true) = true := by decide
    have := this m c _ (List.mem_singleton.mpr rfl)
    rw [e] at this; cases this
  · rcases Nat.mod_two_eq_zero_or_one m with w|w
    · rw [pairK_F c w] at e; cases e
    · rw [pairK_K c w] at e; cases e
theorem lift_of (ry : HasRankRaw (pairR b) y) (hP : InCh P) (r : HasRankRaw P x) (l : x < y) : ∃ g n, P = Shape.tape g n ∧ LiftL (b+1) g n := by
  obtain ⟨N,wP,wu⟩ := CNam.cone_two (pairR_in b) hP
  obtain ⟨hN,_⟩ := rootAt epsilon_jump N
  obtain ⟨_,rN⟩ := hN.ranked
  obtain ⟨g,n,e,T,_⟩ := (pair_lift b).reach (cone_chain (raw_calls_accessible rN) hN wu wP r ry l)
  exact ⟨g,n,e,T⟩

/-- **The relation is monotone for the rank.** -/
theorem lift_rank (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (l : x < coreBound) (nv : NoV Q) (H : LiftEmb P Q) : x ≤ z := by
  by_contra! c
  obtain ⟨b,y,ry,ly⟩ := cover_lt l
  obtain ⟨g,n,rfl,T⟩ := lift_of ry hP r ly
  obtain ⟨N,wP,wu⟩ := CNam.cone_two hP hQ
  obtain ⟨hN,_⟩ := rootAt epsilon_jump N
  obtain ⟨_,rN⟩ := hN.ranked
  obtain ⟨h,m,rfl,T',q⟩ := T.reach (cone_chain (raw_calls_accessible rN) hN wu wP r' r c)
  rcases q with ⟨rfl,rfl⟩|q
  · exact c.ne' (hasRankRaw_unique r r')
  · exact T'.not_lift T.nest nv H q
theorem lift_refl (hP : InCh P) (r : HasRankRaw P x) (l : x < coreBound) : LiftEmb P P := Shape.nest_lift (nest_refl hP r l)
theorem lift_trans (hP : InCh P) (hQ : InCh Q) (hU : InCh U) (r : HasRankRaw P x) (r' : HasRankRaw Q y) (r'' : HasRankRaw U z) (lx : x < coreBound) (ly : y < coreBound)
    (lz : z < coreBound) (A : LiftEmb P Q) (A' : LiftEmb Q U) : LiftEmb P U := by
  obtain ⟨b,w,rw,lw⟩ := cover_lt (max_lt (max_lt lx ly) lz)
  obtain ⟨g,n,rfl,T⟩ := nest_of rw hP r (((le_max_left _ _).trans (le_max_left _ _)).trans_lt lw)
  obtain ⟨h,m,rfl,T'⟩ := nest_of rw hQ r' (((le_max_right _ _).trans (le_max_left _ _)).trans_lt lw)
  obtain ⟨g',k,rfl,T''⟩ := nest_of rw hU r'' ((le_max_right _ _).trans_lt lw)
  exact T.lift_trans T' T'' A A'

/-! ## Names -/

/-- **Least tapes below `C` have no row `V`.** -/
theorem least_noV (l : u.ord < coreBound) : NoV (CNam.leastT u) := by
  obtain ⟨_,w,r⟩ := CNam.succT_spec u
  obtain ⟨b,y,ry,ly⟩ := cover_lt (core_succ l)
  obtain ⟨g,n,e,T⟩ := nest_of ry w r ly
  have two := T.two
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have C := T.tame.drop
  intro i a b c
  have e' : CNam.leastT u = Shape.tape g n := by rw [CNam.leastT,e,Shape.tape_dropLast]
  rw [e',Shape.tape_length] at a
  rw [e',Shape.kdAt_tape C.good (by omega) (by omega)] at c
  exact C.noV i (by omega) (by omega) c
/-- The relation on names, by their least tapes. -/
def liftC (u v : CNam) : Prop := LiftEmb (CNam.leastT u) (CNam.leastT v)
instance : DecidableRel liftC := fun _ _ => inferInstanceAs (Decidable (LiftEmb _ _))
theorem nestC_lift (H : nestC u v) : liftC u v := Shape.nest_lift H
/-- **Monotone on the names below `C`.** -/
theorem liftC_ord (l : u.ord < coreBound) (l' : v.ord < coreBound) (H : liftC u v) : u.ord ≤ v.ord :=
  lift_rank (CNam.leastT_early u).cone (CNam.leastT_early v).cone (CNam.leastT_rank u) (CNam.leastT_rank v) l (least_noV l') H
theorem liftC_antisymm (l : u.ord < coreBound) (l' : v.ord < coreBound) (H : liftC u v) (H' : liftC v u) : u = v :=
  CNam.ord_inj ((liftC_ord l l' H).antisymm (liftC_ord l' l H'))
theorem liftC_refl (l : u.ord < coreBound) : liftC u u := nestC_lift (nestC_refl l)
theorem liftC_trans {w : CNam} (l : u.ord < coreBound) (l' : v.ord < coreBound) (l'' : w.ord < coreBound) (H : liftC u v) (H' : liftC v w) : liftC u w :=
  lift_trans (CNam.leastT_early u).cone (CNam.leastT_early v).cone (CNam.leastT_early w).cone (CNam.leastT_rank u) (CNam.leastT_rank v) (CNam.leastT_rank w) l l' l'' H H'

/-! ## The row `V` -/

/-- `B B R N3 K4 F5 K6 F5 K8 F5 S5,10 V` and `B B R N3 K4 F5 K6 F5 K8 F5 S5,10 K11 F12 S12,13 V`. -/
def topU : Pat := (clips (pairR 3) [11]).getD []
def topV : Pat := (clips (pairR 3) [11,12,14]).getD []
/-- **A row `V` in the second tape has to be excluded**: a tape with 12 rows goes into a tape with 15 rows of smaller rank. -/
theorem noV_needed : InCh topU ∧ InCh topV ∧ (∃ x y, HasRankRaw topU x ∧ HasRankRaw topV y ∧ y < x ∧ x < coreBound) ∧ LiftEmb topU topV := by
  obtain ⟨i,w⟩ := pairR_in 3
  have hR := (rootAt epsilon_jump i).1.reached w
  have w1 : Reaches (pairR 3) topU := clips_reach (ks:=[11]) hR (by decide +kernel)
  have hU := hR.reached w1
  obtain ⟨Q,e⟩ : ∃ Q, rawStep topU 0 = some Q := Option.isSome_iff_exists.mp (by decide +kernel)
  have hQ := hU.child e
  have w2 : Reaches Q (Q.take 14) := reach_pre hQ (List.take_prefix _ _) (by
    have : 2 ≤ (((rawStep topU 0).getD []).take 14).length := by decide +kernel
    rwa [e] at this)
  have hP := hQ.reached w2
  have w3 : Reaches (Q.take 14) topV := .call ⟨0,by
    have : ((rawStep topU 0).bind fun Q => rawStep (Q.take 14) 0) = some topV := by decide +kernel
    rwa [e] at this⟩
  obtain ⟨b,rb⟩ := hR.ranked
  obtain ⟨x,xb,rx⟩ := reach_rank w1 rb
  obtain ⟨q,qx,rq⟩ := reach_rank (.call ⟨0,e⟩) rx
  obtain ⟨p,_,rp⟩ := reach_rank w2 rq
  obtain ⟨y,yp,ry⟩ := reach_rank w3 rp
  have pq : p < q := (prefix_lt hQ rq rp (List.take_prefix _ _) hP.valid.starts.length_le).2 fun h => by
    have : ((rawStep topU 0).getD []).take 14 ≠ (rawStep topU 0).getD [] := by decide +kernel
    rw [e] at this; exact this h
  refine ⟨⟨i,w.trans w1⟩,⟨i,(w.trans w1).trans ((Reaches.call ⟨0,e⟩).trans (w2.trans w3))⟩,⟨x,y,rx,ry,yp.trans_lt (pq.trans_le qx),xb.trans_lt (pair_low rb)⟩,fun i => if i = 11 then 14 else if i = 12 then 15 else i,?_⟩
  have M : ∀ f : ℕ → ℕ, (f 2 = 2 ∧ (∀ j < topU.length+1, ∀ i < j, 2 ≤ i → f i < f j) ∧ (∀ i < topU.length+1, 2 ≤ i → f i ≤ topV.length) ∧
      (∀ i < topU.length+1, 3 ≤ i → Shape.kle (Shape.knoF (Shape.kdAt topU) i) (Shape.knoF (Shape.kdAt topV) (f i))) ∧
      ∀ i < topU.length+1, 3 ≤ i → 2 ≤ Shape.pt (Shape.kdAt topU) i ∧ Shape.pt (Shape.kdAt topU) i < i ∧
        ∃ k < topV.length+1, 1 ≤ k ∧ (Shape.pt (Shape.kdAt topV))^[k] (f i) = f (Shape.pt (Shape.kdAt topU) i) ∧
          ∀ j < k, 1 ≤ j → 3 ≤ (Shape.pt (Shape.kdAt topV))^[j] (f i) ∧ Shape.kle (Shape.knoF (Shape.kdAt topU) i) (Shape.knoF (Shape.kdAt topV) ((Shape.pt (Shape.kdAt topV))^[j] (f i)))) →
      Shape.UpMap (Shape.kdAt topU) topU.length (Shape.kdAt topV) topV.length f := by
    intro f ⟨a,b,c,d,e⟩
    simp only [← Shape.knoF_eq] at d e
    exact ⟨a,b,c,d,e⟩
  refine M _ ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lift_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.noV_needed

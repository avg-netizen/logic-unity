import LogicUnity.CrossRepo.DotRecoverFullCompositionAge
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullBoundedAge
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical RoadRecover
open DotRecoverFullAgreementAge DotRecoverFullMixedTable RealizeAbstractRestriction
open DotRecoverFullCompositionAge
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
def SeenBelow (v : Self ho) (d : O) {I : Type} (W : Set Code) (P : Pattern I) : Prop :=
  ∃ x : I → O,(∀ i,x i<d)∧Shows Cmp v W P x

variable {I : Type} [Finite I] (a v : Self ho)

/-- The same reflection formula as app_reflects, with the
bounding level fixed BEFORE reflecting the existential tuple.
It yields exact bounded-age transfer, not just cofinality. -/
theorem bounded_app {W : Set Code} (F : W.Finite) (P : Pattern I) (d : O) :
    SeenBelow ((Alg).app a v) ((Alg).act a d) W P↔SeenBelow v d W P := by
  constructor
  · rintro ⟨y,B,s⟩
    haveI : Finite ↥W := F.to_subtype
    let H := horizon ho
    let b : Code → (horizon ho).Arrow := fun w => (RealizeQiSource.eval Cmp v w).val
    have prog (w : Code) : (Alg).act (RealizeQiSource.eval Cmp ((Alg).app a v) w) =
        Horizon.index (Horizon.dot a.val (b w)) := by
      rw [eval_app Cmp (universeLaws ho) a v w]
      rfl
    have below (i : I) : H.inside (H.point (y i)) (H.point (Horizon.index a.val d)) :=
      (H.ordinal _ _).mpr (B i)
    choose c hc using fun w : ↥W => Horizon.code (b w.val) d
    let p : Option ↥W → Space o := fun q => q.elim (H.point d) c
    have form := form_some (o:=o) (ι:=I) (K:=↥W) P.lt (fun w i k => P.move w.val i k)
    have top : ∃ x : I → Space o,
        Realizes P.lt (fun (w : ↥W) i k => P.move w.val i k) (hierarchy o) (a.val.val ∘ p) x := by
      refine ⟨fun i => H.point (y i),fun i => in_hierarchy.mpr ⟨y i,rfl⟩,fun i => ?_,
        fun i k => (H.ordinal _ _).trans (s.1 i k),fun w i k => ?_⟩
      · change H.inside (H.point (y i)) (a.val.val (H.point d))
        rw [← Horizon.point_index]
        exact below i
      · have e : Hierarchy.read (a.val.val (c w)) (H.point (y i)) =
            (Horizon.dot a.val (b w.val)).val (H.point (y i)) :=
          Horizon.represented a.val (b w.val) d (c w) (hc w) _ (below i)
        change Hierarchy.read (a.val.val (c w)) (H.point (y i)) = H.point (y k) ↔ _
        rw [e,← Horizon.point_index,H.point.injective.eq_iff,← prog w.val]
        exact s.2 w.val w.prop i k
    obtain ⟨x,lev,ins,ord,val⟩ := ((Strong.form a.prop form p).mpr top)
    choose n hn using fun i => in_hierarchy.mp (lev i)
    have xin (i : I) : H.inside (H.point (n i)) (H.point d) := by
      change objMem (levels o (n i)) (p none)
      rw [hn i]
      exact ins i
    refine ⟨n,fun i=>(H.ordinal _ _).mp (xin i),fun i k => ?_,fun w hw i k => ?_⟩
    · rw [← H.ordinal,← ord i k]
      change objMem (levels o (n i)) (levels o (n k)) ↔ _
      rw [hn i,hn k]
    · have e : Hierarchy.read (c ⟨w,hw⟩) (H.point (n i)) = (b w).val (H.point (n i)) :=
        hc ⟨w,hw⟩ _ (xin i)
      have r := val ⟨w,hw⟩ i k
      rw [← hn i,← hn k] at r
      change Hierarchy.read (c ⟨w,hw⟩) (H.point (n i)) = H.point (n k) ↔ _ at r
      rw [e,← Horizon.point_index,H.point.injective.eq_iff] at r
      exact r
  · rintro ⟨x,B,S⟩
    exact ⟨fun i=>(Alg).act a (x i),fun i=>(Alg).act_strictMono a (B i),
      (shows_app Cmp (universeLaws ho) a v W P x).mp S⟩

theorem term_app (t : LTerm) :
    term Alg ((Alg).app a v) t=(Alg).app a (term Alg v t) := by
  induction t with
  | gen => rfl
  | dot l r L R => rw [term,L,R,←(Alg).ld];rfl

theorem gamma_app (n : ℕ) :
    gamma Alg ((Alg).app a v) n=(Alg).act a (gamma Alg v n) := by
  unfold RealizeAbstractTables.gamma num
  rw [term_app a v,(Alg).crit_app]

theorem named_app {W : Set Code} (F : W.Finite) (P : Pattern I) (n : ℕ) :
    SeenBelow ((Alg).app a v) (gamma Alg ((Alg).app a v) n) W P↔
      SeenBelow v (gamma Alg v n) W P := by
  rw [gamma_app]
  exact bounded_app a v F P (gamma Alg v n)

theorem term_agree {u w : Self ho} {d : O} (H : Agree Alg d u w) (t : LTerm) :
    Agree Alg d (term Alg u t) (term Alg w t) := by
  induction t with
  | gen => exact H
  | dot l r L R => exact L.app R

theorem gamma_agree {u w : Self ho} {d : O} (H : Agree Alg d u w) (n : ℕ)
    (B : gamma Alg u n≤d) : gamma Alg u n=gamma Alg w n :=
  (term_agree H _).crit (Or.inl B)

theorem seen_agree {u w : Self ho} {d : O} {W : Set Code} {P : Pattern I} (H : Agree Alg d u w) :
    SeenBelow u d W P↔SeenBelow w d W P := by
  constructor <;> rintro ⟨x,B,X⟩
  · exact ⟨x,B,(shows_agree (universeLaws ho) H (fun i=>(B i).le)).mp X⟩
  · exact ⟨x,B,(shows_agree (universeLaws ho) H (fun i=>(B i).le)).mpr X⟩

variable (b : Self ho)
theorem low_named {W : Set Code} (F : W.Finite) (P : Pattern I) (n k : ℕ) :
    SeenBelow (low a b k) (gamma Alg (low a b k) n) W P↔SeenBelow b (gamma Alg b n) W P := by
  induction k with
  | zero => rfl
  | succ k IH =>
    rw [low_succ]
    exact (named_app (high a b k) (low a b k) F P n).trans IH

/-- The composition selector retains each named bound
exactly, not only the union over cofinal bounds. -/
theorem high_low_named (Small : (Alg).crit b<(Alg).crit a) {W : Set Code} (F : W.Finite) (P : Pattern I) (n : ℕ) :
    SeenBelow ((Cmp).comp a b) (gamma Alg ((Cmp).comp a b) n) W P↔SeenBelow b (gamma Alg b n) W P := by
  let d := gamma Alg ((Cmp).comp a b) n
  obtain ⟨k,K⟩:=orbit_cofinal ((Cmp).comp a b) d
  have Top : d<(Alg).crit (high a b k) := K.trans (high_cofinal_bound a b Small k)
  have Q : Agree Alg d ((Cmp).comp (high a b k) (low a b k)) (low a b k) :=
    high_comp_left (universeLaws ho) Top
  rw [comp_inv] at Q
  have E : d=gamma Alg (low a b k) n := gamma_agree Q n le_rfl
  exact (seen_agree Q).trans (E.symm ▸ low_named a b F P n k)

theorem comp_named {W : Set Code} (F : W.Finite) (P : Pattern I) (n : ℕ) :
    SeenBelow ((Cmp).comp a b) (gamma Alg ((Cmp).comp a b) n) W P↔
      if (Alg).crit b<(Alg).crit a then SeenBelow b (gamma Alg b n) W P else SeenBelow a (gamma Alg a n) W P := by
  classical
  by_cases H : (Alg).crit b<(Alg).crit a
  · simpa only [if_pos H] using high_low_named a b H F P n
  · rw [if_neg H,(universeLaws ho).braid]
    have Big : (Alg).crit a<(Alg).crit ((Alg).app a b) := by
      rw [(Alg).crit_app]
      exact ((Alg).crit_lt a).trans_le (((Alg).act_strictMono a).monotone (le_of_not_gt H))
    exact high_low_named ((Alg).app a b) a Big F P n

theorem generated_named {W : Set Code} (F : W.Finite) (P : Pattern I) (w : Code) (n : ℕ) :
    SeenBelow (RealizeQiSource.eval Cmp a w) (gamma Alg (RealizeQiSource.eval Cmp a w) n) W P↔
      SeenBelow a (gamma Alg a n) W P := by
  classical
  induction w with
  | gen => rfl
  | app u v A B =>
    exact (named_app (RealizeQiSource.eval Cmp a u) (RealizeQiSource.eval Cmp a v) F P n).trans B
  | comp u v A B =>
    rw [RealizeQiSource.eval,comp_named (RealizeQiSource.eval Cmp a u) (RealizeQiSource.eval Cmp a v) F P n]
    split <;> assumption

#print axioms bounded_app
#print axioms high_low_named
#print axioms generated_named
end LogicUnity.CrossRepo.DotRecoverFullBoundedAge

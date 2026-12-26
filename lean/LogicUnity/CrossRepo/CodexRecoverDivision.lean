import LogicUnity.CrossRepo.CodexRecoverProfile
import LogicUnity.CrossRepo.JointPinsWellorderWindowLeadingImage

/-!
# Descent by division at the projection

Write t for the projection of a point x back to its own rank. At a
first failure of either problem, t is positive and t*x=x. In the
equality problem, x must also be additively principal.
-/

namespace LogicUnity.CrossRepo.CodexRecoverDivision

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile DotRecoverFullOreActual
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitRoots
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'
variable {W : Set Code} {ord : Bool}

/-- On pairs whose first entry dominates the second, the injective
pairing is lexicographic. -/
theorem join_lt (z : Self ho) {x y u v : O} (h : y ≤ x) (k : v ≤ u) :
    join z x y < join z u v ↔ x < u ∨ x = u ∧ y < v := by
  have step {a b c d : O} (ha : b ≤ a) (hc : d ≤ c) (lt : a < c) :
      join z a b < join z c d := by
    change CodexRecoverJoin.pair a.val b.val < CodexRecoverJoin.pair c.val d.val
    apply pair_block
    rw [max_eq_left (show b.val ≤ a.val from ha),max_eq_left (show d.val ≤ c.val from hc)]
    exact lt
  constructor
  · intro lt
    rcases lt_trichotomy x u with p|p|p
    · exact .inl p
    · subst u
      exact .inr ⟨rfl,(join_right z x).lt_iff_lt.mp lt⟩
    · exact (lt.not_gt (step k h p)).elim
  · rintro (l|⟨rfl,l⟩)
    · exact step h k l
    · exact join_right z x l

theorem matching_test (z : Self ho) (z' : Self ho') {x : O} (h : Copies z z' ord x)
    (hW : W.Finite) (u v : Code) :
    ∃ y, Match z z' ord W x y ∧ (atPoint z u x < cp z v ↔ atPoint z' u y < cp z' v) := by
  obtain ⟨y,p⟩ := h _ ((hW.insert u).insert (.comp v u))
  refine ⟨y,fun a ha b hb => p _ (.inr (.inr ha)) _ (.inr (.inr hb)),?_⟩
  have e := (p (.comp v u) (by simp) u (by simp)).1
  rwa [point_comp,point_comp,RoadRecover.fixed_iff,RoadRecover.fixed_iff] at e

theorem lex_copies (z : Self ho) (z' : Self ho') {x y r : O}
    (hy : Copies z z' ord y) (hr : Copies z z' ord r) (split : Split z r y)
    (lex : ∀ a b : Code, atPoint z a x < atPoint z b x ↔
      atPoint z a y < atPoint z b y ∨
      atPoint z a y = atPoint z b y ∧ atPoint z a r < atPoint z b r) :
    Copies z z' ord x := by
  obtain ⟨u,v,l,k⟩ := split
  intro W hW
  obtain ⟨y',py,ey⟩ := matching_test z z' hy hW u v
  obtain ⟨r',pr,er⟩ := matching_test z z' hr hW u v
  have lt : r' < y' :=
    (point_mono z' u).lt_iff_lt.mp ((er.mp l).trans_le (not_lt.mp (mt ey.mpr k.not_gt)))
  have hi (a) := (point_mono z' a).monotone lt.le
  refine ⟨join z' y' r',fun a ha b hb => ?_⟩
  rw [join_act,join_act,join_inj,join_lt z' (hi _) (hi _)]
  constructor
  · rw [← (py a ha b hb).1,← (pr a ha b hb).1]
    constructor
    · intro e
      have q := le_antisymm (le_of_not_gt (fun h => e.not_gt ((lex _ _).mpr (.inl h))))
        (le_of_not_gt (fun h => e.not_lt ((lex _ _).mpr (.inl h))))
      exact ⟨q,le_antisymm (le_of_not_gt (fun h => e.not_gt ((lex _ _).mpr (.inr ⟨q.symm,h⟩))))
        (le_of_not_gt (fun h => e.not_lt ((lex _ _).mpr (.inr ⟨q,h⟩))))⟩
    · rintro ⟨e,f⟩
      exact le_antisymm (le_of_not_gt fun h => ((lex _ _).mp h).elim e.not_gt (fun p => f.not_gt p.2))
        (le_of_not_gt fun h => ((lex _ _).mp h).elim e.not_lt (fun p => f.not_lt p.2))
  · intro e
    rw [lex,(py _ ha _ hb).1,(py _ ha _ hb).2 e,(pr _ ha _ hb).2 e]

theorem proj_down (z : Self ho) (x : O) : proj z z x ≤ x :=
  proj_le z z fun _ _ h => h

theorem split_proj (z : Self ho) {x t r : O} (h : proj z z x = t) (l : r < t) :
    Split z r x :=
  (proj_lt z z _ _).mp (((proj_down z r).trans_lt l).trans_eq h.symm)

theorem interval (z : Self ho) {x y t : O} (h : proj z z x = t)
    (l : t ≤ y) (u : y ≤ x) : proj z z y = t := by
  subst t
  exact le_antisymm (proj_mono z z u) ((proj_comp z z z x).symm.trans_le (proj_mono z z l))

theorem reflects_lt (z : Self ho) {x t : O} (h : proj z z x = t)
    {a b : Code} (l : atPoint z a t < atPoint z b t) :
    atPoint z a x < atPoint z b x := by
  by_contra! bad
  have p := proj_mono z z bad
  rw [proj_act,proj_act,h] at p
  exact l.not_ge p

#print axioms lex_copies

theorem mul_val (z : Self ho) {y t q : O} (e : y.val = t.val * q.val) (a : Code) :
    (atPoint z a y).val = (atPoint z a t).val * (atPoint z a q).val := by
  have eq : y = (data z).mulO t q := Subtype.ext e
  have step : atPoint z a ((data z).mulO t q) =
      (data z).mulO (atPoint z a t) (atPoint z a q) := (arithmetic z).times (some a) _ _
  rw [eq,step]
  rfl

theorem add_val (z : Self ho) {x y r : O} (e : x.val = y.val + r.val) (a : Code) :
    (atPoint z a x).val = (atPoint z a y).val + (atPoint z a r).val := by
  have eq : x = (data z).addO y r := Subtype.ext e
  have step : atPoint z a ((data z).addO y r) =
      (data z).addO (atPoint z a y) (atPoint z a r) := (arithmetic z).plus (some a) _ _
  rw [eq,step]
  rfl

theorem mul_pos_image (z : Self ho) {t : O} (pos : 0 < t.val) (a : Code) :
    0 < (atPoint z a t).val :=
  pos.trans_le (point_mono z a).le_apply

theorem times_lex (z : Self ho) {y t q : O} (h : proj z z y = t)
    (pos : 0 < t.val) (e : y.val = t.val * q.val) (a b : Code) :
    atPoint z a y < atPoint z b y ↔ atPoint z a t < atPoint z b t ∨
      atPoint z a t = atPoint z b t ∧ atPoint z a q < atPoint z b q := by
  rcases lt_trichotomy (atPoint z a t) (atPoint z b t) with l|l|l
  · exact iff_of_true (reflects_lt z h l) (.inl l)
  · rw [or_iff_right l.not_lt,and_iff_right l]
    change (atPoint z a y).val < (atPoint z b y).val ↔ _
    rw [mul_val z e,mul_val z e,l]
    exact (Ordinal.isNormal_mul_right (mul_pos_image z pos b)).strictMono.lt_iff_lt
  · exact iff_of_false (reflects_lt z h l).not_gt (fun p => p.elim l.not_gt (fun r => l.ne' r.1))

theorem times_copies (z : Self ho) (z' : Self ho') {y t q : O} (h : proj z z y = t)
    (pos : 0 < t.val) (e : y.val = t.val * q.val) (hq : Copies z z' ord q) :
    Copies z z' ord y := by
  have ht : proj z z t = t := by rw [←h,proj_comp]
  rcases lt_or_ge q t with l|l
  · exact lex_copies z z' (copies_of_proj z z' ht) hq (split_proj z ht l) (times_lex z h pos e)
  have ge : q ≤ y := (Ordinal.le_mul_right _ pos).trans_eq e.symm
  have k := interval z h l ge
  have lt (a b : Code) : atPoint z a y < atPoint z b y ↔ atPoint z a q < atPoint z b q := by
    rw [times_lex z h pos e]
    constructor
    · exact fun p => p.elim (reflects_lt z k) And.right
    · intro p
      rcases (show atPoint z a t ≤ atPoint z b t by
        exact le_of_not_gt fun f => p.not_gt (reflects_lt z k f)).eq_or_lt with g|g
      · exact .inr ⟨g,p⟩
      · exact .inl g
  intro W hW
  obtain ⟨s,hs⟩ := hq W hW
  refine ⟨s,fun a ha b hb => ⟨?_,fun p => (lt a b).trans ((hs a ha b hb).2 p)⟩⟩
  apply Iff.trans _ (hs a ha b hb).1
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,lt,lt]
  simp

theorem sum_lex (z : Self ho) {x y t q r : O}
    (h : proj z z x = t) (hy : proj z z y = t) (pos : 0 < t.val)
    (e : y.val = t.val * q.val) (f : x.val = y.val + r.val) (l : r < t) (a b : Code) :
    atPoint z a x < atPoint z b x ↔ atPoint z a y < atPoint z b y ∨
      atPoint z a y = atPoint z b y ∧ atPoint z a r < atPoint z b r := by
  have step (c d : Code) (lt : atPoint z c y < atPoint z d y) :
      atPoint z c x < atPoint z d x := by
    rcases (times_lex z hy pos e c d).mp lt with g|⟨g,v⟩
    · exact reflects_lt z h g
    change (atPoint z c x).val < (atPoint z d x).val
    rw [add_val z f,add_val z f,mul_val z e,mul_val z e,g]
    have digit := (point_mono z c) l
    rw [g] at digit
    calc
      _ < (atPoint z d t).val * (atPoint z c q).val + (atPoint z d t).val :=
        (Ordinal.isNormal_add_right _).strictMono digit
      _ = (atPoint z d t).val * succ (atPoint z c q).val := (Ordinal.mul_succ _ _).symm
      _ ≤ (atPoint z d t).val * (atPoint z d q).val :=
        mul_le_mul_right (Order.succ_le_iff.mpr (show (atPoint z c q).val < _ from v)) _
      _ ≤ _ := le_self_add
  rcases lt_trichotomy (atPoint z a y) (atPoint z b y) with g|g|g
  · exact iff_of_true (step _ _ g) (.inl g)
  · rw [or_iff_right g.not_lt,and_iff_right g]
    change (atPoint z a x).val < (atPoint z b x).val ↔ _
    rw [add_val z f,add_val z f,g,add_lt_add_iff_left]
    rfl
  · exact iff_of_false (step _ _ g).not_gt (fun p => p.elim g.not_gt (fun r => g.ne' r.1))

#print axioms times_copies
#print axioms sum_lex


/-- If t*x>x then a single smaller quotient and a single smaller
remainder suffice. No comparison across these two witnesses is needed
except a single crossing of a critical point. -/
theorem by_division (z : Self ho) (z' : Self ho') {x t : O} (h : proj z z x = t)
    (less : ∀ y < x, Copies z z' ord y) (bound : x.val < t.val * x.val) :
    Copies z z' ord x := by
  obtain ⟨a,ha,b,hb,f⟩ := Ordinal.lt_mul_iff.mp bound
  let q : O := ⟨a,ha.trans x.prop⟩
  let r : O := ⟨b,hb.trans t.prop⟩
  let y := (data z).mulO t q
  have e : y.val = t.val * q.val := rfl
  have f' : x.val = y.val + r.val := f
  have pos : 0 < t.val := (show 0 ≤ b from bot_le).trans_lt hb
  have tx : t ≤ x := h.symm.trans_le (proj_down z x)
  have aq : 0 < a := by
    by_contra! p
    have zero : a = 0 := le_bot_iff.mp p
    rw [zero,mul_zero,zero_add] at f
    exact hb.not_ge ((show t.val ≤ x.val from tx).trans_eq f)
  have ty : t ≤ y := Ordinal.le_mul_left _ aq
  have yx : y ≤ x := (show y.val ≤ y.val + r.val from le_self_add).trans_eq f'.symm
  have hy := interval z h ty yx
  have below : r < t := hb
  exact lex_copies z z' (times_copies z z' hy pos e (less q ha))
    (less r (below.trans_le tx)) (split_proj z hy below) (sum_lex z h hy pos e f' below)

theorem small_copies (z : Self ho) (z' : Self ho') {x : O} (h : (proj z z x).val = 0) :
    Copies z z' ord x := by
  have fix (a : Code) : atPoint z a x = x := by
    apply (RoadRecover.fixed_iff _ _).mpr
    apply lt_of_not_ge
    intro bad
    have p := (proj_crit z z a x).mpr bad
    exact (Strong.positive (word z a).prop).not_ge ((show (cp z a).val ≤ (proj z z x).val from p).trans_eq h)
  let y : O' := ⟨0,(Strong.positive z'.prop).trans (cp z' .gen).prop⟩
  have fix' (a : Code) : atPoint z' a y = y :=
    (RoadRecover.fixed_iff _ _).mpr (Strong.positive (word z' a).prop)
  exact fun _ _ => ⟨y,fun a _ b _ => by simp [fix,fix']⟩

theorem first_division (z : Self ho) (z' : Self ho')
    (bad : ¬∀ x, Copies z z' ord x) :
    ∃ x, ¬Copies z z' ord x ∧ (∀ y < x, Copies z z' ord y) ∧
      Root (actual z) x ∧ proj z z x < x ∧ 0 < (proj z z x).val ∧
      (proj z z x).val * x.val = x.val := by
  obtain ⟨x,f,l,r,p⟩ := first_failure z z' bad
  have pos : 0 < (proj z z x).val :=
    lt_of_le_of_ne bot_le (fun e => f (small_copies z z' e.symm))
  refine ⟨x,f,l,r,p,pos,le_antisymm ?_ (Ordinal.le_mul_right _ pos)⟩
  exact le_of_not_gt fun b => f (by_division z z' rfl l b)

#print axioms by_division
#print axioms first_division

open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows

theorem leading_act (z : Self ho) (a : Code) (x : O) :
    leading (atPoint z a x) = atPoint z a (leading x) := leading_image (word z a) x

theorem principal_or_copies (z : Self ho) (z' : Self ho') {x : O}
    (less : ∀ y < x, Copies z z' false y) (bad : ¬ Copies z z' false x) :
    Ordinal.IsPrincipal (· + ·) x.val := by
  by_cases zero : x.val = 0
  · rw [zero]
    exact isPrincipal_zero
  rcases (leading_le x).eq_or_lt with e|e
  · exact e ▸ leading_principal x
  apply False.elim
  apply bad
  intro W hW
  let r := length (leading x) x
  obtain ⟨u,hu⟩ := less (leading x) e W hW
  obtain ⟨v,hv⟩ := less r (remove_leading zero) W hW
  have f : x.val = (leading x).val + r.val := (Ordinal.add_sub_cancel_of_le (leading_le x)).symm
  refine ⟨join z' u v,fun a ha b hb => ⟨?_,by simp⟩⟩
  rw [join_act,join_act,join_inj,← (hu _ ha _ hb).1,← (hv _ ha _ hb).1]
  constructor
  · intro eq
    have p := congrArg leading eq
    rw [leading_act,leading_act] at p
    have q := congrArg Subtype.val eq
    rw [add_val z f,add_val z f,p,add_right_inj] at q
    exact ⟨p,Subtype.ext q⟩
  · rintro ⟨p,q⟩
    apply Subtype.ext
    rw [add_val z f,add_val z f,p,q]

#print axioms principal_or_copies


theorem first_two (z : Self ho) (z' : Self ho') (bad : ¬ CodexRecoverRules.Two z z') :
    ∃ x, ¬Copies z z' false x ∧ (∀ y < x, Copies z z' false y) ∧
      Root (actual z) x ∧ proj z z x < x ∧ 0 < (proj z z x).val ∧
      (proj z z x).val * x.val = x.val ∧ Ordinal.IsPrincipal (· + ·) x.val := by
  obtain ⟨x,f,l,r,p,h,e⟩ := first_division z z' (mt (two_iff_copies z z').mpr bad)
  exact ⟨x,f,l,r,p,h,e,principal_or_copies z z' l f⟩

theorem first_full (z : Self ho) (z' : Self ho') (bad : ¬ CodexRecoverProfile.Full z z') :
    ∃ x, ¬Copies z z' true x ∧ (∀ y < x, Copies z z' true y) ∧
      Root (actual z) x ∧ proj z z x < x ∧ 0 < (proj z z x).val ∧
      (proj z z x).val * x.val = x.val :=
  first_division z z' (mt (full_iff_copies z z').mpr bad)

#print axioms first_two
#print axioms first_full

end LogicUnity.CrossRepo.CodexRecoverDivision

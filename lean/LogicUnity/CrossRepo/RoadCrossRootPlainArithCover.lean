import LogicUnity.CrossRepo.RoadCrossRootPlainArithTerm
import LogicUnity.CrossRepo.RoadCrossRootWqoVboth

/-! # Operations on tapes, the covering, the ranks of the recursive class

`tapesClosed`, `coveringDecided`, `narrowKnown`, `ranksOfClass`. -/
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

open PlainMain PlainMore
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide (At Tm back back_spec termW termW_spec covL covW le_z le_pw le_at has_sd has_ix has_mv)
open PointerCover.Stack
open PointerCover.Stack.Mixed.Normal (Printable PrintableSum)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {P Q : Tape} {x y : O}

theorem wide_of (p : PlainMain.OrdW P) : Wide.OrdW P := ordW_eq ▸ p
theorem of_wide (p : Wide.OrdW P) : PlainMain.OrdW P := ordW_eq ▸ p
theorem wide_rank (p : Wide.OrdW P) : PlainRank P x ↔ HasRankRaw P x := rank_iff (termW_spec p).valid

/-! ## Sum, product and power -/

/-- An operation on terms gives one on tapes, if a tape of the rank exists. -/
theorem on_tapes {op : O → O → O} {f : Tm → Tm → Tm} (hf : Computable fun p : Tm × Tm => f p.1 p.2)
    (spec : ∀ {a b : Tm}, a.Nf → b.Nf → (f a b).Nf ∧ (f a b).val = op a.val b.val)
    (ex : ∀ {P Q x y}, Wide.OrdW P → Wide.OrdW Q → HasRankRaw P x → HasRankRaw Q y → ∃ R, Wide.OrdW R ∧ HasRankRaw R (op x y)) : OnTapes op := by
  have rk : ∀ {P} (p : Wide.OrdW P), PlainRank P (back (termW P p)).val := fun p => (wide_rank p).mpr (by rw [(back_spec (termW_spec p).nf).2]; exact (termW_spec p).rank)
  refine ⟨opRun f,opRun_partrec hf,fun P Q hP hQ => ?_,fun P Q R h => ?_⟩
  · refine Part.dom_iff_mem.mpr ?_
    obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp (tmOf_dom (wide_of hP))
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp (tmOf_dom (wide_of hQ))
    obtain ⟨p,ea⟩ := tmOf_spec ha
    obtain ⟨q,eb⟩ := tmOf_spec hb
    obtain ⟨R,r,hR⟩ := ex p q ((wide_rank p).mp (rk p)) ((wide_rank q).mp (rk q))
    have na := (back_spec (termW_spec p).nf).1
    have nb := (back_spec (termW_spec q).nf).1
    have e : f a b = back (termW R r) := by
      obtain ⟨u,v⟩ := spec na nb
      obtain ⟨u',v'⟩ := back_spec (termW_spec r).nf
      rw [ea,eb]
      exact Tm.inj _ _ u u' (by rw [v,v']; exact hasRankRaw_unique hR (termW_spec r).rank)
    obtain ⟨S,hS⟩ := Part.dom_iff_mem.mp (tapeOf_dom r)
    exact ⟨S,Part.mem_bind ha (Part.mem_bind hb (by rw [e]; exact hS))⟩
  · obtain ⟨a,ha,h⟩ := Part.mem_bind_iff.mp h
    obtain ⟨b,hb,h⟩ := Part.mem_bind_iff.mp h
    obtain ⟨p,rfl⟩ := tmOf_spec ha
    obtain ⟨q,rfl⟩ := tmOf_spec hb
    obtain ⟨r,e⟩ := tapeOf_spec h
    refine ⟨of_wide p,of_wide q,of_wide r,_,_,rk p,rk q,?_⟩
    rw [← (spec (back_spec (termW_spec p).nf).1 (back_spec (termW_spec q).nf).1).2,e]
    exact rk r
theorem tapesClosed : TapesClosed :=
  ⟨on_tapes Comp.c_Calc_Gen_Wide_add Wide.add_spec fun p q hx hy => ⟨_,Wide.addW_spec p q hx hy⟩,
    on_tapes c_mulT mulT_spec fun p q hx hy => ⟨_,Wide.timW_spec p q hx hy⟩,
    on_tapes c_opowT opowT_spec fun p q hx hy => ⟨_,Wide.powW_spec p q hx hy⟩⟩

/-! ## The covering -/

theorem coveringDecided : CoveringDecided := by
  refine ⟨llRun,llRun_partrec,fun P Q hP hQ => ?_,fun P Q b h => ?_⟩
  · refine Part.dom_iff_mem.mpr ?_
    obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp (tmOf_dom (wide_of hP))
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp (tmOf_dom (wide_of hQ))
    exact ⟨_,Part.mem_bind ha (Part.mem_map _ hb)⟩
  · obtain ⟨a,ha,h⟩ := Part.mem_bind_iff.mp h
    obtain ⟨c,hc,rfl⟩ := (Part.mem_map_iff _).mp h
    obtain ⟨p,rfl⟩ := tmOf_spec ha
    obtain ⟨q,rfl⟩ := tmOf_spec hc
    exact ⟨of_wide p,of_wide q,(covered_iff p q).symm⟩

/-! ## The narrow covering -/

mutual
theorem narrow_eps : ∀ {s : Term} {a : Eps}, NarrowEps s a → CovEps s a
  | _,_,.zero => .zero
  | _,_,.same => .same
  | _,_,.index h => .index (narrow_term h)
  | _,_,.ix h => .ix (narrow_term h)
  | _,_,.position h => .position (narrow_eps h)
  | _,_,.coefficient h => .coefficient (narrow_eps h)
  | _,_,.amount h => .amount (narrow_term h)
  | _,_,.ixVal h => .ixVal (narrow_term h)
  | _,_,.val l h k m => .val l (narrow_eps h) (narrow_eps k) (narrow_term m)
theorem narrow_term : ∀ {s t : Term}, NarrowTerm s t → CovTerm s t
  | _,_,.zero => .zero
  | _,_,.exponent h k => .exponent (narrow_term h) (narrow_term k)
  | _,_,.pow h k => .pow (narrow_term h) (narrow_term k)
  | _,_,.eps h k => .eps (narrow_eps h) (narrow_term k)
end
mutual
theorem eps_le : ∀ {s : Term} {a : Eps}, NarrowEps s a → At.has (toTm s) (toAt a) = true
  | _,_,.zero => by rw [toTm,toAt]; exact has_sd.mpr (.inl rfl)
  | _,_,.same => by rw [tm_one,toAt]; exact has_sd.mpr (.inr rfl)
  | _,_,.index h => by rw [toAt]; exact has_ix.mpr (.inl (term_le h))
  | _,_,.ix h => by rw [tm_one,toAt,toAt]; exact has_ix.mpr (.inr ⟨_,rfl,term_le h⟩)
  | _,_,.position h => by rw [toAt]; exact has_mv.mpr (.inl (eps_le h))
  | _,_,.coefficient h => by rw [toAt]; exact has_mv.mpr (.inr (.inl (eps_le h)))
  | _,_,.amount h => by rw [toAt]; exact has_mv.mpr (.inr (.inr (.inl (term_le h))))
  | _,_,.ixVal h => by rw [tm_one,toAt,toAt]; exact has_mv.mpr (.inr (.inr (.inr (.inl ⟨_,rfl,term_le h⟩))))
  | _,_,.val l h k m => by
    have a := eps_le h; have b := eps_le k
    rw [tm_one] at a b
    rw [tm_one,toAt,toAt]; exact has_mv.mpr (.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,l,a,b,term_le m⟩))))
theorem term_le : ∀ {s t : Term}, NarrowTerm s t → Tm.le (toTm s) (toTm t) = true
  | _,_,.zero => by rw [toTm]; exact le_z.mpr rfl
  | _,_,.exponent h k => by rw [tm_append,toTm]; exact le_pw.mpr (.inl ⟨_,_,rfl,term_le h,term_le k⟩)
  | _,_,.pow h k => by rw [toTm,toTm]; exact le_pw.mpr (.inr ⟨_,_,rfl,term_le h,term_le k⟩)
  | _,_,.eps h k => by rw [tm_append,toTm]; exact le_at.mpr ⟨_,_,rfl,eps_le h,term_le k⟩
end
mutual
theorem le_eps : ∀ (a : Eps) {s : Term}, At.has (toTm s) (toAt a) = true → NarrowEps s a
  | .C, s, h => by
    rw [toAt] at h
    rcases has_sd.mp h with h|h
    · rw [← of_tm s,h,ofTm]; exact .zero
    · rw [one_of h,ofAt]; exact .same
  | .ix t, s, h => by
    rw [toAt] at h
    rcases has_ix.mp h with h|⟨c,e,h⟩
    · exact .index (le_term t h)
    · rw [one_of e,ofAt]; exact .ix (le_term t (by rw [tm_of]; exact h))
  | .val n p q t, s, h => by
    rw [toAt] at h
    rcases has_mv.mp h with h|h|h|⟨c,e,h⟩|⟨i,p',q',c,e,l,h,k,m⟩
    · exact .position (le_eps p h)
    · exact .coefficient (le_eps q h)
    · exact .amount (le_term t h)
    · rw [one_of e,ofAt]; exact .ixVal (le_term t (by rw [tm_of]; exact h))
    · rw [one_of e,ofAt]
      exact .val l (le_eps p (by rw [tm_one,at_of]; exact h)) (le_eps q (by rw [tm_one,at_of]; exact k)) (le_term t (by rw [tm_of]; exact m))
theorem le_term : ∀ (t : Term) {s : Term}, Tm.le (toTm s) (toTm t) = true → NarrowTerm s t
  | .zero, s, h => by
    rw [toTm] at h
    rw [← of_tm s,le_z.mp h,ofTm]; exact .zero
  | .pow e r, s, h => by
    rw [toTm] at h
    rcases le_pw.mp h with ⟨x,y,p,h,k⟩|⟨d,u,p,h,k⟩
    · rw [app_of p]; exact .exponent (le_term e (by rw [tm_of]; exact h)) (le_term r (by rw [tm_of]; exact k))
    · rw [← of_tm s,p,ofTm]; exact .pow (le_term e (by rw [tm_of]; exact h)) (le_term r (by rw [tm_of]; exact k))
  | .eps a r, s, h => by
    rw [toTm] at h
    obtain ⟨x,y,p,h,k⟩ := le_at.mp h
    rw [app_of p]; exact .eps (le_eps a (by rw [tm_of]; exact h)) (le_term r (by rw [tm_of]; exact k))
end
/-- **The narrow covering is `covW`.** -/
theorem narrow_iff (p : Wide.OrdW P) (q : Wide.OrdW Q) : Narrow P Q ↔ covW P Q p q = true := by
  constructor
  · rintro ⟨s,t,hs,ht,rs,rt,h⟩
    have := term_le h
    rwa [(term_iff p s).mp ⟨hs,rs⟩,(term_iff q t).mp ⟨ht,rt⟩] at this
  · intro h
    have a := (term_iff p (ofTm (back (termW P p)))).mpr (tm_of _)
    have b := (term_iff q (ofTm (back (termW Q q)))).mpr (tm_of _)
    exact ⟨_,_,a.1,b.1,a.2,b.2,le_term _ (by rw [tm_of,tm_of]; exact h)⟩

theorem narrowKnown : NarrowKnown := by
  refine ⟨fun P Q ⟨s,t,a,b,c,d,h⟩ => ⟨s,t,a,b,c,d,narrow_term h⟩,?_,fun P p => (narrow_iff (wide_of p) (wide_of p)).mpr (Wide.covW_refl _),
    fun P Q R p q r h k => (narrow_iff (wide_of p) (wide_of r)).mpr (Wide.covW_trans ((narrow_iff _ (wide_of q)).mp h) ((narrow_iff _ _).mp k)),fun P Q x y p q hx hy => ?_,fun P h => ?_⟩
  · obtain ⟨P,Q,p,q,hP,hQ,_,n,l⟩ := covL_onlyP
    refine ⟨P,Q,of_wide (Wide.ordP_ordW p),of_wide (Wide.ordP_ordW q),(wide_rank (Wide.ordP_ordW p)).mpr hP,(wide_rank (Wide.ordP_ordW q)).mpr (by rw [C_eq]; exact hQ),(covered_iff _ _).mpr l,?_⟩
    rw [narrow_iff (Wide.ordP_ordW p) (Wide.ordP_ordW q),n]; exact Bool.false_ne_true
  · rw [narrow_iff (wide_of p) (wide_of q),narrow_iff (wide_of q) (wide_of p)]
    exact Wide.covW_equiv _ _ ((wide_rank (wide_of p)).mp hx) ((wide_rank (wide_of q)).mp hy)
  · obtain ⟨i,j,l,k⟩ := Wide.covW_wqo P fun i => wide_of (h i)
    exact ⟨i,j,l,(narrow_iff _ _).mpr k⟩

/-! ## The recursive class -/

mutual
theorem pure_iff : ∀ (e : PlainMore.Expr) {m : ℕ}, e.Ok m → (Pure e ↔ Printable m (PlainMore.toE e))
  | .C, _, _ => by rw [PlainMore.toE]; exact ⟨fun _ => trivial,fun _ => trivial⟩
  | .S n p q c, m, h => by
    obtain ⟨l,hp,hq,hc,_⟩ := h
    rw [PlainMore.toE,Pure,pure_iff p hp,pure_iff q hq,pureSum_iff c hc]
    exact ⟨fun h => ⟨l,h⟩,fun h => h.2⟩
theorem pureSum_iff : ∀ (c : Sums) {m : ℕ}, c.Ok m → (PureSum c ↔ PrintableSum m (toC c))
  | .nil, _, _ => by rw [toC]; exact ⟨fun _ => trivial,fun _ => trivial⟩
  | .low f r, _, _ => by rw [toC]; exact ⟨fun h => h.elim,fun h => h.elim⟩
  | .high v f r, m, h => by
    rw [toC,PureSum,pure_iff v h.1,pureSum_iff r h.2.2]; exact Iff.rfl
end
mutual
theorem held_iff : ∀ (e : PlainMore.Expr) {m : ℕ}, e.Ok m → (PlainArith.Held e ↔ Calc.Gen.Held (PlainMore.toE e))
  | .C, _, _ => by rw [PlainMore.toE]; exact ⟨fun _ => trivial,fun _ => trivial⟩
  | .S n p q c, m, h => by
    obtain ⟨l,hp,hq,hc,_⟩ := h
    rw [PlainMore.toE,PlainArith.Held,held_iff p hp,held_iff q hq,heldSum_iff c hc,pure_iff p hp,pure_iff q hq]
    have e : c = .nil ↔ toC c = [] := by cases c <;> simp [toC]
    rw [e]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,fun z => ⟨Nat.zero_le _,(d z).1,(d z).2,trivial⟩⟩,fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,fun z => ⟨(d z).2.1,(d z).2.2.1⟩⟩⟩
theorem heldSum_iff : ∀ (c : Sums) {m : ℕ}, c.Ok m → (HeldSum c ↔ HeldS (toC c))
  | .nil, _, _ => by rw [toC]; exact ⟨fun _ => trivial,fun _ => trivial⟩
  | .low f r, _, h => by rw [toC,HeldSum,heldSum_iff r h.2.2]; exact Iff.rfl
  | .high v f r, _, h => by rw [toC,HeldSum,held_iff v h.1,heldSum_iff r h.2.2]; exact Iff.rfl
end

/-- **"Attained" is the condition of the library.** -/
theorem attained_desc {c : Sums} (h : c.Index) {D : Calc.Gen.Desc} (ok : D.Ok) (e : D.sum = toC c) : Attained c ↔ Calc.Gen.Att D := by
  cases D with
  | low f =>
    have s : c.Small := (small_sums c).mpr (by rw [← e]; exact ⟨noteC_sorted f.1 f.2,clean_none _ (noteC_none f.1),noteC_none f.1⟩)
    have v : c.val = f.repr := by rw [sums_val,← e]; exact noteC_val f.1 f.2
    unfold Attained
    rw [v]
    exact ⟨fun h => h.elim (fun h => h.2) fun h => (h.1 s).elim,fun h => .inl ⟨s,h⟩⟩
  | idx d =>
    have e : d = toC c := e
    subst e
    obtain ⟨_,_,_,_,_,l⟩ := ok
    cases c with
    | nil => rw [toC] at l; cases l
    | low f r => rw [toC] at l; cases l
    | high v f r =>
      have n : ¬ (Sums.high v f r).Small := fun h => h
      unfold Attained
      rw [heldSum_iff _ h]
      exact ⟨fun h => h.elim (fun h => (n h.1).elim) fun h => h.2,fun h => .inr ⟨n,h⟩⟩

theorem ranksOfClass : RanksOfClass := fun x => by
  have a : (∃ P, RecTape P ∧ PlainRank P x) ↔ ∃ P, TreeIn P ∧ HasRankRaw P x := exists_congr fun P => by
    rw [← recTape_iff]; exact and_congr_right fun h => rec_rank h
  rw [a,class_ranks]
  constructor
  · rintro ⟨D,ok,h,rfl⟩
    have e : D.sum = toC (ofC D.sum) := by rw [toC_of]
    have i := (index_iff _).mpr ⟨D,ok,e⟩
    exact ⟨_,i,(attained_desc i ok e).mpr h,desc_val e⟩
  · rintro ⟨c,i,h,rfl⟩
    obtain ⟨D,ok,e⟩ := (index_iff c).mp i
    exact ⟨D,ok,(attained_desc i ok e).mp h,desc_val e⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

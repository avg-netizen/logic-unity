import PlainMoreRows
import LogicUnity.CrossRepo.RoadCrossRootWqoZtree
import LogicUnity.CrossRepo.RoadCrossRootOpsReachComp

/-! # The covering, and tapes outside `OrdA`: agreement and proofs

`cov_eps`, `cov_term`: the inductive relations are the program `Tm.ll` of the library. `covered_iff`: `Covered` is `covL`. `coveringKnown`, `outsideKnown`, `farKnown`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore

open PlainMain
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count (FarA ordA_far far_spec)
open LogicUnity.CrossRepo.RoadCrossRoot.Comp (far_re)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide (At Tm back back_spec termW termW_spec covL ll_z ll_pw ll_at hl_sd hl_ix hl_mv)
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open Alexander313.Carlson (coreBound)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {P Q : Tape} {x y : O}

mutual
def toAt : Eps → At
  | .C => .sd
  | .ix t => .ix (toTm t)
  | .val n p q t => .mv n (toAt p) (toAt q) (toTm t)
def toTm : Term → Tm
  | .zero => .z
  | .pow e r => .pw (toTm e) (toTm r)
  | .eps a r => .at (toAt a) (toTm r)
end
mutual
def ofAt : At → Eps
  | .sd => .C
  | .ix t => .ix (ofTm t)
  | .mv n p q t => .val n (ofAt p) (ofAt q) (ofTm t)
def ofTm : Tm → Term
  | .z => .zero
  | .pw e r => .pow (ofTm e) (ofTm r)
  | .at a r => .eps (ofAt a) (ofTm r)
end
mutual
theorem at_of : ∀ a : At, toAt (ofAt a) = a
  | .sd => by rw [ofAt,toAt]
  | .ix t => by rw [ofAt,toAt,tm_of t]
  | .mv n p q t => by rw [ofAt,toAt,at_of p,at_of q,tm_of t]
theorem tm_of : ∀ t : Tm, toTm (ofTm t) = t
  | .z => by rw [ofTm,toTm]
  | .pw e r => by rw [ofTm,toTm,tm_of e,tm_of r]
  | .at a r => by rw [ofTm,toTm,at_of a,tm_of r]
end
mutual
theorem of_at : ∀ a : Eps, ofAt (toAt a) = a
  | .C => by rw [toAt,ofAt]
  | .ix t => by rw [toAt,ofAt,of_tm t]
  | .val n p q t => by rw [toAt,ofAt,of_at p,of_at q,of_tm t]
theorem of_tm : ∀ t : Term, ofTm (toTm t) = t
  | .zero => by rw [toTm,ofTm]
  | .pow e r => by rw [toTm,ofTm,of_tm e,of_tm r]
  | .eps a r => by rw [toTm,ofTm,of_at a,of_tm r]
end
theorem above_sec (n : ℕ) (p q c : O) : above (veb (fam n) p q) p c = sectionAfter (stage εF n) p q c := by rw [veb_fam]; rfl
mutual
theorem at_val : ∀ a : Eps, a.value = (toAt a).val
  | .C => by rw [toAt,Eps.value,At.val,C_eq]
  | .ix t => by rw [toAt,Eps.value,At.val,tm_val t]
  | .val n p q t => by rw [toAt,Eps.value,At.val,above_sec,at_val p,at_val q,tm_val t]
theorem tm_val : ∀ t : Term, t.value = (toTm t).val
  | .zero => by rw [toTm,Term.value,Tm.val]
  | .pow e r => by rw [toTm,Term.value,Tm.val,tm_val e,tm_val r]
  | .eps a r => by rw [toTm,Term.value,Tm.val,at_val a,tm_val r]
end
mutual
theorem at_normal : ∀ a : Eps, a.Normal ↔ (toAt a).Nf
  | .C => by rw [toAt,Eps.Normal,At.Nf]
  | .ix t => by rw [toAt,Eps.Normal,At.Nf,tm_normal t,tm_val t]
  | .val n p q t => by rw [toAt,Eps.Normal,At.Nf,at_normal p,at_normal q,tm_normal t,Eps.value,above_sec,at_val p,at_val q,tm_val t,C_eq]
theorem tm_normal : ∀ t : Term, t.Normal ↔ (toTm t).Nf
  | .zero => by rw [toTm,Term.Normal,Tm.Nf]
  | .pow e r => by rw [toTm,Term.Normal,Tm.Nf,tm_normal e,tm_normal r,tm_val e,tm_val r]
  | .eps a r => by rw [toTm,Term.Normal,Tm.Nf,at_normal a,tm_normal r,at_val a,tm_val r]
end
theorem tm_append : ∀ s t : Term, toTm (s.append t) = (toTm s).app (toTm t)
  | .zero, t => by rw [Term.append,toTm,Tm.app]
  | .pow e r, t => by rw [Term.append,toTm,toTm,Tm.app,tm_append r t]
  | .eps a r, t => by rw [Term.append,toTm,toTm,Tm.app,tm_append r t]
theorem app_of {s : Term} {x y : Tm} (h : x.app y = toTm s) : s = (ofTm x).append (ofTm y) := by
  rw [← of_tm s,← h,← of_tm ((ofTm x).append (ofTm y)),tm_append,tm_of,tm_of]
theorem one_of {s : Term} {a : At} (h : toTm s = .at a .z) : s = .one (ofAt a) := by rw [← of_tm s,h,ofTm,ofTm]
theorem tm_one (a : Eps) : toTm (.one a) = .at (toAt a) .z := by rw [Term.one,toTm,toTm]

mutual
theorem eps_ll : ∀ {s : Term} {a : Eps}, CovEps s a → At.hl (toTm s) (toAt a) = true
  | _,_,.zero => by rw [toTm,toAt]; exact hl_sd.mpr (.inl rfl)
  | _,_,.same => by rw [tm_one,toAt]; exact hl_sd.mpr (.inr (.inl rfl))
  | _,_,.first => by simp only [toAt,toTm]; exact hl_sd.mpr (.inr (.inr rfl))
  | _,_,.index h => by rw [toAt]; exact hl_ix.mpr (.inl (term_ll h))
  | _,_,.ix h => by rw [tm_one,toAt,toAt]; exact hl_ix.mpr (.inr ⟨_,rfl,term_ll h⟩)
  | _,_,.position h => by rw [toAt]; exact hl_mv.mpr (.inl (eps_ll h))
  | _,_,.coefficient h => by rw [toAt]; exact hl_mv.mpr (.inr (.inl (eps_ll h)))
  | _,_,.amount h => by rw [toAt]; exact hl_mv.mpr (.inr (.inr (.inl (term_ll h))))
  | _,_,.ixVal h => by rw [tm_one,toAt,toAt]; exact hl_mv.mpr (.inr (.inr (.inr (.inl ⟨_,rfl,term_ll h⟩))))
  | _,_,.val l h k m => by
    have a := eps_ll h; have b := eps_ll k
    rw [tm_one] at a b
    rw [tm_one,toAt,toAt]; exact hl_mv.mpr (.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,l,a,b,term_ll m⟩))))
theorem term_ll : ∀ {s t : Term}, CovTerm s t → Tm.ll (toTm s) (toTm t) = true
  | _,_,.zero => by rw [toTm]; exact ll_z.mpr rfl
  | _,_,.exponent h k => by rw [tm_append,toTm]; exact ll_pw.mpr (.inl ⟨_,_,rfl,term_ll h,term_ll k⟩)
  | _,_,.pow h k => by rw [toTm,toTm]; exact ll_pw.mpr (.inr ⟨_,_,rfl,term_ll h,term_ll k⟩)
  | _,_,.eps h k => by rw [tm_append,toTm]; exact ll_at.mpr ⟨_,_,rfl,eps_ll h,term_ll k⟩
end
mutual
theorem ll_eps : ∀ (a : Eps) {s : Term}, At.hl (toTm s) (toAt a) = true → CovEps s a
  | .C, s, h => by
    rw [toAt] at h
    rcases hl_sd.mp h with h|h|h
    · rw [← of_tm s,h,ofTm]; exact .zero
    · rw [one_of h,ofAt]; exact .same
    · rw [one_of h,ofAt,ofTm]; exact .first
  | .ix t, s, h => by
    rw [toAt] at h
    rcases hl_ix.mp h with h|⟨c,e,h⟩
    · exact .index (ll_term t h)
    · rw [one_of e,ofAt]; exact .ix (ll_term t (by rw [tm_of]; exact h))
  | .val n p q t, s, h => by
    rw [toAt] at h
    rcases hl_mv.mp h with h|h|h|⟨c,e,h⟩|⟨i,p',q',c,e,l,h,k,m⟩
    · exact .position (ll_eps p h)
    · exact .coefficient (ll_eps q h)
    · exact .amount (ll_term t h)
    · rw [one_of e,ofAt]; exact .ixVal (ll_term t (by rw [tm_of]; exact h))
    · rw [one_of e,ofAt]
      exact .val l (ll_eps p (by rw [tm_one,at_of]; exact h)) (ll_eps q (by rw [tm_one,at_of]; exact k)) (ll_term t (by rw [tm_of]; exact m))
theorem ll_term : ∀ (t : Term) {s : Term}, Tm.ll (toTm s) (toTm t) = true → CovTerm s t
  | .zero, s, h => by
    rw [toTm] at h
    rw [← of_tm s,ll_z.mp h,ofTm]; exact .zero
  | .pow e r, s, h => by
    rw [toTm] at h
    rcases ll_pw.mp h with ⟨x,y,p,h,k⟩|⟨d,u,p,h,k⟩
    · rw [app_of p]; exact .exponent (ll_term e (by rw [tm_of]; exact h)) (ll_term r (by rw [tm_of]; exact k))
    · rw [← of_tm s,p,ofTm]; exact .pow (ll_term e (by rw [tm_of]; exact h)) (ll_term r (by rw [tm_of]; exact k))
  | .eps a r, s, h => by
    rw [toTm] at h
    obtain ⟨x,y,p,h,k⟩ := ll_at.mp h
    rw [app_of p]; exact .eps (ll_eps a (by rw [tm_of]; exact h)) (ll_term r (by rw [tm_of]; exact k))
end

theorem ordW_valid (p : PlainMain.OrdW P) : RawBLPWellFormed.Valid P := (termW_spec (ordW_eq ▸ p : Wide.OrdW P)).valid
/-- The term of the library is the normal term of the rank. -/
theorem term_iff (p : Wide.OrdW P) (t : Term) : (t.Normal ∧ PlainRank P t.value) ↔ toTm t = back (termW P p) := by
  have s := termW_spec p
  obtain ⟨a,b⟩ := back_spec s.nf
  rw [rank_iff s.valid,tm_normal,tm_val]
  constructor
  · rintro ⟨h,r⟩
    exact Tm.inj _ _ h a ((hasRankRaw_unique r s.rank).trans b.symm)
  · intro e
    rw [e,b]; exact ⟨a,s.rank⟩
theorem covered_iff (p : Wide.OrdW P) (q : Wide.OrdW Q) : Covered P Q ↔ covL P Q p q = true := by
  constructor
  · rintro ⟨s,t,hs,ht,rs,rt,h⟩
    have := term_ll h
    rwa [(term_iff p s).mp ⟨hs,rs⟩,(term_iff q t).mp ⟨ht,rt⟩] at this
  · intro h
    have a := (term_iff p (ofTm (back (termW P p)))).mpr (tm_of _)
    have b := (term_iff q (ofTm (back (termW Q q)))).mpr (tm_of _)
    exact ⟨_,_,a.1,b.1,a.2,b.2,ll_term _ (by rw [tm_of,tm_of]; exact h)⟩

theorem coveringKnown : CoveringKnown := by
  unfold CoveringKnown
  rw [ordW_eq]
  refine ⟨fun P p => ⟨ofTm (back (termW P p)),(term_iff p _).mpr (tm_of _),fun t h => ?_⟩,fun P p => (covered_iff p p).mpr (Wide.covL_refl p),
    fun P Q R p q r h k => (covered_iff p r).mpr (Wide.covL_trans ((covered_iff p q).mp h) ((covered_iff q r).mp k)),fun P Q x y p q hx hy => ?_,fun P h => ?_⟩
  · rw [← (term_iff p t).mp h,of_tm]
  · have hx := (rank_iff (termW_spec p).valid).mp hx
    have hy := (rank_iff (termW_spec q).valid).mp hy
    rw [covered_iff p q,covered_iff q p]
    exact ⟨fun h => Wide.covL_rank h hx hy,Wide.covL_equiv p q hx hy⟩
  · obtain ⟨i,j,l,k⟩ := Wide.covL_wqo P h
    exact ⟨i,j,l,(covered_iff _ _).mpr k⟩

/-! ## Outside -/

theorem outsideKnown : OutsideKnown := by
  unfold OutsideKnown
  rw [ordA_eq,ordW_eq]
  obtain ⟨_,v,_,r,o⟩ := Count.sevenT_spec
  obtain ⟨_,v',_,r',o',_⟩ := Count.eightT_spec
  obtain ⟨vq,rq,oq,pi,_,c⟩ := Count.farQ_spec
  have e : seven = Count.sevenT := by decide
  have e' : seven ++ [([0,1,2,7,8,9],3)] = Count.eightT := by decide
  rw [e',e]
  refine ⟨⟨valid_iff.mpr v,o,(rank_iff v).mpr ?_⟩,⟨valid_iff.mpr v',o',(rank_iff v').mpr r'⟩,Count.farP,Count.farQ,pi,?_,oq,by decide,(rank_iff vq).mpr ?_⟩
  · exact_mod_cast r
  · exact (reached_iff (valid_iff.mpr (termW_spec pi).valid)).mpr (.call ⟨0,c⟩)
  · rw [C_eq]; exact rq
theorem far_iff : PlainMore.Far P ↔ FarA P := by
  unfold PlainMore.Far FarA
  rw [ordA_eq]
  refine exists_congr fun Q => and_congr_right fun h => reached_iff ?_
  exact valid_iff.mpr (FarA.valid (ordA_far h))
theorem farKnown : FarKnown := by
  have e : PlainMore.Far = FarA := funext fun _ => propext far_iff
  unfold FarKnown
  rw [e,ordA_eq,H_eq]
  obtain ⟨a,b,c,d,r⟩ := far_spec
  refine ⟨a,⟨_,b⟩,fun P h => ⟨valid_iff.mpr (d P h),?_⟩,fun x l => ?_,fun P Q i h k => c P Q i h (by rwa [call_eq (d P h)] at k),far_re⟩
  · obtain ⟨x,s,l⟩ := h.low
    exact ⟨x,l,(rank_iff (d P h)).mpr s⟩
  · obtain ⟨P,h,s⟩ := (r x).mpr l
    exact ⟨P,h,(rank_iff (d P h)).mpr s⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.coveringKnown
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.outsideKnown
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.farKnown

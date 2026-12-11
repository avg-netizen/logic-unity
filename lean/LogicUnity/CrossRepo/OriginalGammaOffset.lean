import LogicUnity.CrossRepo.OriginalGammaGadget
import Proofs.Dec8.IV6BandReachContinuity

/-! Ordinal offsets below the next full base copy immediately above the original Gamma gadget's
least endpoint. Unity's least-partner bound supplies necessity under
finite copies; Lineages' epsilon-band transport supplies sufficiency. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6

private abbrev O := Ordinal.{0}
variable {R : Rows}

def gammaOffset (a r : O) : O := a*a+a+r

private theorem fixedEps {a : O} (hg : veblen a 0 = a) : (ω : O)^a=a := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  rw [← veblen_zero_apply]
  simpa only [hg] using veblen_veblen_of_lt hp (0 : O)

private theorem mul_two_ordinal (a : O) : a*((2:ℕ):O)=a+a := by
  rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,mul_add,mul_one]

private theorem belowSquareAndTail {a n : O} (ea : (ω : O)^a=a) (na : n < a) :
    a < a*a ∧ a+n < a*a := by
  have wa := omega_lt_of_epsilon ea
  have ap : 0 < a := omega0_pos.trans wa
  have aa : a < a*a := by simpa only [mul_one] using
    (isNormal_mul_right ap).strictMono (one_lt_omega0.trans wa)
  have leA : a+a ≤ a*a := by
    rw [← mul_two_ordinal a]
    exact (isNormal_mul_right ap).monotone ((natCast_lt_omega0 2).le.trans wa.le)
  exact ⟨aa,((isNormal_add_right a).strictMono na).trans_le leA⟩

private noncomputable def squareTailTerm (n : O) : BandTerm :=
  if n=0 then .root else .node .root 1 (.old n)

private noncomputable def gammaOffsetTerm (n : O) : BandTerm :=
  .node (.node .root 2 (.old 0)) 1 (squareTailTerm n)

private theorem squareTailTerm_val {a : O} (ea : (ω : O)^a=a) (n : O) :
    (squareTailTerm n).val a = a+n := by
  by_cases h : n=0 <;> simp [squareTailTerm,h,BandTerm.val,ea]

private theorem gammaOffsetTerm_val {a : O} (ea : (ω : O)^a=a) (n : O) :
    (gammaOffsetTerm n).val a = gammaOffset a n := by
  have atwo : a*((2:ℕ):O)=a+a := by
    rw [Nat.cast_ofNat,← one_add_one_eq_two,mul_add,mul_one]
  simp only [gammaOffsetTerm,BandTerm.val,ea,Nat.cast_one,mul_one,add_zero,
    atwo,opow_add,squareTailTerm_val ea,gammaOffset,add_assoc]

private theorem gammaOffsetTerm_valid {a n : O} (ea : (ω : O)^a=a) (na : n < a) :
    (gammaOffsetTerm n).Valid a := by
  obtain ⟨aa,tailBound⟩ := belowSquareAndTail ea na
  have a0 : 0 < a := omega0_pos.trans (omega_lt_of_epsilon ea)
  have tail : (squareTailTerm n).Valid a := by
    by_cases h : n=0
    · simp [squareTailTerm,h,BandTerm.Valid]
    · simp only [squareTailTerm,if_neg h,BandTerm.Valid,BandTerm.val,ea,Nat.cast_one,
        mul_one,true_and]
      exact ⟨na,le_rfl,by decide,na,lt_add_of_pos_right a (pos_of_ne_zero h)⟩
  have tw : (BandTerm.node .root 2 (.old 0)).val a=a+a := by
    simp only [BandTerm.val,ea,add_zero,mul_two_ordinal]
  have head : (BandTerm.node .root 2 (.old 0)).Valid a := by
    change True ∧ 0 < a ∧ a ≤ a ∧ 0 < 2 ∧ 0 < ω^a ∧ a<(BandTerm.node .root 2 (.old 0)).val a
    rw [tw,ea]
    exact ⟨trivial,a0,le_rfl,by decide,a0,lt_add_of_pos_right a a0⟩
  have base : a < a*a+(a+n) := aa.trans_le le_self_add
  have go := gammaOffsetTerm_val ea n
  change (BandTerm.node .root 2 (.old 0)).Valid a ∧ (squareTailTerm n).Valid a ∧
    a≤(BandTerm.node .root 2 (.old 0)).val a ∧ 0 < 1 ∧
    (squareTailTerm n).val a < ω^((BandTerm.node .root 2 (.old 0)).val a) ∧
    a<(gammaOffsetTerm n).val a
  rw [tw,opow_add,ea,squareTailTerm_val ea,go,gammaOffset,add_assoc]
  exact ⟨head,tail,le_self_add,by decide,tailBound,base⟩

/-- Going just one step past a Gamma offset reflects the previous
offset cofinally below the source, at genuine Gamma bases. -/
theorem gamma_offset_succ_reflects (hR : presents (· ≤ 1) true R) {a n : O}
    (ea : (ω : O)^a=a) (na : n < a) (reach : R 1 a (gammaOffset a (n+1))) :
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ n < d ∧ veblen d 0=d ∧ R 1 d (gammaOffset d n) := by
  classical
  intro p pa
  let b := a*a
  let v := b+a
  let u := gammaOffset a n
  have step : gammaOffset a (n+1)=Order.succ u := by
    simp [gammaOffset,u,Order.succ_eq_add_one,add_assoc]
  have ab : a < b := (belowSquareAndTail ea na).1
  have bv : b ≤ v := le_self_add
  have vu : v ≤ u := le_self_add
  have asu : a < Order.succ u := ab.trans_le (bv.trans (vu.trans (Order.le_succ u)))
  let F : Finset O := {p,a,b,v,u,n}
  have cut (x : O) (hx : x∈F) : x < gammaOffset a (n+1) := by
    rw [step]
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pa.trans asu
    · exact asu
    · exact (bv.trans vu).trans_lt (Order.lt_succ u)
    · exact vu.trans_lt (Order.lt_succ u)
    · exact Order.lt_succ u
    · exact na.trans asu
  obtain ⟨f,bound,fix,ord,row,add⟩ :=
    ((Proofs.N61.rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F cut
  have fp : f p=p := fix p (by simp [F]) pa
  have fn : f n=n := fix _ (by simp [F]) na
  have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x < y) : f x < f y :=
    lt_of_not_ge (fun ge => h.not_ge ((ord y hy x hx).mpr ge))
  have pd : p < f a := fp ▸ lt (by simp [F]) (by simp [F]) pa
  have da : f a < a := bound _ (by simp [F])
  have nd : n < f a := fn ▸ lt (by simp [F]) (by simp [F]) na
  have db : f a < f b := lt (by simp [F]) (by simp [F]) ab
  have dp : 0 < f a := zero_le.trans_lt pd
  have paB : R 1 a b := rowOne_between hR le_rfl ab.le
    ((cut b (by simp [F])).le) reach
  have bV : R 1 b v := ((epsilon_square_target_cap hR ea).2 v bv).mpr le_rfl
  have eV : f b+f a=f v :=
    (add rfl b (by simp [F]) a (by simp [F]) v (by simp [F])).mp rfl
  have eU : f v+n=f u := by
    rw [← fn]
    exact (add rfl v (by simp [F]) n (by simp [F]) u (by simp [F])).mp rfl
  have reachB : R 1 (f a) (f b) :=
    (row 1 le_rfl a (by simp [F]) b (by simp [F])).mp paB
  have reachV : R 1 (f b) (f b+f a) := eV ▸
    (row 1 le_rfl b (by simp [F]) v (by simp [F])).mp bV
  have toV : R 1 (f a) (f b+f a) := rowOne_transitive hR le_rfl reachB reachV
  have dg := (presented_gamma_gadget_iff hR).mp ⟨dp,f b,db,toV,reachV⟩
  have lb := (presented_gamma_gadget_least_partner hR dg).2 ⟨db,toV,reachV⟩
  have reachU : R 1 (f a) (f u) :=
    (row 1 le_rfl a (by simp [F]) u (by simp [F])).mp
      (rowOne_between hR le_rfl (ab.le.trans (bv.trans vu)) ((cut u (by simp [F])).le) reach)
  have leU : gammaOffset (f a) n ≤ f u := by
    rw [← eU,← eV,gammaOffset]
    exact add_le_add_left (add_le_add_left lb _) _
  have low : f a ≤ gammaOffset (f a) n :=
    (belowSquareAndTail (fixedEps dg) nd).1.le.trans (le_self_add.trans le_self_add)
  exact ⟨f a,pd,da,nd,dg,rowOne_between hR le_rfl low leU reachU⟩

/-- Exact successor step. Reaching the previous Gamma offset
cofinally is sufficient and necessary for reaching its successor. -/
theorem gamma_offset_succ_iff_cofinal (hR : presents (· ≤ 1) true R) {a n : O}
    (ea : (ω : O)^a=a) (na : n < a) :
    R 1 a (gammaOffset a (n+1)) ↔
      ∀ p < a, ∃ d, p < d ∧ d < a ∧ n < d ∧ veblen d 0=d ∧ R 1 d (gammaOffset d n) := by
  refine ⟨gamma_offset_succ_reflects hR ea na,?_⟩
  intro cofinal
  have step := rowOne_succ_of_cofinal_bandTerms hR ea (gammaOffsetTerm_valid ea na)
    (show (gammaOffsetTerm n).IsNew from trivial) (by
      intro p hp
      obtain ⟨d,pd,da,nd,dg,reach⟩ := cofinal p hp
      have de := fixedEps dg
      exact ⟨d,da,pd,de,gammaOffsetTerm_valid de nd,(gammaOffsetTerm_val de n).symm ▸ reach⟩)
  rw [gammaOffsetTerm_val ea,Order.succ_eq_add_one] at step
  simpa [gammaOffset,add_assoc] using step

private theorem gamma_le_offset (i r : O) : Γ_ i ≤ gammaOffset (Γ_ i) r := by
  let a : O := Γ_ i
  have ea := fixedEps (veblen_gamma_zero i)
  have ap := epsilon_pos ea
  exact (belowSquareAndTail ea ap).1.le.trans (le_self_add.trans le_self_add)

/-- Exact tail above the canonical square-plus-source endpoint. The
exponent measures the trailing omega power of the Gamma index, not
of the source ordinal. The index zero exception is essential. -/
theorem gamma_offset_iff_index (hR : presents (· ≤ 1) true R) :
    ∀ r i : O, r < Γ_ i →
      (R 1 (Γ_ i) (gammaOffset (Γ_ i) r) ↔
        (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i)) := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro i ra
    let a : O := Γ_ i
    have ea := fixedEps (veblen_gamma_zero i)
    have ap := epsilon_pos ea
    have base : R 1 a (a*a+a) :=
      (rowOne_square_plus_source_iff_gamma hR ea).mpr ⟨i,rfl⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨q,rfl⟩|lim
    · simpa [gammaOffset] using base
    · have qa : q < a := (Order.lt_succ q).trans ra
      rw [Order.succ_eq_add_one q, gamma_offset_succ_iff_cofinal hR ea qa]
      constructor
      · intro cof
        have ip : 0 < i := by
          apply pos_of_ne_zero
          intro iz
          obtain ⟨d,_,da,_,dg,_⟩ := cof 0 ap
          obtain ⟨j,hj⟩ := mem_range_gamma.mpr dg
          exact (not_lt_of_ge (monotone_gamma (show 0 ≤ j from zero_le))) (iz ▸ (hj ▸ da))
        have cm : CofinalMultiples ((ω:O)^q) i := by
          intro j ji
          obtain ⟨d,dj,da,qd,dg,dr⟩ := cof (Γ_ j) (strictMono_gamma ji)
          obtain ⟨k,hk⟩ := mem_range_gamma.mpr dg
          have jk : j < k := gamma_lt_gamma.mp (hk ▸ dj)
          have ki : k < i := gamma_lt_gamma.mp (hk ▸ da)
          obtain ⟨w,hw⟩ := ((ih q (Order.lt_succ _) k (hk ▸ qd)).mp (hk ▸ dr)).1
          exact ⟨w,hw ▸ jk,hw ▸ ki⟩
        refine ⟨?_,fun _ => ip⟩
        rw [← Order.succ_eq_add_one,opow_succ]
        exact (cofinalMultiples_iff (opow_pos _ omega0_pos) ip).mp cm
      · rintro ⟨dv,ip⟩ p pa
        have ip' := ip (by rw [← Order.succ_eq_add_one]; exact zero_le.trans_lt (Order.lt_succ _))
        have cm : CofinalMultiples ((ω:O)^q) i :=
          (cofinalMultiples_iff (opow_pos _ omega0_pos) ip').mpr
            (by simpa only [← Order.succ_eq_add_one,opow_succ] using dv)
        have il := limit_of_cofinal_above ip' (fun x xi => by
          obtain ⟨w,xw,wi⟩ := cm x xi
          exact ⟨_,wi,xw⟩)
        obtain ⟨x,xi,px⟩ := (isNormal_gamma.lt_iff_exists_lt il).mp (max_lt pa qa)
        obtain ⟨w,xw,wi⟩ := cm x xi
        let j := (ω:O)^q*w
        have gd : max p q < Γ_ j := px.trans (strictMono_gamma xw)
        have qj := (le_max_right p q).trans_lt gd
        have reach := (ih q (Order.lt_succ _) j qj).mpr ⟨⟨w,rfl⟩,fun _=>zero_le.trans_lt xw⟩
        exact ⟨Γ_ j,(le_max_left p q).trans_lt gd,strictMono_gamma wi,qj,veblen_gamma_zero j,reach⟩
    · let S := a*a+a
      have low : a ≤ S := by simpa only [gammaOffset,add_zero,S,a] using gamma_le_offset i 0
      constructor
      · intro reach
        have below {q : O} (qr : q < r) : R 1 a (gammaOffset a q) :=
          rowOne_between hR le_rfl (gamma_le_offset i q)
            ((isNormal_add_right S).monotone qr.le) reach
        have one := Ordinal.one_lt_of_isSuccLimit lim
        have ip := ((ih 1 one i (one.trans ra)).mp (below one)).2 zero_lt_one
        exact ⟨(limit_power_dvd lim).mpr
          (fun q qr _ => ((ih q qr i (qr.trans ra)).mp (below qr)).1),fun _ => ip⟩
      · rintro ⟨dv,ip⟩
        change R 1 a (S+r)
        apply rowOne_right_at_limit hR le_rfl (low.trans_lt (lt_add_of_pos_right S lim.bot_lt))
          (fun _ h => (isSuccLimit_add S lim).isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bR
        by_cases bS : b < S
        · exact rowOne_between hR le_rfl ab bS.le base
        · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt bS)
          have qr : b-S < r := (isNormal_add_right S).strictMono.lt_iff_lt.mp (eq.symm ▸ bR)
          have rr := (ih (b-S) qr i (qr.trans ra)).mpr
            ⟨(power_dvd_power qr.le).trans dv,fun _ => ip lim.bot_lt⟩
          exact eq ▸ rr

/-- Reaching the entire second source copy beyond the square forces the
Gamma index to equal the source itself, and that fixed point suffices. -/
theorem gamma_square_two_sources_iff_fixed (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a=a) : R 1 a (a*a+a+a) ↔ Γ_ a=a := by
  have ap := epsilon_pos ea
  have al := epsilon_is_limit ea
  let S := a*a+a
  have as' : a ≤ S := (belowSquareAndTail ea ap).1.le.trans le_self_add
  constructor
  · intro reach
    have ag : a ∈ Set.range gamma := (rowOne_square_plus_source_iff_gamma hR ea).mp
      (rowOne_between hR le_rfl as' le_self_add reach)
    obtain ⟨i,ie⟩ := ag
    have tail (r : O) (ra : r < a) : (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i) := by
      apply (gamma_offset_iff_index hR r i (ie ▸ ra)).mp
      rw [ie]
      exact rowOne_between hR le_rfl (as'.trans le_self_add)
        ((isNormal_add_right S).monotone ra.le) reach
    have ip := (tail 1 (Ordinal.one_lt_of_isSuccLimit al)).2 zero_lt_one
    have div := (limit_power_dvd al).mpr (fun r ra _=> (tail r ra).1)
    have ai : a ≤ i := Ordinal.le_of_dvd ip.ne' (ea ▸ div)
    have ia : i ≤ a := ie ▸ strictMono_gamma.le_apply
    exact (le_antisymm ai ia).symm ▸ ie
  · intro fix
    change R 1 a (S+a)
    apply rowOne_right_at_limit hR le_rfl (as'.trans_lt (lt_add_of_pos_right S ap))
      (fun _ h => (isSuccLimit_add S al).isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b hb hB
    by_cases early : b < S
    · exact rowOne_between hR le_rfl hb early.le
        ((rowOne_square_plus_source_iff_gamma hR ea).mpr ⟨a,fix⟩)
    · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt early)
      have ra : b-S < a := (isNormal_add_right S).strictMono.lt_iff_lt.mp (eq.symm ▸ hB)
      have dv : (ω : O)^(b-S) ∣ a := (power_dvd_power ra.le).trans ⟨1,by simpa using ea.symm⟩
      have h := (gamma_offset_iff_index hR (b-S) a (fix.symm ▸ ra)).mpr ⟨dv,fun _=>ap⟩
      rw [fix] at h
      exact eq ▸ h

noncomputable def gammaShortCap (i : O) : O :=
  gammaOffset (Γ_ i) (if i=0 then 0 else trailingPower i)

/-- Exact cutoff for every Gamma base whose Gamma index is strictly
smaller than the base. In particular Gamma-zero stops at its original
one-offset gadget endpoint. -/
theorem gamma_short_cap_of_index_lt (hR : presents (· ≤ 1) true R)
    (i : O) (il : i < Γ_ i) :
    RowOneExactCap R (Γ_ i) (gammaShortCap i) := by
  let a : O := Γ_ i
  let c := if i=0 then 0 else trailingPower i
  have ea := fixedEps (veblen_gamma_zero i)
  have ap := epsilon_pos ea
  have ca : c < a := by
    by_cases ni : i=0
    · rw [show c=0 from if_pos ni]; exact ap
    · rw [show c=trailingPower i from if_neg ni]
      exact (trailingPower_le (pos_of_ne_zero ni)).trans_lt il
  have cs := (epsilon_is_limit ea).isSuccPrelimit.succ_lt ca
  have yes : R 1 a (gammaOffset a c) := by
    apply (gamma_offset_iff_index hR c i ca).mpr
    by_cases ni : i=0
    · simp [c,ni]
    · have ip := pos_of_ne_zero ni
      exact ⟨by simpa [c,ni] using (powOmega_dvd_trailingPower_iff ip (trailingPower i)).mpr le_rfl,
        fun _=>ip⟩
  have no : ¬ R 1 a (Order.succ (gammaOffset a c)) := by
    intro h
    have hc : R 1 a (gammaOffset a (Order.succ c)) := by
      simpa only [gammaOffset,Order.succ_eq_add_one,add_assoc] using h
    obtain ⟨dv,ip⟩ := (gamma_offset_iff_index hR (Order.succ c) i cs).mp hc
    have iP := ip (zero_le.trans_lt (Order.lt_succ _))
    have up := (powOmega_dvd_trailingPower_iff iP (Order.succ c)).mp dv
    exact (Order.lt_succ c).not_ge (up.trans_eq (show trailingPower i=c from (if_neg iP.ne').symm))
  exact ⟨gamma_le_offset i c,fun y ay => ⟨fun hy => by
    by_contra! h
    exact no (rowOne_between hR le_rfl ((gamma_le_offset i c).trans (Order.le_succ _))
      (Order.succ_le_of_lt h) hy),fun h => rowOne_between hR le_rfl ay h yes⟩⟩

private theorem two_offset_top (a : O) :
    nestedTop a (nestedPower a 0) 0 1 = a*a+a+a := by
  have sq : nestedPower a 0 = a*a := by
    change a^((2:ℕ):O)=a*a
    rw [opow_natCast,pow_two]
  rw [sq]
  simp [nestedTop,mul_add,mul_one,add_assoc]

/-- The original signed gadget with one partner and two copies of its
source offset is calibrated exactly by fixed points of the Gamma map. -/
theorem presented_two_offset_gadget_iff (hR : presents (· ≤ 1) true R) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) 0 0 1 a b) ↔ Γ_ a=a := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h => h),two_offset_top]
  refine ⟨fun ⟨g,r⟩ => (gamma_square_two_sources_iff_fixed hR (fixedEps g)).mp r,?_⟩
  intro fix
  have g : veblen a 0=a := mem_range_gamma.mp ⟨a,fix⟩
  exact ⟨g,(gamma_square_two_sources_iff_fixed hR (fixedEps g)).mpr fix⟩

/-- Least original two-offset source. The coordinate minimum is
simultaneously attained by its square partner. -/
theorem presented_two_offset_gadget_least (hR : presents (· ≤ 1) true R) :
    let a : O := nfp gamma 0
    IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 0 0 1 a b} a ∧
      IsLeast {b : O | ∃ v : Fin 1 → O, v 0=b ∧ SignedNestedGadgetAt (R 1) 0 0 1 a v} (a*a) := by
  dsimp only
  let a : O := nfp gamma 0
  have fixed : Γ_ a=a := nfp_fp isNormal_gamma 0
  have isGamma : veblen a 0=a := mem_range_gamma.mp ⟨a,fixed⟩
  have top : R 1 a (nestedTop a (nestedPower a 0) 0 1) := by
    rw [two_offset_top]
    exact (gamma_square_two_sources_iff_fixed hR (fixedEps isGamma)).mpr fixed
  have sign := presented_nested_power_signed hR (by decide) (fun _ h=>h) isGamma top
  have sq : nestedPower a 0=a*a := by change a^((2:ℕ):O)=a*a; rw [opow_natCast,pow_two]
  refine ⟨⟨⟨_,sign⟩,?_⟩,⟨⟨_,sq,sign⟩,?_⟩⟩
  · intro b hb
    exact nfp_le_fp monotone_gamma zero_le ((presented_two_offset_gadget_iff hR).mp hb).le
  · rintro b ⟨v,rfl,hv⟩
    have lb := (presented_nested_normalization hR (by decide) hv.toNestedGadgetAt).2.1 (0 : Fin 1)
    change nestedPower a 0 ≤ v 0 at lb
    rwa [sq] at lb

/-- One additional ordinary marker in the literal Unity pattern gives
the same ordinal as the least two-offset source in Lineages. -/
theorem raw_two_offset_gamma_rank :
    HasRankRaw (pat5 (place5 (gadgetTermSucc 1 [0]))) (nfp gamma (0 : O)) := by
  have shape : shapeOrd [0] = (1 : O) := by simp [shapeOrd]
  have no : ¬ IsSuccLimit (shapeOrd [0]) := by
    rw [shape]
    simpa only [Nat.cast_one] using (not_isSuccLimit_natCast (α := O) 1)
  have rank := bridge_gadget_succ 1 [0] no
  have rankOne : veblenWith (scale 1) 1 = gamma := by
    rw [veblenWith_one (calibrates 1).normal]
    rfl
  rwa [shape,veblenWith_add_one (calibrates 1).normal,rankOne,deriv_zero_right] at rank

/-- Exact agreement of the raw rank and the original signed reflection
problem at the first extended position beyond the Gamma-zero gadget. -/
theorem original_two_offset_gamma_bridge (hR : presents (· ≤ 1) true R) :
    let a : O := nfp gamma 0
    HasRankRaw (pat5 (place5 (gadgetTermSucc 1 [0]))) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 0 0 1 a b} a ∧
      IsLeast {b : O | ∃ v : Fin 1 → O, v 0=b ∧ SignedNestedGadgetAt (R 1) 0 0 1 a v} (a*a) :=
  ⟨raw_two_offset_gamma_rank, presented_two_offset_gadget_least hR⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.gamma_offset_succ_iff_cofinal

#print axioms LogicUnity.CrossRepo.gamma_offset_iff_index
#print axioms LogicUnity.CrossRepo.gamma_square_two_sources_iff_fixed

#print axioms LogicUnity.CrossRepo.gamma_short_cap_of_index_lt
#print axioms LogicUnity.CrossRepo.presented_two_offset_gadget_iff
#print axioms LogicUnity.CrossRepo.presented_two_offset_gadget_least

#print axioms LogicUnity.CrossRepo.original_two_offset_gamma_bridge

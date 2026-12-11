import LogicUnity.CrossRepo.OriginalGammaFiniteOffsets
import Proofs.Dec8.IV6ScaleTraces

/-! Ordinal source multipliers after the canonical Gamma square. The
finite multiplier witness from Lineages now replaces recording all
partial sums, which would not work at an infinite multiplier. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

def squareOrdinalTop (u a : O) : O := a*a+a*u
def squareOrdinalTail (u a r : O) : O := squareOrdinalTop u a+r

private theorem ordinalSquareLt {a : O} (ae : (ω : O)^a=a) : a < a*a := by
  simpa only [mul_one] using (isNormal_mul_right (epsilon_pos ae)).strictMono
    (one_lt_omega0.trans (omega_lt_of_epsilon ae))

private theorem ordinalTopLow {a : O} (ae : (ω : O)^a=a) (u : O) : a ≤ squareOrdinalTop u a :=
  (ordinalSquareLt ae).le.trans le_self_add

private theorem ordinalTailLow {a : O} (ae : (ω : O)^a=a) (u r : O) :
    a ≤ squareOrdinalTail u a r :=
  (ordinalTopLow ae u).trans le_self_add

private theorem ordinalBelowSquare {a u r : O} (ae : (ω : O)^a=a) (ua : u < a) (ra : r < a) :
    a*u+r < a*a := by
  have h := (isNormal_add_right (a*u)).strictMono ra
  rw [← mul_add_one] at h
  exact h.trans_le ((isNormal_mul_right (epsilon_pos ae)).monotone
    (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt ua))

private theorem gammaOrdinalEps {a : O} (g : veblen a 0=a) : (ω : O)^a=a := by
  have ap : 0 < a := veblen_pos.trans_eq g
  rw [← veblen_zero_apply]
  simpa only [g] using veblen_veblen_of_lt ap (0 : O)

private theorem ordinalTerm (u : O) (up : 0 < u) :
    ∃ T : O → BandTerm, (∀ r, (T r).IsNew) ∧ ∀ {a r : O},
     (ω : O)^a=a → u < a → r < a → (T r).Valid a ∧ (T r).val a=squareOrdinalTail u a r := by
  obtain ⟨U,_,valid⟩ := internal_mul_tail_term u up
  let T (r : O) := BandTerm.node (.node .root 2 (.old 0)) 1 (U r)
  refine ⟨T,fun _=>trivial,?_⟩
  intro a r ea ua ra
  have ap := epsilon_pos ea
  have two : a*((2:ℕ):O)=a+a := by
    rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,mul_add,mul_one]
  have tw : (BandTerm.node .root 2 (.old 0)).val a=a+a := by
    simp only [BandTerm.val,ea,add_zero,two]
  have head : (BandTerm.node .root 2 (.old 0)).Valid a := by
    change True ∧ 0 < a ∧ a ≤ a ∧ 0 < 2 ∧ 0 < ω^a ∧ a < (BandTerm.node .root 2 (.old 0)).val a
    rw [tw,ea]
    exact ⟨trivial,ap,le_rfl,by decide,ap,lt_add_of_pos_right a ap⟩
  obtain ⟨urt,ure⟩ := valid ea ua ra
  have ex : (ω : O)^((BandTerm.node .root 2 (.old 0)).val a)=a*a := by rw [tw,opow_add,ea]
  have val : (T r).val a=squareOrdinalTail u a r := by
    simp only [T,BandTerm.val,show (a : O)*((2:ℕ):O)=a+a from two,ea,add_zero,
      opow_add,Nat.cast_one,mul_one,ure,squareOrdinalTail,squareOrdinalTop,add_assoc]
  refine ⟨⟨head,urt,(le_self_add : a ≤ a+a).trans_eq tw.symm,by decide,?_,?_⟩,val⟩
  · rw [ure,ex]
    exact ordinalBelowSquare ea ua ra
  · rw [val]
    exact (ordinalSquareLt ea).trans_le (le_self_add.trans le_self_add)

/-- The copy of a transfinite source multiple is forced by the
underlying additive scale trace, not a finite list of source repeats. -/
theorem ordinal_tail_succ_reflect (hR : presents (· ≤ 1) true R) {u a r : O}
    (up : 0 < u) (ea : (ω : O)^a=a) (ua : u < a) (ra : r < a)
    (reach : R 1 a (squareOrdinalTail u a (r+1))) :
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ u < d ∧ r < d ∧ (ω : O)^d=d ∧
      R 1 d (squareOrdinalTail u d r) := by
  classical
  intro p pa
  obtain ⟨S,aS,uS,cap,force⟩ := finite_internal_scale_trace hR ea u up ua
  let b := a*a
  let v := b+a
  let w := b+a*u
  let t := squareOrdinalTail u a r
  let F : Finset O := ({0,p,a,b,v,w,u,r,t} : Finset O) ∪ S
  have ab : a < b := ordinalSquareLt ea
  have bw : b ≤ w := le_self_add
  have wt : w ≤ t := le_self_add
  have vw : v ≤ w := by
    have H := (isNormal_mul_right (epsilon_pos ea)).monotone (Order.one_le_iff_pos.mpr up)
    rw [mul_one] at H
    exact add_le_add_right H b
  have step : squareOrdinalTail u a (r+1)=Order.succ t := by
    simp only [squareOrdinalTail,t,Order.succ_eq_add_one,add_assoc]
  have bound (x : O) (hx : x∈F) : x < squareOrdinalTail u a (r+1) := by
    rw [step]
    apply (Order.lt_succ_iff).mpr
    rcases Finset.mem_union.mp hx with hx|hx
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact zero_le
      · exact pa.le.trans (ab.le.trans (bw.trans wt))
      · exact ab.le.trans (bw.trans wt)
      · exact bw.trans wt
      · exact vw.trans wt
      · exact wt
      · exact ua.le.trans (ab.le.trans (bw.trans wt))
      · exact ra.le.trans (ab.le.trans (bw.trans wt))
      · rfl
    · exact (cap _ hx).trans ((ordinalBelowSquare ea ua ((scaleTail_le u).trans_lt ua)).le.trans (bw.trans wt))
  obtain ⟨f,hf,fix,ord,row,add⟩ :=
    ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
  have fa : a∈F := by simp [F]
  have fb : b∈F := by simp [F]
  have fv : v∈F := by simp [F]
  have fw : w∈F := by simp [F]
  have fp : p∈F := by simp [F]
  have fU : u∈F := by simp [F]
  have fr : r∈F := by simp [F]
  have ft : t∈F := by simp [F]
  have inc {x : O} (hx : x∈S) : x∈F := Finset.mem_union_right _ hx
  have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x < y) : f x < f y :=
    lt_of_not_ge (fun ge => h.not_ge ((ord y hy x hx).mpr ge))
  have pd : p < f a := (fix p fp pa) ▸ lt fp fa pa
  have ud : u < f a := (fix u fU ua) ▸ lt fU fa ua
  have rd : r < f a := (fix r fr ra) ▸ lt fr fa ra
  have da : f a < a := hf a fa
  have fbgt : f a < f b := lt fa fb ab
  have inputB : R 1 b v := ((epsilon_square_target_cap hR ea).2 v le_self_add).mpr le_rfl
  have dB : R 1 (f a) (f b) :=
    (row 1 le_rfl a fa b fb).mp (rowOne_between hR le_rfl ab.le (bound b fb).le reach)
  have endB : R 1 (f b) (f b+f a) := by
    have eq := (add rfl b fb a fa v fv).mp rfl
    rw [eq]
    exact (row 1 le_rfl b fb v fv).mp inputB
  have together := rowOne_transitive hR le_rfl dB endB
  have dg := (presented_gamma_gadget_iff hR).mp ⟨zero_le.trans_lt pd,f b,fbgt,together,endB⟩
  have de := gammaOrdinalEps dg
  have sq := (presented_gamma_gadget_least_partner hR dg).2 ⟨fbgt,together,endB⟩
  have copy : AddCopy R 1 S f := by
    refine ⟨fun _ hx _ hy h => lt (inc hx) (inc hy) h,?_ ,?_ ,?_⟩
    · intro x hx
      constructor
      · intro eq
        subst x
        exact fix 0 (inc hx) (epsilon_pos ea)
      · intro eq
        by_contra! hx0
        have x0 := pos_of_ne_zero hx0
        have fz : (0:O)∈F := by simp [F]
        have z := lt fz (inc hx) x0
        rw [fix 0 fz (epsilon_pos ea), eq] at z
        exact (lt_irrefl 0) z
    · exact fun x hx y hy z hz h => (add rfl x (inc hx) y (inc hy) z (inc hz)).mp h
    · exact fun k hk x hx y hy h => (row k hk x (inc hx) y (inc hy)).mp h
  have scale := force f copy (fun x hx xa => fix x (inc hx) xa) de ud
  have eW := (add rfl b fb (a*u) (inc uS) w fw).mp rfl
  have eT := (add rfl w fw r fr t ft).mp rfl
  rw [eW.symm,fix r fr ra] at eT
  have lower : squareOrdinalTail u (f a) r ≤ f t := by
    rw [← eT,squareOrdinalTail,squareOrdinalTop]
    exact add_le_add_left (add_le_add sq scale) _
  have reachT : R 1 (f a) (f t) := (row 1 le_rfl a fa t ft).mp
    (rowOne_between hR le_rfl (ordinalTailLow ea u r) (bound t ft).le reach)
  exact ⟨f a,pd,da,ud,rd,de,rowOne_between hR le_rfl (ordinalTailLow de u r) lower reachT⟩

theorem ordinal_tail_succ_iff (hR : presents (· ≤ 1) true R) {u a r : O}
    (up : 0 < u) (ea : (ω : O)^a=a) (ua : u < a) (ra : r < a) :
    R 1 a (squareOrdinalTail u a (r+1)) ↔
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ u < d ∧ r < d ∧ (ω : O)^d=d ∧ R 1 d (squareOrdinalTail u d r) := by
  refine ⟨ordinal_tail_succ_reflect hR up ea ua ra,?_⟩
  intro cof
  obtain ⟨T,new,agree⟩ := ordinalTerm u up
  obtain ⟨tv,trans⟩ := agree ea ua ra
  have H := rowOne_succ_of_cofinal_bandTerms hR ea tv (new r) (by
    intro p hp
    obtain ⟨d,pd,da,ud,rd,de,h⟩ := cof p hp
    obtain ⟨dV,dEq⟩ := agree de ud rd
    exact ⟨d,da,pd,de,dV,dEq.symm ▸ h⟩)
  rw [trans,Order.succ_eq_add_one] at H
  simpa [squareOrdinalTail,add_assoc] using H

private theorem ordinal_restrict_to_top (hR : presents (· ≤ 1) true R) {u a r : O}
    (ea : (ω : O)^a=a) (reach : R 1 a (squareOrdinalTail u a r)) :
    R 1 a (squareOrdinalTop u a) :=
  rowOne_between hR le_rfl (ordinalTopLow ea u) le_self_add reach

/-- Any normal index map that enumerates a fixed series endpoint also
calibrates its entire short ordinal tail. -/
theorem ordinal_tail_iff_index_of_normal (hR : presents (· ≤ 1) true R) {u : O} (up : 0 < u)
    (f : O → O) (hf : IsNormal f) (eps : ∀ i, (ω : O)^(f i)=f i)
    (eligible : ∀ {a}, (ω : O)^a=a → u < a → (R 1 a (squareOrdinalTop u a) ↔ a∈Set.range f)) :
    ∀ r i : O, u < f i → r < f i →
      (R 1 (f i) (squareOrdinalTail u (f i) r) ↔
        (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i)) := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro i ua ra
    let a : O := f i
    have ea := eps i
    have ap := epsilon_pos ea
    have base : R 1 a (squareOrdinalTop u a) := (eligible ea ua).mpr ⟨i,rfl⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨q,rfl⟩|lim
    · simpa [squareOrdinalTail] using base
    · have qa : q < a := (Order.lt_succ q).trans ra
      rw [Order.succ_eq_add_one q,ordinal_tail_succ_iff hR up ea ua qa]
      constructor
      · intro cof
        have ip : 0 < i := by
          apply pos_of_ne_zero
          intro iz
          obtain ⟨d,_,da,ud,_,de,dr⟩ := cof 0 ap
          obtain ⟨j,hj⟩ := (eligible de ud).mp (ordinal_restrict_to_top hR de dr)
          exact (not_lt_of_ge (hf.monotone (show 0 ≤ j from zero_le))) (iz ▸ (hj ▸ da))
        have cm : CofinalMultiples ((ω:O)^q) i := by
          intro j ji
          obtain ⟨d,dj,da,ud,qd,de,dr⟩ := cof (f j) (hf.strictMono ji)
          obtain ⟨k,hk⟩ := (eligible de ud).mp (ordinal_restrict_to_top hR de dr)
          have jk : j < k := hf.strictMono.lt_iff_lt.mp (hk ▸ dj)
          have ki : k < i := hf.strictMono.lt_iff_lt.mp (hk ▸ da)
          obtain ⟨w,hw⟩ := ((ih q (Order.lt_succ _) k (hk ▸ ud) (hk ▸ qd)).mp (hk ▸ dr)).1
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
        obtain ⟨x,xi,px⟩ := (hf.lt_iff_exists_lt il).mp (max_lt (max_lt pa qa) ua)
        obtain ⟨w,xw,wi⟩ := cm x xi
        let j := (ω:O)^q*w
        have gd : max (max p q) u < f j := px.trans (hf.strictMono xw)
        have uj := (le_max_right (max p q) u).trans_lt gd
        have qj := ((le_max_right p q).trans (le_max_left (max p q) u)).trans_lt gd
        have reach := (ih q (Order.lt_succ _) j uj qj).mpr ⟨⟨w,rfl⟩,fun _=>zero_le.trans_lt xw⟩
        exact ⟨f j,((le_max_left p q).trans (le_max_left (max p q) u)).trans_lt gd,hf.strictMono wi,uj,qj,eps j,reach⟩
    · let S := squareOrdinalTop u a
      have low : a ≤ S := (ordinalSquareLt ea).le.trans le_self_add
      constructor
      · intro reach
        have below {q : O} (qr : q < r) : R 1 a (squareOrdinalTail u a q) :=
          rowOne_between hR le_rfl (ordinalTailLow ea u q)
            ((isNormal_add_right S).monotone qr.le) reach
        have one := Ordinal.one_lt_of_isSuccLimit lim
        have ip := ((ih 1 one i ua (one.trans ra)).mp (below one)).2 zero_lt_one
        exact ⟨(limit_power_dvd lim).mpr
          (fun q qr _ => ((ih q qr i ua (qr.trans ra)).mp (below qr)).1),fun _ => ip⟩
      · rintro ⟨dv,ip⟩
        change R 1 a (S+r)
        apply rowOne_right_at_limit hR le_rfl (low.trans_lt (lt_add_of_pos_right S lim.bot_lt))
          (fun _ h => (isSuccLimit_add S lim).isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bR
        by_cases bS : b < S
        · exact rowOne_between hR le_rfl ab bS.le base
        · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt bS)
          have qr : b-S < r := (isNormal_add_right S).strictMono.lt_iff_lt.mp (eq.symm ▸ bR)
          have rr := (ih (b-S) qr i ua (qr.trans ra)).mpr
            ⟨(power_dvd_power qr.le).trans dv,fun _ => ip lim.bot_lt⟩
          exact eq ▸ rr

/-- At the next whole source offset the normal index map is forced to
fix the source. This is the uniform step that advances the family. -/
theorem square_ordinal_next_iff_fixed (hR : presents (· ≤ 1) true R) {u : O} (up : 0 < u)
    (f : O → O) (hf : IsNormal f) (eps : ∀ i, (ω : O)^(f i)=f i)
    (eligible : ∀ {a}, (ω : O)^a=a → u < a → (R 1 a (squareOrdinalTop u a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ua : u < a) :
    R 1 a (squareOrdinalTop (u+1) a) ↔ f a=a := by
  rw [show squareOrdinalTop (u+1) a=squareOrdinalTail u a a by
    simp [squareOrdinalTop,squareOrdinalTail,mul_add,mul_one,add_assoc]]
  have ap := epsilon_pos ea
  have al := epsilon_is_limit ea
  let S := squareOrdinalTop u a
  have lo : a ≤ S := (ordinalSquareLt ea).le.trans le_self_add
  constructor
  · intro reach
    obtain ⟨i,ie⟩ := (eligible ea ua).mp (ordinal_restrict_to_top hR ea reach)
    have tail (r : O) (ra : r < a) : (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i) := by
      apply (ordinal_tail_iff_index_of_normal hR up f hf eps eligible r i (ie ▸ ua) (ie ▸ ra)).mp
      rw [ie]
      exact rowOne_between hR le_rfl (ordinalTailLow ea u r)
        ((isNormal_add_right S).monotone ra.le) reach
    have ip := (tail 1 (Ordinal.one_lt_of_isSuccLimit al)).2 zero_lt_one
    have div := (limit_power_dvd al).mpr (fun r ra _=> (tail r ra).1)
    have ai : a ≤ i := Ordinal.le_of_dvd ip.ne' (ea ▸ div)
    have ia : i ≤ a := ie ▸ hf.strictMono.le_apply
    exact (le_antisymm ai ia).symm ▸ ie
  · intro fix
    change R 1 a (S+a)
    apply rowOne_right_at_limit hR le_rfl (lo.trans_lt (lt_add_of_pos_right S ap))
      (fun _ h => (isSuccLimit_add S al).isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b hb hB
    by_cases early : b < S
    · exact rowOne_between hR le_rfl hb early.le ((eligible ea ua).mpr ⟨a,fix⟩)
    · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt early)
      have ra : b-S < a := (isNormal_add_right S).strictMono.lt_iff_lt.mp (eq.symm ▸ hB)
      have dv : (ω : O)^(b-S) ∣ a := (power_dvd_power ra.le).trans ⟨1,by simpa using ea.symm⟩
      have h := (ordinal_tail_iff_index_of_normal hR up f hf eps eligible (b-S) a
        (fix.symm ▸ ua) (fix.symm ▸ ra)).mpr ⟨dv,fun _=>ap⟩
      rw [fix] at h
      exact eq ▸ h

noncomputable def ordinalGammaStage (u : O) : O → O := veblenWith (scale 1) u

theorem ordinalGammaStage_normal (u : O) : IsNormal (ordinalGammaStage u) :=
  isNormal_veblenWith (calibrates 1).normal u

theorem ordinalGammaStage_isGamma {u : O} (up : 0 < u) (i : O) :
    veblen (ordinalGammaStage u i) 0=ordinalGammaStage u i := by
  have h := veblenWith_veblenWith_of_lt (calibrates 1).normal up i
  rw [veblenWith_zero] at h
  exact h

theorem ordinalGammaStage_eps {u : O} (up : 0 < u) (i : O) :
    (ω : O)^(ordinalGammaStage u i)=ordinalGammaStage u i :=
  gammaOrdinalEps (ordinalGammaStage_isGamma up i)

private theorem ordinalGammaStage_one : ordinalGammaStage 1 = gamma := by
  rw [ordinalGammaStage,veblenWith_one (calibrates 1).normal]
  rfl

private theorem ordinalGammaStage_step (u : O) :
    ordinalGammaStage (u+1) = deriv (ordinalGammaStage u) :=
  veblenWith_add_one (calibrates 1).normal u

/-- Every positive ordinal multiplier up to the epsilon source is
calibrated by the relative Veblen hierarchy, not just finite offsets. -/
theorem square_ordinal_multiplier_iff (hR : presents (· ≤ 1) true R) :
    ∀ u : O, 0 < u → ∀ a : O, (ω : O)^a=a → u ≤ a →
      (R 1 a (squareOrdinalTop u a) ↔ a∈Set.range (ordinalGammaStage u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro up a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · exact (lt_irrefl _ up).elim
    · by_cases hz : q=0
      · subst q
        simpa only [Order.succ_eq_add_one,zero_add,ordinalGammaStage_one,squareOrdinalTop,mul_one] using
          rowOne_square_plus_source_iff_gamma hR ea
      · have qp := pos_of_ne_zero hz
        have qa := (Order.lt_succ q).trans_le ua
        rw [Order.succ_eq_add_one q,
          square_ordinal_next_iff_fixed hR qp (ordinalGammaStage q)
            (ordinalGammaStage_normal q) (ordinalGammaStage_eps qp)
            (fun {b} bE qb => ih q (Order.lt_succ q) qp b bE qb.le) ea qa,
          ordinalGammaStage_step,mem_range_deriv (ordinalGammaStage_normal q)]
    · let N := (isNormal_add_right (a*a)).comp (isNormal_mul_right (epsilon_pos ea))
      have range_iff : (a∈Set.range (ordinalGammaStage u)) ↔
          ∀ j < u, ordinalGammaStage j a=a :=
        mem_range_veblenWith (calibrates 1).normal up.ne'
      rw [range_iff]
      constructor
      · intro reach j ju
        have s := lim.isSuccPrelimit.succ_lt ju
        have rj := rowOne_between hR le_rfl (ordinalTopLow ea (Order.succ j))
          (N.monotone s.le) reach
        have rg := (ih (Order.succ j) s (zero_le.trans_lt (Order.lt_succ j)) a ea
          (s.le.trans ua)).mp rj
        have dr : a∈Set.range (deriv (ordinalGammaStage j)) := by
          rwa [Order.succ_eq_add_one,ordinalGammaStage_step] at rg
        exact (mem_range_deriv (ordinalGammaStage_normal j)).mp dr
      · intro fix
        have endLimit : IsSuccLimit (squareOrdinalTop u a) := N.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl
          ((ordinalSquareLt ea).trans_le le_self_add)
          (fun _ h => endLimit.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bu
        obtain ⟨q,qu,bq⟩ := (N.lt_iff_exists_lt lim).mp bu
        let t := max 1 q
        have tu : t < u := max_lt (Ordinal.one_lt_of_isSuccLimit lim) qu
        have tp : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
        have tR : a∈Set.range (ordinalGammaStage t) :=
          (mem_range_veblenWith (calibrates 1).normal tp.ne').mpr
            (fun j jt => fix j (jt.trans tu))
        have tReach := (ih t tu tp a ea (tu.le.trans ua)).mpr tR
        exact rowOne_between hR le_rfl ab (bq.le.trans (N.monotone (le_max_right _ _))) tReach

theorem square_ordinal_tail_iff (hR : presents (· ≤ 1) true R) {u : O} (up : 0 < u)
    (r i : O) (ui : u < ordinalGammaStage u i) (ri : r < ordinalGammaStage u i) :
    R 1 (ordinalGammaStage u i) (squareOrdinalTail u (ordinalGammaStage u i) r) ↔
      (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i) :=
  ordinal_tail_iff_index_of_normal hR up (ordinalGammaStage u) (ordinalGammaStage_normal u)
    (ordinalGammaStage_eps up)
    (fun {a} ea ua => square_ordinal_multiplier_iff hR u up a ea ua.le) r i ui ri

/-- At the whole square boundary the Veblen index equals the source.
This is the first leading coefficient above one. -/
theorem square_double_iff_scale_two (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (a*a*((2:ℕ):O)) ↔ scale 2 a=a := by
  have eq : a*a*((2:ℕ):O)=squareOrdinalTop a a := by
    rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,mul_add,mul_one,squareOrdinalTop]
  rw [eq,square_ordinal_multiplier_iff hR a (epsilon_pos ea) a ea le_rfl]
  constructor
  · rintro ⟨i,hi⟩
    change ordinalGammaStage a 0=a
    have low : a ≤ ordinalGammaStage a 0 :=
      left_le_veblenWith (calibrates 1).normal (calibrates 1).positive a 0
    have high := ((ordinalGammaStage_normal a).monotone (zero_le : 0 ≤ i)).trans_eq hi
    exact le_antisymm high low
  · intro h
    exact ⟨0,h⟩

private theorem square_double_top (a : O) :
    nestedTop a (nestedPower a 0) 1 0=a*a*((2:ℕ):O) := by
  have sq : nestedPower a 0=a*a := by
    change a^((2:ℕ):O)=a*a
    rw [opow_natCast,pow_two]
  simp [nestedTop,sq]

private theorem scale_two_fixed_isGamma {a : O} (fix : scale 2 a=a) : veblen a 0=a := by
  have ap : 0 < a := ((calibrates 2).positive.trans_le
    ((calibrates 2).normal.monotone (zero_le : 0 ≤ a))).trans_eq fix
  have g := ordinalGammaStage_isGamma ap 0
  change veblen (scale 2 a) 0=scale 2 a at g
  simpa only [fix] using g

/-- The first original one-partner gadget with leading coefficient two
is exactly calibrated by fixed points of the second diagonal scale. -/
theorem presented_double_square_gadget_iff (hR : presents (· ≤ 1) true R) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) 0 1 0 a b) ↔ scale 2 a=a := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h=>h),square_double_top]
  refine ⟨fun ⟨g,h⟩ => (square_double_iff_scale_two hR (gammaOrdinalEps g)).mp h,?_⟩
  intro fixed
  have g := scale_two_fixed_isGamma fixed
  exact ⟨g,(square_double_iff_scale_two hR (gammaOrdinalEps g)).mpr fixed⟩

/-- Two pending markers give the least source of the leading-two
gadget at the square boundary. Its square partner is attained. -/
theorem original_double_square_bridge (hR : presents (· ≤ 1) true R) :
    let a : O := nfp (scale 2) 0
    HasRankRaw (pat5 (place5 (gadgetTermSucc 2 []))) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 0 1 0 a b} a ∧
      IsLeast {b : O | ∃ v : Fin 1 → O, v 0=b ∧ SignedNestedGadgetAt (R 1) 0 1 0 a v} (a*a) := by
  dsimp only
  let a : O := nfp (scale 2) 0
  have rank := bridge_gadget_zero 2
  rw [veblenWith_one (calibrates 2).normal,deriv_zero_right] at rank
  have fixed : scale 2 a=a := nfp_fp (calibrates 2).normal 0
  have g := scale_two_fixed_isGamma fixed
  have top : R 1 a (nestedTop a (nestedPower a 0) 1 0) := by
    rw [square_double_top]
    exact (square_double_iff_scale_two hR (gammaOrdinalEps g)).mpr fixed
  have sign := presented_nested_power_signed hR (by decide) (fun _ h=>h) g top
  have sq : nestedPower a 0=a*a := by change a^((2:ℕ):O)=a*a; rw [opow_natCast,pow_two]
  refine ⟨rank,⟨⟨_,sign⟩,?_⟩,⟨⟨_,sq,sign⟩,?_⟩⟩
  · intro x hx
    exact nfp_le_fp ((calibrates 2).normal.monotone) zero_le
      ((presented_double_square_gadget_iff hR).mp hx).le
  · rintro b ⟨v,rfl,hv⟩
    have lb := (presented_nested_normalization hR (by decide) hv.toNestedGadgetAt).2.1 (0 : Fin 1)
    change nestedPower a 0 ≤ v 0 at lb
    rwa [sq] at lb

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ordinal_tail_succ_iff
#print axioms LogicUnity.CrossRepo.ordinal_tail_iff_index_of_normal
#print axioms LogicUnity.CrossRepo.square_ordinal_next_iff_fixed

#print axioms LogicUnity.CrossRepo.square_ordinal_multiplier_iff
#print axioms LogicUnity.CrossRepo.square_ordinal_tail_iff
#print axioms LogicUnity.CrossRepo.square_double_iff_scale_two
#print axioms LogicUnity.CrossRepo.original_double_square_bridge

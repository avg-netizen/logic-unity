import LogicUnity.CrossRepo.OriginalSquareCoefficient

/-! An index computation reusable across the original reflection bands.
A single cofinal successor law plus an exact base range determines
both the entire short ordinal tail and its next full source copy. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal

private abbrev O := Ordinal.{0}

structure CofinalEndpoint (R : Rows) (S f : O→O) (floor : O) : Prop where
  normal : IsNormal f
  eps : ∀ i, (ω : O)^(f i)=f i
  lower : ∀ {a : O}, (ω : O)^a=a → floor < a → a ≤ S a
  base : ∀ {a : O}, (ω : O)^a=a → floor < a → (R 1 a (S a) ↔ a∈Set.range f)
  step : ∀ {a r : O}, (ω : O)^a=a → floor < a → r < a →
    (R 1 a (S a+(r+1)) ↔
      ∀ p < a, ∃ d, p < d ∧ d < a ∧ floor < d ∧ r < d ∧ (ω : O)^d=d ∧ R 1 d (S d+r))

variable {R : Rows} {S f : O→O} {floor : O}

theorem CofinalEndpoint.short_tail (hR : presents (· ≤ 1) true R)
    (model : CofinalEndpoint R S f floor) :
    ∀ r i : O, floor < f i → r < f i →
      (R 1 (f i) (S (f i)+r) ↔ (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i)) := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro i fa ra
    let a : O := f i
    have ea := model.eps i
    have ap := epsilon_pos ea
    have low : a ≤ S a := model.lower ea fa
    have base : R 1 a (S a) := (model.base ea fa).mpr ⟨i,rfl⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨q,rfl⟩|lim
    · simpa using base
    · have qa : q < a := (Order.lt_succ q).trans ra
      rw [Order.succ_eq_add_one q, model.step ea fa qa]
      constructor
      · intro cof
        have ip : 0 < i := by
          apply pos_of_ne_zero
          intro iz
          obtain ⟨d,_,da,fd,_,de,dr⟩ := cof 0 ap
          obtain ⟨j,hj⟩ := (model.base de fd).mp
            (rowOne_between hR le_rfl (model.lower de fd) le_self_add dr)
          exact (not_lt_of_ge (model.normal.monotone (show 0 ≤ j from zero_le))) (iz ▸ (hj ▸ da))
        have cm : CofinalMultiples ((ω:O)^q) i := by
          intro j ji
          obtain ⟨d,dj,da,fd,qd,de,dr⟩ := cof (f j) (model.normal.strictMono ji)
          obtain ⟨k,hk⟩ := (model.base de fd).mp
            (rowOne_between hR le_rfl (model.lower de fd) le_self_add dr)
          have jk : j < k := model.normal.strictMono.lt_iff_lt.mp (hk ▸ dj)
          have ki : k < i := model.normal.strictMono.lt_iff_lt.mp (hk ▸ da)
          obtain ⟨w,hw⟩ := ((ih q (Order.lt_succ _) k (hk ▸ fd) (hk ▸ qd)).mp (hk ▸ dr)).1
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
        obtain ⟨x,xi,px⟩ := (model.normal.lt_iff_exists_lt il).mp (max_lt (max_lt pa qa) fa)
        obtain ⟨w,xw,wi⟩ := cm x xi
        let j := (ω:O)^q*w
        have gd : max (max p q) floor < f j := px.trans (model.normal.strictMono xw)
        have fj := (le_max_right (max p q) floor).trans_lt gd
        have qj := ((le_max_right p q).trans (le_max_left (max p q) floor)).trans_lt gd
        have reach := (ih q (Order.lt_succ _) j fj qj).mpr ⟨⟨w,rfl⟩,fun _=>zero_le.trans_lt xw⟩
        exact ⟨f j,((le_max_left p q).trans (le_max_left (max p q) floor)).trans_lt gd,
          model.normal.strictMono wi,fj,qj,model.eps j,reach⟩
    · constructor
      · intro reach
        have below {q : O} (qr : q < r) : R 1 a (S a+q) :=
          rowOne_between hR le_rfl (low.trans le_self_add)
            ((isNormal_add_right (S a)).monotone qr.le) reach
        have one := Ordinal.one_lt_of_isSuccLimit lim
        have ip := ((ih 1 one i fa (one.trans ra)).mp (below one)).2 zero_lt_one
        exact ⟨(limit_power_dvd lim).mpr
          (fun q qr _ => ((ih q qr i fa (qr.trans ra)).mp (below qr)).1),fun _ => ip⟩
      · rintro ⟨dv,ip⟩
        apply rowOne_right_at_limit hR le_rfl (low.trans_lt (lt_add_of_pos_right (S a) lim.bot_lt))
          (fun _ h => (isSuccLimit_add (S a) lim).isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bR
        by_cases bS : b < S a
        · exact rowOne_between hR le_rfl ab bS.le base
        · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt bS)
          have qr : b-S a < r := (isNormal_add_right (S a)).strictMono.lt_iff_lt.mp (eq.symm ▸ bR)
          have rr := (ih (b-S a) qr i fa (qr.trans ra)).mpr
            ⟨(power_dvd_power qr.le).trans dv,fun _ => ip lim.bot_lt⟩
          exact eq ▸ rr

theorem CofinalEndpoint.whole_source (hR : presents (· ≤ 1) true R)
    (model : CofinalEndpoint R S f floor) {a : O} (ea : (ω : O)^a=a) (fa:floor < a) :
    R 1 a (S a+a) ↔ f a=a := by
  have ap := epsilon_pos ea
  have al := epsilon_is_limit ea
  have lo := model.lower ea fa
  constructor
  · intro reach
    obtain ⟨i,ie⟩ := (model.base ea fa).mp (rowOne_between hR le_rfl lo le_self_add reach)
    have tail (r : O) (ra : r < a) : (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i) := by
      apply (model.short_tail hR r i (ie ▸ fa) (ie ▸ ra)).mp
      rw [ie]
      exact rowOne_between hR le_rfl (lo.trans le_self_add)
        ((isNormal_add_right (S a)).monotone ra.le) reach
    have ip := (tail 1 (Ordinal.one_lt_of_isSuccLimit al)).2 zero_lt_one
    have div := (limit_power_dvd al).mpr (fun r ra _=> (tail r ra).1)
    have ai : a ≤ i := Ordinal.le_of_dvd ip.ne' (ea ▸ div)
    have ia : i ≤ a := ie ▸ model.normal.strictMono.le_apply
    exact (le_antisymm ai ia).symm ▸ ie
  · intro fixed
    apply rowOne_right_at_limit hR le_rfl (lo.trans_lt (lt_add_of_pos_right (S a) ap))
      (fun _ h => (isSuccLimit_add (S a) al).isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b hb hB
    by_cases early : b < S a
    · exact rowOne_between hR le_rfl hb early.le ((model.base ea fa).mpr ⟨a,fixed⟩)
    · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt early)
      have ra : b-S a < a := (isNormal_add_right (S a)).strictMono.lt_iff_lt.mp (eq.symm ▸ hB)
      have dv : (ω : O)^(b-S a) ∣ a := (power_dvd_power ra.le).trans ⟨1,by simpa using ea.symm⟩
      have h := (model.short_tail hR (b-S a) a (fixed.symm ▸ fa) (fixed.symm ▸ ra)).mpr
        ⟨dv,fun _=>ap⟩
      rw [fixed] at h
      exact eq ▸ h

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.CofinalEndpoint.short_tail
#print axioms LogicUnity.CrossRepo.CofinalEndpoint.whole_source

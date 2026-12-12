import LogicUnity.CrossRepo.OriginalGammaOffset

/-! The original one-partner series with any finite number of complete
source offsets. The reflection step is uniform in the number of offsets. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

def squareSeriesTop (m : ℕ) (a : O) : O := a*a+a*((m+1 : ℕ):O)
def squareSeriesTail (m : ℕ) (a r : O) : O := squareSeriesTop m a+r

private theorem seriesNext (m : ℕ) (a : O) :
    squareSeriesTop (m+1) a = squareSeriesTail m a a := by
  rw [squareSeriesTop,squareSeriesTail,squareSeriesTop,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_assoc]

private theorem seriesZero (a r : O) : squareSeriesTail 0 a r = gammaOffset a r := by
  simp [squareSeriesTail,squareSeriesTop,gammaOffset]

private theorem seriesBaseLtSquare {a : O} (ae : (ω : O)^a=a) : a < a*a := by
  have wa := omega_lt_of_epsilon ae
  simpa only [mul_one] using (isNormal_mul_right (epsilon_pos ae)).strictMono
    (one_lt_omega0.trans wa)

private theorem seriesLower {a : O} (ae : (ω : O)^a=a) (m : ℕ) (r : O) :
    a ≤ squareSeriesTail m a r :=
  (seriesBaseLtSquare ae).le.trans (le_self_add.trans le_self_add)

private theorem seriesFixedEps {a : O} (hg : veblen a 0=a) : (ω : O)^a=a := by
  have ap : 0 < a := veblen_pos.trans_eq hg
  rw [← veblen_zero_apply]
  simpa only [hg] using veblen_veblen_of_lt ap (0 : O)

private noncomputable def seriesTailPart (m : ℕ) (r : O) : BandTerm :=
  if m=0 ∧ r=0 then .root else .node .root (m+1) (.old r)

private noncomputable def seriesFullTerm (m : ℕ) (r : O) : BandTerm :=
  .node (.node .root 2 (.old 0)) 1 (seriesTailPart m r)

private theorem seriesTailPart_val {a r : O} (ae : (ω : O)^a=a) (m : ℕ) :
    (seriesTailPart m r).val a = a*((m+1 : ℕ):O)+r := by
  by_cases h : m=0 ∧ r=0
  · obtain ⟨rfl,rfl⟩ := h
    simp [seriesTailPart,BandTerm.val]
  · simp [seriesTailPart,h,BandTerm.val,ae]

private theorem seriesFullTerm_val {a r : O} (ae : (ω : O)^a=a) (m : ℕ) :
    (seriesFullTerm m r).val a = squareSeriesTail m a r := by
  have two : a*((2:ℕ):O)=a+a := by
    rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,mul_add,mul_one]
  simp only [seriesFullTerm,BandTerm.val,ae,Nat.cast_one,mul_one,add_zero,two,
    opow_add,seriesTailPart_val ae,squareSeriesTail,squareSeriesTop,add_assoc]

private theorem seriesFullTerm_valid {a r : O} (ae : (ω : O)^a=a) (ra : r < a) (m : ℕ) :
    (seriesFullTerm m r).Valid a := by
  have ap := epsilon_pos ae
  have two : a*((2:ℕ):O)=a+a := by
    rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,mul_add,mul_one]
  have tw : (BandTerm.node .root 2 (.old 0)).val a=a+a := by
    simp only [BandTerm.val,ae,add_zero,two]
  have head : (BandTerm.node .root 2 (.old 0)).Valid a := by
    change True ∧ 0 < a ∧ a ≤ a ∧ 0 < 2 ∧ 0 < ω^a ∧ a<(BandTerm.node .root 2 (.old 0)).val a
    rw [tw,ae]
    exact ⟨trivial,ap,le_rfl,by decide,ap,lt_add_of_pos_right a ap⟩
  have tail : (seriesTailPart m r).Valid a := by
    by_cases h : m=0 ∧ r=0
    · simp [seriesTailPart,h,BandTerm.Valid]
    · simp only [seriesTailPart,if_neg h,BandTerm.Valid,BandTerm.val,ae,true_and]
      have gt : a < a*((m+1 : ℕ):O)+r := by
        cases m with
        | zero =>
          have rp : 0 < r := pos_of_ne_zero (fun z => h ⟨rfl,z⟩)
          simpa only [Nat.zero_add,Nat.cast_one,mul_one] using lt_add_of_pos_right a rp
        | succ m =>
          have hm : (1:O)<((m+1+1:ℕ):O) := by exact_mod_cast (show 1 < m+1+1 by omega)
          exact (by simpa only [mul_one] using (isNormal_mul_right ap).strictMono hm :
            a < a*((m+1+1:ℕ):O)).trans_le le_self_add
      exact ⟨ra,le_rfl,by omega,ra,gt⟩
  have bound : a*((m+1:ℕ):O)+r < a*a := by
    have hM := ((isNormal_add_right (a*((m+1:ℕ):O))).strictMono ra)
    rw [← mul_add_one] at hM
    have wa := omega_lt_of_epsilon ae
    have natlt : ((m+1:ℕ):O)+1 < a := by
      rw [← Nat.cast_succ]
      exact (natCast_lt_omega0 (m+1+1)).trans wa
    exact hM.trans ((isNormal_mul_right ap).strictMono natlt)
  have large : a < squareSeriesTail m a r :=
    (seriesBaseLtSquare ae).trans_le (le_self_add.trans le_self_add)
  change (BandTerm.node .root 2 (.old 0)).Valid a ∧ (seriesTailPart m r).Valid a ∧
    a≤(BandTerm.node .root 2 (.old 0)).val a ∧ 0 < 1 ∧
    (seriesTailPart m r).val a < ω^((BandTerm.node .root 2 (.old 0)).val a) ∧
    a<(seriesFullTerm m r).val a
  rw [tw,opow_add,ae,seriesTailPart_val ae,seriesFullTerm_val ae]
  exact ⟨head,tail,le_self_add,by decide,bound,large⟩

/-- A finite copy preserves the full list of repeated source offsets,
even though the partner is only bounded below by the new source square. -/
theorem series_tail_succ_reflect (hR : presents (· ≤ 1) true R) (m : ℕ) {a r : O}
    (ae : (ω : O)^a=a) (ra : r < a) (reach : R 1 a (squareSeriesTail m a (r+1))) :
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ r < d ∧ (ω : O)^d=d ∧ R 1 d (squareSeriesTail m d r) := by
  classical
  intro p pa
  let b := a*a
  let u := squareSeriesTail m a r
  let B (k : ℕ) := b+a*(k:O)
  let S : Finset O := (Finset.range (m+2)).image B
  let F : Finset O := ({p,a,b,r,u} : Finset O) ∪ S
  have ab : a < b := seriesBaseLtSquare ae
  have q : squareSeriesTail m a (r+1)=Order.succ u := by
    simp only [squareSeriesTail,u,Order.succ_eq_add_one,add_assoc]
  have uL : b ≤ u := le_self_add.trans le_self_add
  have inF {k : ℕ} (hk : k ≤ m+1) : B k ∈ F :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩)
  have bound (x : O) (hx : x∈F) : x < squareSeriesTail m a (r+1) := by
    rw [q]
    apply (Order.lt_succ_iff).mpr
    rcases Finset.mem_union.mp hx with hx|hx
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · exact pa.le.trans (seriesLower ae m r)
      · exact seriesLower ae m r
      · exact uL
      · exact ra.le.trans (seriesLower ae m _)
      · rfl
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      have km : (k:O)≤((m+1:ℕ):O) := by
        exact_mod_cast (show k ≤ m+1 by have := Finset.mem_range.mp hk; omega)
      exact (add_le_add_right (mul_le_mul_right km a) b).trans le_self_add
  obtain ⟨f,hf,fix,ord,row,add⟩ :=
    ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
  have fa : a∈F := by simp [F]
  have fb : b∈F := by simp [F]
  have fp : p∈F := by simp [F]
  have fr : r∈F := by simp [F]
  have fu : u∈F := by simp [F]
  have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x < y) : f x < f y :=
    lt_of_not_ge (fun ge => h.not_ge ((ord y hy x hx).mpr ge))
  have pd : p < f a := (fix p fp pa) ▸ lt fp fa pa
  have rd : r < f a := (fix r fr ra) ▸ lt fr fa ra
  have da : f a < a := hf a fa
  have fbgt : f a < f b := lt fa fb ab
  have shift (k : ℕ) (hk : k ≤ m+1) : f (B k) = f b+f a*(k:O) := by
    induction k with
    | zero => simp [B]
    | succ k ih =>
      have eq : B k+a=B (k+1) := by simp [B,Nat.cast_succ,mul_add,mul_one,add_assoc]
      rw [← (add rfl _ (inF (by omega)) a fa _ (inF hk)).mp eq,ih (by omega)]
      simp [Nat.cast_succ,mul_add,mul_one,add_assoc]
  have b1 : B 1=b+a := by simp [B]
  have fromB : R 1 b (B 1) := b1 ▸ ((epsilon_square_target_cap hR ae).2 (b+a) le_self_add).mpr le_rfl
  have dB : R 1 (f a) (f b) :=
    (row 1 le_rfl a fa b fb).mp (rowOne_between hR le_rfl ab.le (bound b fb).le reach)
  have endB : R 1 (f b) (f b+f a) := by
    have e := (row 1 le_rfl b fb (B 1) (inF (by omega))).mp fromB
    simpa [shift 1 (by omega)] using e
  have together := rowOne_transitive hR le_rfl dB endB
  have dg := (presented_gamma_gadget_iff hR).mp ⟨zero_le.trans_lt pd,f b,fbgt,together,endB⟩
  have de := seriesFixedEps dg
  have sq := (presented_gamma_gadget_least_partner hR dg).2 ⟨fbgt,together,endB⟩
  have displace : f u=f b+f a*((m+1:ℕ):O)+r := by
    have e := (add rfl (B (m+1)) (inF le_rfl) r fr u fu).mp rfl
    rw [shift (m+1) le_rfl,fix r fr ra] at e
    exact e.symm
  have lower : squareSeriesTail m (f a) r ≤ f u := by
    rw [displace,squareSeriesTail,squareSeriesTop]
    exact add_le_add_left (add_le_add_left sq _) _
  have reachU : R 1 (f a) (f u) := (row 1 le_rfl a fa u fu).mp
    (rowOne_between hR le_rfl (seriesLower ae m r) (bound u fu).le reach)
  exact ⟨f a,pd,da,rd,de,rowOne_between hR le_rfl (seriesLower de m r) lower reachU⟩

theorem series_tail_succ_iff (hR : presents (· ≤ 1) true R) (m : ℕ) {a r : O}
    (ae : (ω : O)^a=a) (ra : r < a) :
    R 1 a (squareSeriesTail m a (r+1)) ↔
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ r < d ∧ (ω : O)^d=d ∧ R 1 d (squareSeriesTail m d r) := by
  refine ⟨series_tail_succ_reflect hR m ae ra,?_⟩
  intro cof
  have H := rowOne_succ_of_cofinal_bandTerms hR ae (seriesFullTerm_valid ae ra m)
    (show (seriesFullTerm m r).IsNew from trivial) (by
      intro p hp
      obtain ⟨d,pd,da,rd,de,h⟩ := cof p hp
      exact ⟨d,da,pd,de,seriesFullTerm_valid de rd m,(seriesFullTerm_val de m).symm ▸ h⟩)
  rw [seriesFullTerm_val ae m,Order.succ_eq_add_one] at H
  simpa [squareSeriesTail,add_assoc] using H

private theorem series_restrict_to_top (hR : presents (· ≤ 1) true R) (m : ℕ)
    {a r : O} (ae : (ω : O)^a=a) (reach : R 1 a (squareSeriesTail m a r)) :
    R 1 a (squareSeriesTop m a) :=
  rowOne_between hR le_rfl ((seriesBaseLtSquare ae).le.trans le_self_add) le_self_add reach

/-- Any normal index map that enumerates a fixed series endpoint also
calibrates its entire short ordinal tail. -/
theorem series_tail_iff_index_of_normal (hR : presents (· ≤ 1) true R) (m : ℕ)
    (f : O → O) (hf : IsNormal f) (eps : ∀ i, (ω : O)^(f i)=f i)
    (eligible : ∀ {a}, (ω : O)^a=a → (R 1 a (squareSeriesTop m a) ↔ a∈Set.range f)) :
    ∀ r i : O, r < f i →
      (R 1 (f i) (squareSeriesTail m (f i) r) ↔
        (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i)) := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro i ra
    let a : O := f i
    have ea := eps i
    have ap := epsilon_pos ea
    have base : R 1 a (squareSeriesTop m a) := (eligible ea).mpr ⟨i,rfl⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨q,rfl⟩|lim
    · simpa [squareSeriesTail] using base
    · have qa : q < a := (Order.lt_succ q).trans ra
      rw [Order.succ_eq_add_one q,series_tail_succ_iff hR m ea qa]
      constructor
      · intro cof
        have ip : 0 < i := by
          apply pos_of_ne_zero
          intro iz
          obtain ⟨d,_,da,_,de,dr⟩ := cof 0 ap
          obtain ⟨j,hj⟩ := (eligible de).mp (series_restrict_to_top hR m de dr)
          exact (not_lt_of_ge (hf.monotone (show 0 ≤ j from zero_le))) (iz ▸ (hj ▸ da))
        have cm : CofinalMultiples ((ω:O)^q) i := by
          intro j ji
          obtain ⟨d,dj,da,qd,de,dr⟩ := cof (f j) (hf.strictMono ji)
          obtain ⟨k,hk⟩ := (eligible de).mp (series_restrict_to_top hR m de dr)
          have jk : j < k := hf.strictMono.lt_iff_lt.mp (hk ▸ dj)
          have ki : k < i := hf.strictMono.lt_iff_lt.mp (hk ▸ da)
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
        obtain ⟨x,xi,px⟩ := (hf.lt_iff_exists_lt il).mp (max_lt pa qa)
        obtain ⟨w,xw,wi⟩ := cm x xi
        let j := (ω:O)^q*w
        have gd : max p q < f j := px.trans (hf.strictMono xw)
        have qj := (le_max_right p q).trans_lt gd
        have reach := (ih q (Order.lt_succ _) j qj).mpr ⟨⟨w,rfl⟩,fun _=>zero_le.trans_lt xw⟩
        exact ⟨f j,(le_max_left p q).trans_lt gd,hf.strictMono wi,qj,eps j,reach⟩
    · let S := squareSeriesTop m a
      have low : a ≤ S := (seriesBaseLtSquare ea).le.trans le_self_add
      constructor
      · intro reach
        have below {q : O} (qr : q < r) : R 1 a (squareSeriesTail m a q) :=
          rowOne_between hR le_rfl (seriesLower ea m q)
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

/-- At the next whole source offset the normal index map is forced to
fix the source. This is the uniform step that advances the family. -/
theorem square_series_next_iff_fixed (hR : presents (· ≤ 1) true R) (m : ℕ)
    (f : O → O) (hf : IsNormal f) (eps : ∀ i, (ω : O)^(f i)=f i)
    (eligible : ∀ {a}, (ω : O)^a=a → (R 1 a (squareSeriesTop m a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (squareSeriesTop (m+1) a) ↔ f a=a := by
  rw [seriesNext]
  have ap := epsilon_pos ea
  have al := epsilon_is_limit ea
  let S := squareSeriesTop m a
  have lo : a ≤ S := (seriesBaseLtSquare ea).le.trans le_self_add
  constructor
  · intro reach
    obtain ⟨i,ie⟩ := (eligible ea).mp (series_restrict_to_top hR m ea reach)
    have tail (r : O) (ra : r < a) : (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i) := by
      apply (series_tail_iff_index_of_normal hR m f hf eps eligible r i (ie ▸ ra)).mp
      rw [ie]
      exact rowOne_between hR le_rfl (seriesLower ea m r)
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
    · exact rowOne_between hR le_rfl hb early.le ((eligible ea).mpr ⟨a,fix⟩)
    · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt early)
      have ra : b-S < a := (isNormal_add_right S).strictMono.lt_iff_lt.mp (eq.symm ▸ hB)
      have dv : (ω : O)^(b-S) ∣ a := (power_dvd_power ra.le).trans ⟨1,by simpa using ea.symm⟩
      have h := (series_tail_iff_index_of_normal hR m f hf eps eligible (b-S) a
        (fix.symm ▸ ra)).mpr ⟨dv,fun _=>ap⟩
      rw [fix] at h
      exact eq ▸ h

noncomputable def gammaStage : ℕ → O → O
  | 0 => gamma
  | m+1 => deriv (gammaStage m)

theorem gammaStage_normal : ∀ m, IsNormal (gammaStage m)
  | 0 => isNormal_gamma
  | m+1 => isNormal_deriv (gammaStage m)

theorem gammaStage_isGamma : ∀ m i, veblen (gammaStage m i) 0=gammaStage m i
  | 0,i => veblen_gamma_zero i
  | m+1,i => by
    have fixed : gammaStage m (gammaStage (m+1) i) = gammaStage (m+1) i :=
      deriv_fp (gammaStage_normal m) i
    simpa only [fixed] using gammaStage_isGamma m (gammaStage (m+1) i)

theorem gammaStage_epsilon (m : ℕ) (i : O) : (ω : O)^(gammaStage m i)=gammaStage m i :=
  seriesFixedEps (gammaStage_isGamma m i)

/-- A square plus `m+1` complete source copies is reached exactly by
the range of the m-th iterated derivative of the Gamma map. -/
theorem square_series_iff_stage (hR : presents (· ≤ 1) true R) :
    ∀ (m : ℕ) {a : O}, (ω : O)^a=a → (R 1 a (squareSeriesTop m a) ↔ a∈Set.range (gammaStage m))
  | 0,a,ea => by
    simpa only [squareSeriesTop,Nat.zero_add,Nat.cast_one,mul_one,gammaStage] using
      rowOne_square_plus_source_iff_gamma hR ea
  | m+1,a,ea => by
    rw [square_series_next_iff_fixed hR m (gammaStage m) (gammaStage_normal m)
      (gammaStage_epsilon m) (square_series_iff_stage hR m) ea,gammaStage,
      mem_range_deriv (gammaStage_normal m)]

/-- The exact short ordinal tail is known at every finite stage. -/
theorem square_series_tail_iff_stage_index (hR : presents (· ≤ 1) true R)
    (m : ℕ) (r i : O) (ri : r < gammaStage m i) :
    R 1 (gammaStage m i) (squareSeriesTail m (gammaStage m i) r) ↔
      (ω : O)^r ∣ i ∧ (0 < r → (0 : O) < i) :=
  series_tail_iff_index_of_normal hR m (gammaStage m) (gammaStage_normal m)
    (gammaStage_epsilon m) (square_series_iff_stage hR m) r i ri

private theorem series_nestedTop (m : ℕ) (a : O) :
    nestedTop a (nestedPower a 0) 0 m = squareSeriesTop m a := by
  have sq : nestedPower a 0 = a*a := by
    change a^((2:ℕ):O)=a*a
    rw [opow_natCast,pow_two]
  rw [sq]
  have coef : (1:O)+(m:O) = ((m+1:ℕ):O) := by
    exact_mod_cast (Nat.add_comm 1 m)
  simp only [nestedTop,squareSeriesTop,coef]

/-- The exact original signed one-partner gadget calibration is uniform
in the number of source offsets. -/
theorem presented_finite_offset_gadget_iff (hR : presents (· ≤ 1) true R) (m : ℕ) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) 0 0 m a b) ↔ a∈Set.range (gammaStage m) := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h=>h),series_nestedTop]
  constructor
  · rintro ⟨g,h⟩
    exact (square_series_iff_stage hR m (seriesFixedEps g)).mp h
  · rintro ⟨i,rfl⟩
    exact ⟨gammaStage_isGamma m i,(square_series_iff_stage hR m (gammaStage_epsilon m i)).mpr ⟨i,rfl⟩⟩

private theorem shape_replicate_zero (m : ℕ) :
    shapeOrd (List.replicate m 0) = (m:O) := by
  induction m with
  | zero => simp [shapeOrd]
  | succ m ih =>
    rw [List.replicate_succ,shapeOrd,Nat.cast_zero,opow_zero,ih]
    exact_mod_cast (Nat.add_comm 1 m)

private theorem scale_one_stage (m : ℕ) :
    veblenWith (scale 1) ((m+1:ℕ):O) = gammaStage m := by
  induction m with
  | zero =>
    rw [Nat.zero_add,Nat.cast_one,veblenWith_one (calibrates 1).normal]
    rfl
  | succ m ih =>
    rw [Nat.cast_add,Nat.cast_one,veblenWith_add_one (calibrates 1).normal,ih]
    rfl

/-- The raw BLP rank and the least original reflection source agree
for all finite one-partner offset gadgets. Their square partner is
attained by the same canonical signed realization. -/
theorem original_finite_offset_gamma_bridge (hR : presents (· ≤ 1) true R) (m : ℕ) :
    let a := gammaStage m 0
    HasRankRaw (pat5 (place5 (gadgetTermSucc 1 (List.replicate m 0)))) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 0 0 m a b} a ∧
      IsLeast {b : O | ∃ v : Fin 1 → O, v 0=b ∧ SignedNestedGadgetAt (R 1) 0 0 m a v} (a*a) := by
  dsimp only
  let a := gammaStage m 0
  have no : ¬ IsSuccLimit (shapeOrd (List.replicate m 0)) := by
    rw [shape_replicate_zero]
    exact not_isSuccLimit_natCast (α := O) m
  have rank := bridge_gadget_succ 1 (List.replicate m 0) no
  have coef : (1:O)+(m:O) = ((m+1:ℕ):O) := by exact_mod_cast (Nat.add_comm 1 m)
  rw [shape_replicate_zero,coef,scale_one_stage] at rank
  have aTop : R 1 a (nestedTop a (nestedPower a 0) 0 m) := by
    rw [series_nestedTop]
    exact (square_series_iff_stage hR m (gammaStage_epsilon m 0)).mpr ⟨0,rfl⟩
  have sing := presented_nested_power_signed hR (by decide) (fun _ h=>h) (gammaStage_isGamma m 0) aTop
  have sq : nestedPower a 0=a*a := by change a^((2:ℕ):O)=a*a; rw [opow_natCast,pow_two]
  refine ⟨rank,⟨⟨_,sing⟩,?_⟩,⟨⟨_,sq,sing⟩,?_⟩⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (presented_finite_offset_gadget_iff hR m).mp hx
    exact (gammaStage_normal m).monotone zero_le
  · rintro b ⟨v,rfl,hv⟩
    have lb := (presented_nested_normalization hR (by decide) hv.toNestedGadgetAt).2.1 (0 : Fin 1)
    change nestedPower a 0 ≤ v 0 at lb
    rwa [sq] at lb

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.series_tail_succ_iff

#print axioms LogicUnity.CrossRepo.series_tail_iff_index_of_normal
#print axioms LogicUnity.CrossRepo.square_series_next_iff_fixed

#print axioms LogicUnity.CrossRepo.square_series_iff_stage
#print axioms LogicUnity.CrossRepo.original_finite_offset_gamma_bridge

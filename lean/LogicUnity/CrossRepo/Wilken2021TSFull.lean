import LogicUnity.CrossRepo.Wilken2021TSCover
import LogicUnity.CrossRepo.Wilken2021TSExt
import LogicUnity.CrossRepo.Wilken2021TSFactor
import LogicUnity.CrossRepo.Wilken2021TSSound
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {t x y : TSOrd} {Ω : ℕ → TSOrd}
private theorem repr0 (L : Ladder Ω) (h : IsTheta0 Ω x) :
    arg0 Ω x < thetaLimSup Ω 1 ∧ thetaLim Ω 0 (arg0 Ω x) = x := by
  obtain ⟨a,⟨d,_,e⟩,_⟩ := TLim_principal_unique L h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [e, arg0_thetaLim L d]
  exact ⟨d,rfl⟩

private theorem nonzeroD (L : Ladder Ω) (h : IsTheta0 Ω x) (e : IsEps x) (l : Ω 0 < x) :
    argD Ω x ≠ 0 := by
  obtain ⟨d,r⟩ := repr0 L h
  have k := (thetaLim_epsilon_iff L (m := 0) d).mp (by rw [r]; exact ⟨e,l⟩)
  intro z
  have a := argD_add_argE (Ω := Ω) x
  rw [z,zero_add] at a
  exact (not_lt_of_ge k) (a ▸ (argE_lt_self L h).trans h.2.2.2)

private theorem edge (L : Ladder Ω) (hx : IsTheta0 Ω x) (hy : IsTheta0 Ω y)
    (l : Ω 0 < x) (d : x < y) (u : y < alphaPlus Ω x) :
    ∃ i, i ≤ locLen Ω y ∧ loc Ω y i = x := by
  have H : ∃ i, x ≤ loc Ω y i := ⟨_, by rw [loc_locLen L hy]; exact d.le⟩
  have k := Nat.find_spec H
  have b := Nat.find_min' H (show x ≤ loc Ω y (locLen Ω y) by rw [loc_locLen L hy]; exact d.le)
  refine ⟨_, b, le_antisymm (le_of_not_gt ?_) k⟩
  intro g
  cases eq : Nat.find H with
  | zero => rw [eq, loc_zero] at g; exact not_lt_of_ge l.le g
  | succ i =>
    rw [eq] at g b
    have p := lt_of_not_ge (Nat.find_min H (show i < Nat.find H by omega))
    obtain ⟨a,r⟩ := repr0 L hx
    obtain ⟨c,s⟩ := repr0 L (loc_isTheta0' L hy (i+1))
    have v := loc_gap_lvl L hy (i := i) b a (by rw [r]; exact p) (by rw [r]; exact g)
    exact not_lt_of_ge v (lemma_2_31 L (m := 0) a c (by rw [r,s]; exact g)
      (by rw [s]; exact (loc_mem L hy _).1.trans_lt u))

theorem muEdgeLoc_holds (ht : IsE1 t) : MuEdgeLoc t := by
  intro x y l e d p u m
  have L := baseLadder ht
  have U : y < oneInf (baseΩ t) := by rw [← infOp_eq_oneInf L ht]; exact u
  have hx := isTheta0_of_lt_oneInf L (principal_of_eps e) l.le (d.trans U)
  have hy := isTheta0_of_lt_oneInf L p.1 (l.trans d).le U
  have B := lemma_3_7_bounds L (baseLadder (τ := x) (.inr e)) rfl hx (nonzeroD L hx e l)
  obtain ⟨i,b,r⟩ := edge L hx hy l d (m.trans_lt B.1)
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le b),r⟩

theorem lemma_3_26 {s : List TSOrd} (q : IsMuCover t x y s) :
    s.Sublist (locList x y) ↔ s.Pairwise (· < ·) :=
  isMuCover_subseq_loc_iff q (muEdgeLoc_holds (.inr q.2.1))

private theorem supOne (L : Ladder Ω) (o : Ω 0 = 1) (l : 1 < x) (u : x < oneInf Ω)
    (v : x < Ω 1) : IsSupPt Ω 0 x ↔ IsEps x := by
  have d := v.trans (Omega_lt_thetaLimSup L 0)
  have T := (TLim_zero_iff_lt_oneInf L v).mpr u
  rw [lemma_2_30 L (dvd_zero _) v (by rwa [zero_add]) (by rwa [zero_add]) l]
  constructor
  · rintro ⟨g,r,hg,hr,h,_,e,p,_⟩
    rw [e]
    exact ((thetaLim_epsilon_iff_Delta L (m := 0) hg hr h).mpr p).1
  · intro e
    have h := isTheta0_of_lt_oneInf L (principal_of_eps e) (o.symm ▸ l.le) u
    have a := repr0 L h
    refine ⟨argD Ω x,argE Ω x,⟨_,rfl⟩,(argE_lt_self L h).trans v,?_,?_,?_,?_,?_⟩
    · rw [argD_add_argE]; exact a.1
    · obtain ⟨b,⟨k,j,r⟩,_⟩ := TLim_principal_unique L h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [argD_add_argE,r,arg0_thetaLim L k]; exact j
    · rw [argD_add_argE]; exact a.2.symm
    · exact pos_iff_ne_zero.mpr (nonzeroD L h e (by rwa [o]))
    · have z : (0 : TSOrd) < Ω 1 := zero_lt_one.trans (L.one_lt 0)
      exact (starLim_le_self L (m := 0) ((dom0_iff L).mp (z.trans (Omega_lt_thetaLimSup L 0))).1 z).trans_lt (zero_lt_one.trans l)

private theorem prevOne (L : Ladder Ω) (o : Ω 0 = 1) (h : IsTheta0 Ω y) (u : y < oneInf Ω)
    (d : argD Ω y = 0) (e : IsEps x) (l : x < y)
    (bound : ∀ z, IsEps z → x < z → y ≤ z) : loc Ω y (locLen Ω y - 1) = x := by
  have b : Ω 0 < x := by rw [o]; exact one_lt_of_eps e
  have n := one_le_locLen L h (b.trans l)
  let i := locLen Ω y - 1
  have k : i < locLen Ω y := by unfold i; omega
  have r : loc Ω y (i+1) = y := by rw [show i+1 = locLen Ω y by unfold i; omega,loc_locLen L h]
  change loc Ω y i = x
  apply le_antisymm
  · by_contra! g
    have j : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (by intro z; rw [z,loc_zero] at g; exact (not_lt_of_ge b.le) g)
    have p := lvl_loc_lt' L h j k le_rfl
    have f := (eps_of_argD_ne_zero L (loc_isTheta0 L h j) (ne_of_gt (zero_le.trans_lt p))).1
    exact (not_lt_of_ge (bound _ f g)) (loc_lt_of_lt_locLen L h k)
  · by_contra! g
    have hx := isTheta0_of_lt_oneInf L (principal_of_eps e) b.le (l.trans u)
    obtain ⟨a,s⟩ := repr0 L hx
    have v := loc_gap_lvl L h k a (by rwa [s]) (by rwa [s,r])
    rw [r] at v
    exact nonzeroD L hx e b (le_antisymm (v.trans d.le) zero_le)

private theorem oneSplit (x : TSOrd) : lastSplit (x+1) = (x,1) :=
  lastSplit_eq ⟨rfl,isPrincipal_add_one,one_ne_zero,one_dvd _⟩

private theorem barOne (L : Ladder Ω) (o : Ω 0 = 1) (h : IsTheta0 Ω y) (u : y < oneInf Ω)
    (d : argD Ω y = 0) (ln : log ω y ≠ 0) (nz : (lastSplit (log ω y)).1 ≠ 0) :
    bar Ω y = ω ^ (lastSplit (log ω y)).1 := by
  classical
  let a := argE Ω y
  have v : a < y := argE_lt_self L h
  have B := v.trans h.2.2.2
  have logy : log ω y = if EpsTail 1 a then a+1 else a := by
    have R := repr0 L h
    have g := lemma_2_41 L (Δ := 0) (dvd_zero _) B (by rw [zero_add]; exact B.trans (Omega_lt_thetaLimSup L 0))
    have z : 0 + a = arg0 Ω y := by rw [← d]; exact argD_add_argE y
    rw [z,R.2,o,log_one_right,zero_add,if_neg (lt_irrefl _)] at g
    exact g
  rw [logy] at nz ⊢
  have theta : ∀ b < Ω 1, thetaLim Ω 0 b = ω ^ (if EpsTail 1 b then b+1 else b) := by
    intro b hb
    rw [thetaLim_zero_eq_opow L b hb,o,log_one_right,expoT,opow_zero,zero_add]
  have prev {x : TSOrd} (e : IsEps x) (l : x < y) (g : ∀ z, IsEps z → x < z → y ≤ z)
      (f : ¬ BarFirst Ω y) : bar Ω y = ω ^ x := by
    rw [bar,if_neg f,prevOne L o h u d e l g,e]
  by_cases tail : EpsTail 1 a
  · rw [if_pos tail,oneSplit]
    change bar Ω y = ω ^ a
    obtain ⟨b,n,e,l,r⟩ := tail
    cases n with
    | zero =>
      simp only [Nat.cast_zero,add_zero] at r
      have S : lastSplit a = (0,b) := lastSplit_eq ⟨by rwa [zero_add],principal_of_eps e,
        ne_of_gt (zero_lt_one.trans l),dvd_zero _⟩
      rw [r]
      apply prev e (r ▸ v)
      · intro z ez lt
        have t : log ω y = b+1 := by rw [logy,if_pos ⟨b,0,e,l,by simpa using r⟩,r]
        have Y : ω ^ log ω y = y := by
          obtain ⟨w,H⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp h.2.1).resolve_left (ne_of_gt (zero_lt_one.trans (l.trans (r ▸ v))))
          rw [← H,log_opow one_lt_omega0]
        exact Y.ge.trans (by rw [t]; exact ((opow_le_opow_iff_right one_lt_omega0).mpr (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_iff.mpr lt)).trans ez.le)
      · unfold BarFirst preE endE
        change ¬ (a ≠ 0 ∧ ((lastSplit a).2 = 1 ∨ ¬ IsSupPt Ω (argD Ω y) (lastSplit a).1))
        rw [S]; exact fun q => q.2.elim (ne_of_gt l) (fun f => f (isSupPt_zero _))
    | succ n =>
      rw [Nat.cast_succ,← add_assoc] at r
      have S := congrArg lastSplit r
      rw [oneSplit] at S
      have f : BarFirst Ω y := ⟨by change a ≠ 0; rw [r,← Order.succ_eq_add_one]; exact ne_of_gt (zero_le.trans_lt (Order.lt_succ _)), Or.inl (congrArg Prod.snd S)⟩
      rw [bar,if_pos f,d,zero_add,theta _ ((first_data L h f).2.2.2.2.2.1)]
      change ω ^ (if EpsTail 1 (lastSplit a).1 then (lastSplit a).1+1 else (lastSplit a).1) = _
      rw [S]
      simp only [if_pos (show EpsTail 1 (b + ↑n) from ⟨b,n,e,l,rfl⟩),r]
  · rw [if_neg tail] at nz ⊢
    have an : a ≠ 0 := by
      rwa [logy,if_neg tail] at ln
    obtain ⟨r,p,q,k⟩ := lastSplit_spec an
    let b := (lastSplit a).1
    let c := (lastSplit a).2
    have cb : c ≤ b := Ordinal.le_of_dvd nz k
    have by' : b < y := (show b ≤ a from le_self_add.trans r.ge).trans_lt v
    have bv := by'.trans h.2.2.2
    have bc : BarFirst Ω y → ¬ EpsTail 1 b := by
      intro f
      rintro ⟨w,n,e,l,z⟩
      by_cases C : c = 1
      · exact tail ⟨w,n+1,e,l,by rw [Nat.cast_succ,← add_assoc,← z,← C]; exact r⟩
      have lim : Order.IsSuccLimit b := by
        obtain ⟨j,jr⟩ := k
        change b = c*j at jr
        rw [jr]
        apply isSuccLimit_mul_left (isSuccLimit_of_isPrincipal_add (lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr q) (Ne.symm C)) p)
        exact pos_iff_ne_zero.mpr (by intro z; rw [z,mul_zero] at jr; exact nz jr)
      cases n with
      | zero =>
        simp only [Nat.cast_zero,add_zero] at z
        have E : IsEps b := z.symm ▸ e
        exact (f.2.resolve_left C) (by rw [d]; exact (supOne L o (one_lt_of_eps E) (by'.trans u) bv).mpr E)
      | succ n =>
        rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one] at z
        change Order.IsSuccLimit b at lim
        rw [z] at lim
        exact lt_irrefl _ (lim.succ_lt (Order.lt_succ _))
    by_cases f : BarFirst Ω y
    · rw [bar,if_pos f,d,zero_add]; change thetaLim Ω 0 b = _; rw [theta b bv,if_neg (bc f)]
    · have C : 1 < c := lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr q) (fun z => f ⟨an,.inl z.symm⟩)
      have E := (supOne L o (C.trans_le cb) (by'.trans u) bv).mp (by rw [← d]; exact of_not_not (fun g => f ⟨an,.inr g⟩))
      apply prev E by' _ f
      intro z ez lt
      have Y : ω ^ log ω y = y := by
        obtain ⟨w,H⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp h.2.1).resolve_left (ne_of_gt (zero_le.trans_lt v))
        rw [← H,log_opow one_lt_omega0]
      apply Y.ge.trans
      rw [logy,if_neg tail]
      have az : a < z := r.symm ▸ (principal_of_eps ez lt (cb.trans_lt lt))
      exact ((opow_le_opow_iff_right one_lt_omega0).mpr az.le).trans ez.le

private theorem multPow (p : IsAddPrincipal x) : IsMultPrincipal (ω ^ x) := by
  obtain ⟨w,r⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  exact ⟨r ▸ isPrincipal_mul_omega0_opow_opow w,one_lt_opow.mpr ⟨one_lt_omega0,p.2⟩⟩

theorem bar_mnf_split (ht : IsE1 t) (p : IsAddPrincipal y) (m : ¬ IsMultPrincipal y)
    (w : t ^ ω < y) (u : y < infOp t) :
    let a := bar (baseΩ t) y
    let b := y / a
    a*b = y ∧ IsAddPrincipal a ∧ t ≤ a ∧ a < y ∧ IsMultPrincipal b ∧
      a = ω ^ (lastSplit (log ω y)).1 ∧ b = ω ^ (lastSplit (log ω y)).2 := by
  have L := baseLadder ht
  have d : t < y := (left_le_opow _ omega0_pos).trans_lt w
  obtain ⟨l,h,P,r,_,_,_⟩ := tsBase_bar_factor ht p d u
  have U : y < oneInf (baseΩ t) := by rw [← infOp_eq_oneInf L ht]; exact u
  have H := isTheta0_of_lt_oneInf L p.1 d.le U
  have Y : ω ^ log ω y = y := by
    obtain ⟨b,e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
    rw [← e,log_opow one_lt_omega0]
  have n : log ω y ≠ 0 := by
    intro z
    rw [z,opow_zero] at Y
    exact (ne_of_lt ((Order.one_le_iff_ne_zero.mpr (ne_of_gt L.zero_pos)).trans_lt d)) Y
  have N : ¬ IsEps y := fun e => m (e ▸ multPow p)
  have s := lastSplit_spec n
  have B := multPow (x := (lastSplit (log ω y)).2) ⟨s.2.1,s.2.2.1⟩
  have nz : (lastSplit (log ω y)).1 ≠ 0 := by
    intro z
    have g := s.1
    rw [z,zero_add] at g
    rw [← g,Y] at B
    exact m B
  have a : bar (baseΩ t) y = ω ^ (lastSplit (log ω y)).1 := by
    rcases ht with o|e
    · exact barOne L o H U (by by_contra z; exact N (eps_of_argD_ne_zero L H z).1) n nz
    · obtain ⟨b,E⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp s.2.1).resolve_left s.2.2.1
      have g : log ω y < ω ^ log ω y := lt_of_le_of_ne (right_le_opow _ one_lt_omega0) (by
        intro q; have f := q.trans Y; exact N (by unfold IsEps; exact (congrArg (fun z => ω ^ z) f).symm.trans Y))
      have A := lemma_2_51_bar L e g (Y.symm ▸ d) (Y.symm ▸ U) (ζk := b) (by change ω ^ b = _ at E; rw [E]; exact s) nz
      rwa [Y] at A
  have b : y / bar (baseΩ t) y = ω ^ (lastSplit (log ω y)).2 := by
    have j : bar (baseΩ t) y * ω ^ (lastSplit (log ω y)).2 = y := by rw [a,← opow_add,← s.1,Y]
    exact (congrArg (fun z => z / bar (baseΩ t) y) j.symm).trans (Ordinal.mul_div_cancel _ P.2)
  exact ⟨r,P,l,h,b.symm ▸ B,a,b⟩

#print axioms bar_mnf_split
#print axioms muEdgeLoc_holds
#print axioms lemma_3_26

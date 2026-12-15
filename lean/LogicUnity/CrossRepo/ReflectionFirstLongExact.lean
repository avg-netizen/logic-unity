import LogicUnity.CrossRepo.ReflectionFirstLongWave

/-! Exact native classification through the first ordinary strip with
a long ceiling wave. No hypothetical long map is used. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongExact

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary FirstLongWave
open TransfiniteWaveInduction (rho D H D_mono D_normal D_zero D_succ CorrectAt cutoff
  H_lt_next exact_transfinite_waves nonterminal_after_three_blocks band_or_limit boundary_enum
  no_fact_at_limit_boundary correct_inside_band)
open TransfiniteNames
open OrdinalSplitGame (unit unit_pos)
open OrdinaryWaveTail (D_shift)

abbrev O := Ordinal.{0}

theorem rho_aligned (k : ℕ) : unit k∣rho :=
  opow_dvd_opow _ (natCast_lt_omega0 k).le

theorem rho_twice : rho*2=rho+rho := by
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]

theorem small_power {r : O} (rs : r < rho) : ∃ k : ℕ, r < unit k := by
  letI : Nonempty (Set.Iio (ω:O)) := ⟨⟨0,omega0_pos⟩⟩
  change r < ω^(ω:O) at rs
  rw [opow_limit omega0_ne_zero isSuccLimit_omega0,Ordinal.lt_iSup_iff] at rs
  obtain ⟨q,hq⟩ := rs
  obtain ⟨k,eq⟩ := lt_omega0.mp q.prop
  exact ⟨k,by simpa only [unit,eq] using hq⟩

theorem nonaligned {i : O} (lo : rho < i) (hi : i < rho*2) : ∃ k : ℕ, ¬ unit k∣i := by
  let r := i-rho
  have sum : rho+r=i := Ordinal.add_sub_cancel_of_le lo.le
  have rpos : 0 < r := (isNormal_add_right rho).strictMono.lt_iff_lt.mp (by simpa only [add_zero,sum] using lo)
  have rhi : r < rho := (isNormal_add_right rho).strictMono.lt_iff_lt.mp
    (by rwa [sum,←rho_twice])
  obtain ⟨k,h⟩ := small_power rhi
  refine ⟨k,fun d => ?_⟩
  have dr : unit k∣r := (Ordinal.dvd_add_iff (rho_aligned k)).mp (sum.symm ▸ d)
  obtain ⟨q,rfl'⟩ := dr
  have qp : 0 < q := by
    by_contra! no
    have qz : q=0 := le_antisymm no zero_le
    rw [qz,mul_zero] at rfl'
    exact (ne_of_gt rpos) rfl'
  have ge := (isNormal_mul_right (unit_pos k)).strictMono.monotone (one_le_iff_pos.mpr qp)
  rw [mul_one,←rfl'] at ge
  exact not_lt_of_ge ge h

theorem at_limit {i : O} (lim : IsSuccLimit i) (older : ∀ z < D i, CorrectAt z) :
    LimitRoof (D i) := by
  intro z zi
  obtain ⟨j,ji,zj⟩ := (D_normal.lt_iff_exists_lt lim).mp zi
  have sj : j+1 < i := by rw [←succ_eq_add_one]; exact lim.isSuccPrelimit.succ_lt ji
  have roof : Roof (D (j+1)) := by
    have ab : H j < H j+1 := lt_add_one _
    have bc : H j+1 < D (j+1) := by
      rw [D_succ]
      apply (isNormal_add_right _).strictMono
      exact one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
    exact ⟨H j,H j+1,(older _ (D_mono sj) _ _ rfl).mpr
      ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,j,rfl,rfl⟩⟩
  exact ⟨D (j+1),zj.trans (D_mono (lt_add_one j)),D_mono sj,roof⟩

theorem enum_limit {i : O} (lim : IsSuccLimit i) (older : ∀ z < D i, CorrectAt z) :
    ∀ z ≤ D i, ClosedRoof z ↔ ∃ k ≤ i, D k=z := by
  intro z zi
  rcases lt_or_eq_of_le zi with lt|rfl
  · obtain ⟨j,ji,zj⟩ := (D_normal.lt_iff_exists_lt lim).mp lt
    constructor
    · intro h
      obtain ⟨k,kj,eq⟩ := (boundary_enum (D_mono ji) older _ zj.le).mp h
      exact ⟨k,kj.trans ji.le,eq⟩
    · rintro ⟨k,_,rfl⟩
      exact (boundary_enum (D_mono ji) older _ zj.le).mpr
        ⟨k,(D_mono.lt_iff_lt.mp zj).le,rfl⟩
  · exact iff_of_true (Or.inr (at_limit lim older)) ⟨i,le_rfl,rfl⟩

theorem no_move_to_middle_limit {i e : O} (ir : rho < i) (it : i ≤ rho*2)
    (lim : IsSuccLimit i) (older : ∀ z < D i, CorrectAt z) (ec : e < D i)
    (g : Map Fact e (D i) true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=D i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : e=cutoff := by
  have epoint : g.fn ⟨e,(show e ≤ e from le_rfl)⟩ =
      (⟨D i,(show D i ≤ D i from le_rfl)⟩ : Point (D i)) := Subtype.ext cap
  have lc := at_limit lim older
  have limE : LimitRoof e := by
    have pull := map_test g boundary ⟨e,(show e ≤ e from le_rfl)⟩
    rw [epoint] at pull
    have h := (boundary_view true (show e ≤ e from le_rfl)).mp
      (pull.mp ((boundary_view true (show D i ≤ D i from le_rfl)).mpr (Or.inr lc)))
    exact h.resolve_left (fun a => (lt_irrefl e) a.1)
  rcases lt_trichotomy e cutoff with lt|eq|gt
  · obtain ⟨j,jr,ej⟩ := (D_normal.lt_iff_exists_lt WaveGeometry.rho_limit).mp lt
    have ji := jr.trans ir
    have jc := D_mono ji
    have r := reachable_of_index D_zero D_mono (boundary_enum jc older) jc le_rfl jr
    obtain ⟨bound,_⟩ := reachable_fixed g cap r
    exact ((not_lt_of_ge bound) ej).elim
  · exact eq
  · obtain ⟨u,ui,eu⟩ := (D_normal.lt_iff_exists_lt lim).mp ec
    obtain ⟨m,mu,me⟩ := (boundary_enum (D_mono ui) older _ eu.le).mp (Or.inr limE)
    have rm : rho < m := D_mono.lt_iff_lt.mp (me.symm ▸ gt)
    have si : m+1 < i := by
      rw [←succ_eq_add_one]
      exact lim.isSuccPrelimit.succ_lt (mu.trans_lt ui)
    let r := (m+1)-rho
    have sum : rho+r=m+1 := Ordinal.add_sub_cancel_of_le (rm.trans (lt_add_one m)).le
    have short : r < rho := (isNormal_add_right rho).strictMono.lt_iff_lt.mp
      (by rw [sum,←rho_twice]; exact si.trans_le it)
    let P : O → Prop := fun x => ∃ xe : x ≤ e,(g.fn ⟨x,xe⟩).val=x
    have start : P (D rho) := ⟨gt.le,fix _ gt⟩
    have hop : ∀ (k : ℕ) {x y}, P x → x < y → y < D i → RoofIndexLevel k y →
        (∀ z, x < z → z < y → ¬ RoofIndexLevel k z) → P y := by
      intro k x y p xy yc mark least
      obtain ⟨xe,xf⟩ := p
      obtain ⟨ye,yf⟩ := next_level_fixed g cap xe xf xy yc mark least (k := k)
      exact ⟨ye.le,yf⟩
    have out : P (D (rho+r)) := relative_index_run D_mono (boundary_enum (D_mono si) older)
      (D_mono si) hop rho_aligned short (by rw [sum]) start
    obtain ⟨hi,_⟩ := out
    rw [sum,←me] at hi
    exact ((not_lt_of_ge hi) (D_mono (lt_add_one m))).elim

theorem terminal_cap_of_length {c : O} {xs : List O} {l : ℕ}
    (len : xs.length=l+1)
    (last : xs.getLast?=some c) (f : Fact xs l) :
    ∃ e, xs.head?=some e ∧ xs.length=l+1 ∧ 2 ≤ l ∧ e < c ∧
      ∃ g : Map Fact e c true, (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c ∧
        ∀ x : Point e, x.val < e → (g.fn x).val=x.val := by
  have low := (fact_iff_candidate last).mp f
  have minlen := low.2.1
  have l2 : 2 ≤ l := by omega
  have high : (l != 1)=true := bne_iff_ne.mpr (by omega)
  rw [high] at low
  obtain ⟨_,_,a,e,head,src,ec,g,pins⟩ := low
  have index : xs.length-1-l=0 := by omega
  rw [index,←List.head?_eq_getElem?,head] at src
  have ea : a=e := Option.some.inj src
  subst a
  exact ⟨e,head,len,l2,ec,g,pins.cap,pins.fixed⟩

theorem terminal_cap {c : O} (bound : c ≤ cutoff+cutoff+cutoff) {xs : List O} {l : ℕ}
    (last : xs.getLast?=some c) (f : Fact xs l) :
    ∃ e, xs.head?=some e ∧ xs.length=l+1 ∧ 2 ≤ l ∧ e < c ∧
      ∃ g : Map Fact e c true, (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c ∧
        ∀ x : Point e, x.val < e → (g.fn x).val=x.val := by
  have shape := (fact_shape f).1.2
  apply terminal_cap_of_length _ last f
  by_contra! h
  exact (not_lt_of_ge bound) (nonterminal_after_three_blocks f last (by omega))

theorem no_fact_in_middle_limit {i : O} (ir : rho < i) (it : i < rho*2)
    (lim : IsSuccLimit i) (older : ∀ z < D i, CorrectAt z) {xs : List O} {l : ℕ}
    (last : xs.getLast?=some (D i)) : ¬ Fact xs l := by
  intro f
  have bound : D i ≤ cutoff+cutoff+cutoff := by
    have hi := (D_mono it).le
    change D i ≤ target at hi
    rw [target_formula] at hi
    exact hi.trans le_self_add
  obtain ⟨e,_,_,_,ec,g,cap,fix⟩ := terminal_cap bound last f
  have eq := no_move_to_middle_limit ir it.le lim older ec g cap fix
  subst e
  obtain ⟨k,fail⟩ := nonaligned ir it
  have cutOlder : ∀ z < cutoff, CorrectAt z := fun z h => exact_transfinite_waves z h.le
  have atCut := at_limit WaveGeometry.rho_limit cutOlder
  have onCut := (level_on_index D_mono (enum_limit WaveGeometry.rho_limit cutOlder) le_rfl k).mpr
    (rho_aligned k)
  have onI : RoofIndexLevel k (D i) := by
    have push := map_test g (boundaryLevel k) ⟨cutoff,(show cutoff ≤ cutoff from le_rfl)⟩
    have ep : g.fn ⟨cutoff,(show cutoff ≤ cutoff from le_rfl)⟩ =
        (⟨D i,(show D i ≤ D i from le_rfl)⟩ : Point (D i)) := Subtype.ext cap
    rw [ep] at push
    exact (boundaryLevel_at_limit true le_rfl (at_limit lim older) k).mp
      (push.mpr ((boundaryLevel_at_limit true le_rfl atCut k).mpr onCut))
  exact fail ((level_on_index D_mono (enum_limit lim older) le_rfl k).mp onI)

theorem exact_strip (c : O) (hi : c < target) : CorrectAt c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    by_cases z : c ≤ cutoff
    · exact exact_transfinite_waves c z
    · have co : cutoff < c := lt_of_not_ge z
      have old : ∀ z < c, CorrectAt z := fun z h => ih z h (h.trans hi)
      rcases band_or_limit (cutoff_pos.trans co) (show c ≤ D (rho*2) from hi.le) with
        ⟨j,_,low,top⟩ | ⟨i,_,lim,eq⟩
      · exact correct_inside_band low top old
      · subst c
        have ir : rho < i := D_mono.lt_iff_lt.mp co
        have it : i < rho*2 := D_mono.lt_iff_lt.mp hi
        intro xs l last
        constructor
        · exact fun f => (no_fact_in_middle_limit ir it lim old last f).elim
        · rintro ⟨_,_,_,j,e,_⟩
          have e' : i=j+1 := D_mono.injective e
          have ht : j < i := e'.symm ▸ lt_add_one j
          have h' := lim.isSuccPrelimit.succ_lt ht
          rw [succ_eq_add_one,←e'] at h'
          exact ((lt_irrefl _) h').elim

/-- Exact full native row relation at the first long roof. -/
theorem exact_long_roof {xs : List O} {l : ℕ} (last : xs.getLast?=some target) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2 ≤ l ∧ xs.head?=some cutoff := by
  have bound : target ≤ cutoff+cutoff+cutoff := by rw [target_formula]; exact le_self_add
  constructor
  · intro f
    obtain ⟨e,head,len,step,ec,g,cap,fix⟩ := terminal_cap bound last f
    have ir : rho < rho*2 := by rw [rho_twice]; exact lt_add_of_pos_right _ WaveGeometry.rho_pos
    have e' := no_move_to_middle_limit ir le_rfl WaveGeometry.rho_mul_two_limit exact_strip ec g cap fix
    exact ⟨(fact_shape f).1.1,len,step,head.trans (congrArg some e')⟩
  · rintro ⟨inc,len,step,head⟩
    exact first_long_wave_of_strip exact_strip head last inc len step

/-- An actual ordinary row lies strictly inside the first long row.
The initial one-scale age therefore cannot already contain this
nested pair of distinct primitive intervals. -/
theorem canonical_first_nesting :
    cutoff < H rho ∧ D (rho+1) < target ∧
    Fact [cutoff,H rho,target] 2 ∧
    Fact [H rho,H rho+1,D (rho+1)] 2 := by
  have ah : cutoff<H rho := TransfiniteWaveInduction.H_gt_D rho
  have ht : H rho<D (rho+1) := H_lt_next rho
  have rt : D (rho+1)<target := by
    apply D_mono
    rw [rho_twice]
    exact (isNormal_add_right rho).strictMono
      (one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0))
  have ab : H rho<H rho+1 := lt_add_one _
  have br : H rho+1<D (rho+1) := by
    rw [D_succ]
    apply (isNormal_add_right _).strictMono
    exact one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  exact ⟨ah,rt,(exact_long_roof rfl).mpr ⟨by simp [ah,ht.trans rt,ah.trans (ht.trans rt)],rfl,by decide,rfl⟩,
    (exact_strip _ rt _ _ rfl).mpr ⟨by simp [ab,br,ab.trans br],rfl,by decide,rho,rfl,rfl⟩⟩

theorem unique_through_long_roof {c x y u v : O} (ct : c≤target)
    (f : Fact [x,y,c] 2) (g : Fact [u,v,c] 2) : x=u := by
  rcases lt_or_eq_of_le ct with lt|rfl
  · obtain ⟨_,_,_,i,ie,ih⟩ := (exact_strip c lt _ _ rfl).mp f
    obtain ⟨_,_,_,j,je,jh⟩ := (exact_strip c lt _ _ rfl).mp g
    have e : i+1=j+1 := D_mono.injective (ie.symm.trans je)
    have ij : i=j := by
      rw [←succ_eq_add_one,←succ_eq_add_one] at e
      exact le_antisymm (succ_le_succ_iff.mp e.le) (succ_le_succ_iff.mp e.ge)
    subst j
    exact Option.some.inj (ih.trans jh.symm)
  · exact Option.some.inj (((exact_long_roof rfl).mp f).2.2.2.trans
      ((exact_long_roof rfl).mp g).2.2.2.symm)

/-- The checked exclusion extends to θ·4 by using the new unique-head
cut at θ·2 and the two unavoidable θ gaps. -/
theorem nonterminal_after_four_blocks {c : O} {xs : List O} {l : ℕ}
    (f : Fact xs l) (last : xs.getLast?=some c) (wide : l+1<xs.length) :
    cutoff+cutoff+cutoff+cutoff<c := by
  have h := nonterminal_beyond_unique_cut (D:=target) f last wide
    (fun ct => unique_through_long_roof ct)
  simpa only [target_formula,←TransfiniteWaveInduction.cutoff_formula] using h

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongExact

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongExact.exact_strip
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongExact.exact_long_roof

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongExact.canonical_first_nesting
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongExact.nonterminal_after_four_blocks

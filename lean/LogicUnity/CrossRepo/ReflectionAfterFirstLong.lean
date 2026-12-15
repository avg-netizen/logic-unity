import LogicUnity.CrossRepo.ReflectionPostLongBand

/-! Native post-long ordinals through the next macro boundary.
The visible accumulated roof pins the new relative marker origin. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterFirstLong

open Ordinal Order WaveBoundary FirstLongWave FirstLongExact PostLongBand
open TransfiniteWaveInduction (rho cutoff D H D_mono D_normal D_zero D_succ CorrectAt Formula
  band_or_limit H_lt_next)
open OrdinaryWaveTail (D_mul)
open TransfiniteNames

abbrev O := Ordinal.{0}
noncomputable def origin : O := rho*2
noncomputable def third : O := D (rho*3)

theorem third_formula : third=cutoff+cutoff+cutoff := by
  have a : third=target+cutoff := by
    rw [third,target,cutoff,D_mul,D_mul,D_mul,←mul_assoc,←mul_assoc]
    rw [show (3:O)=2+1 by norm_num,mul_add,mul_one]
  rw [a,target_formula]

def PatchedFormula (c : O) (xs : List O) (l : ℕ) : Prop :=
  if c=target then xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2 ≤ l ∧ xs.head?=some cutoff
  else Formula c xs l

def PatchedAt (c : O) : Prop :=
  ∀ xs l, xs.getLast?=some c → (Fact xs l ↔ PatchedFormula c xs l)

theorem patched_before {c : O} (ct : c ≤ target) : PatchedAt c := by
  intro xs l last
  rcases lt_or_eq_of_le ct with lt|rfl
  · simpa [PatchedFormula,ne_of_lt lt] using exact_strip c lt xs l last
  · simpa [PatchedFormula] using exact_long_roof last

theorem succ_not_origin (j : O) : j+1≠origin := by
  intro eq
  have jlt : j < origin := eq ▸ lt_add_one j
  have h : Order.succ j < origin := WaveGeometry.rho_mul_two_limit.isSuccPrelimit.succ_lt jlt
  rw [succ_eq_add_one,eq] at h
  exact (lt_irrefl _) h

theorem successor_roof {c j : O} (lt : D (j+1) < c) (old : ∀ z < c, PatchedAt z) :
    Roof (D (j+1)) := by
  have ab : H j < H j+1 := lt_add_one _
  have bc : H j+1 < D (j+1) := by
    rw [D_succ]
    apply (isNormal_add_right _).strictMono
    exact one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  have ne : D (j+1)≠target := fun e => succ_not_origin j (D_mono.injective e)
  refine ⟨H j,H j+1,(old _ lt _ _ rfl).mpr ?_⟩
  simp only [PatchedFormula,ne,if_false]
  exact ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,j,rfl,rfl⟩

theorem all_fact_roof {c z : O} (zc : z < c) (old : ∀ t < c, PatchedAt t)
    {xs : List O} {l : ℕ} (f : Fact xs l) (last : xs.getLast?=some z) :
    z=target ∨ ∃ j, z=D (j+1) := by
  by_cases eq : z=target
  · exact Or.inl eq
  · have h := (old z zc xs l last).mp f
    simp only [PatchedFormula,eq,if_false,Formula] at h
    obtain ⟨_,_,_,j,e,_⟩ := h
    exact Or.inr ⟨j,e⟩

theorem closed_grid {c j : O} (jc : D j < c) (old : ∀ z < c, PatchedAt z) :
    ClosedRoof (D j) := by
  rcases eq_or_ne j 0 with rfl|nz
  · rw [D_zero]
    exact Or.inr (fun q h => (not_lt_of_ge (zero_le : 0 ≤ q) h).elim)
  · rcases mem_range_succ_or_isSuccPrelimit j with ⟨i,eq⟩|p
    · rw [succ_eq_add_one] at eq
      subst j
      exact Or.inl (successor_roof jc old)
    · right
      intro q qj
      have lim : IsSuccLimit j := isSuccLimit_iff.mpr ⟨nz,p⟩
      obtain ⟨i,ij,qi⟩ := (D_normal.lt_iff_exists_lt lim).mp qj
      have sj : i+1 < j := by rw [←succ_eq_add_one]; exact p.succ_lt ij
      have ds := D_mono sj
      exact ⟨D (i+1),qi.trans (D_mono (lt_add_one i)),ds,successor_roof (ds.trans jc) old⟩

theorem fact_bounded_grid {c n z : O} (top : c ≤ D (n+1)) (after : target ≤ D n)
    (old : ∀ t < c, PatchedAt t) (zc : z < c)
    {xs : List O} {l : ℕ} (f : Fact xs l) (last : xs.getLast?=some z) :
    z ≤ D n := by
  rcases all_fact_roof zc old f last with eq|⟨j,eq⟩
  · rwa [eq]
  · have t : D (j+1) < D (n+1) := eq ▸ zc.trans_le top
    exact eq.symm ▸ D_mono.monotone (lt_add_one_iff.mp (D_mono.lt_iff_lt.mp t))

theorem enum_grid {c n : O} (nc : D n < c) (old : ∀ z < c, PatchedAt z) :
    ∀ z ≤ D n, ClosedRoof z ↔ ∃ j ≤ n, D j=z := by
  intro z zn
  constructor
  · intro h
    by_cases zp : z=0
    · subst z
      exact ⟨0,zero_le,D_zero⟩
    · rcases band_or_limit (lt_of_le_of_ne zero_le (Ne.symm zp)) zn with
        ⟨j,jn,dj,top⟩ | ⟨j,jn,_,eq⟩
      · by_cases tt : z=target
        · have tn : D origin ≤ D n := by change target ≤ D n; rwa [←tt]
          exact ⟨origin,D_mono.le_iff_le.mp tn,tt.symm⟩
        · by_contra! no
          have gap (q : O) (jq : D j < q) (qz : q ≤ z) (hf : Roof q) : False := by
            obtain ⟨x,y,f⟩ := hf
            rcases all_fact_roof (qz.trans_lt (zn.trans_lt nc)) old f rfl with qt|⟨k,eq⟩
            · have jt : D j < D origin := by change D j < target; rwa [←qt]
              have jo : j < origin := D_mono.lt_iff_lt.mp jt
              have lo : D (j+1) ≤ target := D_mono.monotone (add_one_le_iff.mpr jo)
              have sq := le_antisymm (top.trans lo) (qt ▸ qz)
              exact tt sq
            · have ke : D (k+1) ≤ D (j+1) := eq.symm ▸ qz.trans top
              have kj : k+1=j+1 := le_antisymm (D_mono.le_iff_le.mp ke)
                (add_one_le_iff.mpr (D_mono.lt_iff_lt.mp (eq ▸ jq)))
              have atEnd : q=D (j+1) := eq.trans (congrArg D kj)
              have zz : D (j+1)=z := le_antisymm (atEnd ▸ qz) top
              exact no (j+1) (add_one_le_iff.mpr jn) zz
          rcases h with roof|lim
          · exact gap z dj le_rfl roof
          · obtain ⟨q,jq,qz,r⟩ := lim (D j) dj
            exact gap q jq qz.le r
      · exact ⟨j,jn,eq.symm⟩
  · rintro ⟨j,_,rfl⟩
    exact closed_grid (zn.trans_lt nc) old

theorem unique_of_patched {c x y u v : O} (ok : PatchedAt c)
    (f : Fact [x,y,c] 2) (g : Fact [u,v,c] 2) : x=u := by
  by_cases eq : c=target
  · subst c
    exact unique_through_long_roof le_rfl f g
  · have a := (ok _ _ rfl).mp f
    have b := (ok _ _ rfl).mp g
    simp only [PatchedFormula,eq,if_false,Formula] at a b
    obtain ⟨_,_,_,i,ie,ih⟩ := a
    obtain ⟨_,_,_,j,je,jh⟩ := b
    have e : i+1=j+1 := D_mono.injective (ie.symm.trans je)
    rw [←succ_eq_add_one,←succ_eq_add_one] at e
    have ij : i=j := le_antisymm (succ_le_succ_iff.mp e.le) (succ_le_succ_iff.mp e.ge)
    subst j
    exact Option.some.inj (ih.trans jh.symm)

theorem next_band {c n : O} (low : D n < c) (top : c ≤ D (n+1))
    (tl : target < c) (old : ∀ z < c, PatchedAt z) :
    PatchedAt c := by
  have after : target ≤ D n := by
    by_contra! no
    have tn : n < origin := D_mono.lt_iff_lt.mp no
    have nle : D (n+1) ≤ target := D_mono.monotone (add_one_le_iff.mpr tn)
    exact (not_lt_of_ge (top.trans nle)) tl
  intro xs l last
  simp only [PatchedFormula,ne_of_gt tl,if_false]
  have upper : c ≤ D n+rho+rho := by rwa [←D_succ]
  have test := band_of_protected_roofs_terminal low (closed_grid low old) upper
    (fun _ _ hl f => not_nonterminal_of_unique_earlier_heads f hl
      (fun zc => unique_of_patched (old _ zc)))
    (fun _ _ _ f last zc => fact_bounded_grid top after old zc f last) (l := l) last
  rw [test]
  simp only [Formula,D_succ]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨eq,h⟩
    exact ⟨n,eq,h⟩
  · rintro ⟨j,eq,h⟩
    have jcap : c=D (j+1) := by rwa [D_succ]
    have jt : j+1 ≤ n+1 := D_mono.le_iff_le.mp (jcap ▸ top)
    have jl : n < j+1 := D_mono.lt_iff_lt.mp (jcap ▸ low)
    have jj : j+1=n+1 := le_antisymm jt (add_one_le_iff.mpr jl)
    have jn : j=n := by
      rw [←succ_eq_add_one,←succ_eq_add_one] at jj
      exact le_antisymm (succ_le_succ_iff.mp jj.le) (succ_le_succ_iff.mp jj.ge)
    subst j
    exact ⟨eq,h⟩

theorem origin_aligned (k : ℕ) : OrdinalSplitGame.unit k∣origin := by
  obtain ⟨s,hs⟩ := rho_aligned k
  exact ⟨s*2,by rw [origin,hs,mul_assoc]⟩

theorem limit_after_origin {i : O} (oi : origin < i) (it : i ≤ rho*3)
    (lim : IsSuccLimit i) (old : ∀ z < D i, PatchedAt z) {xs : List O} {l : ℕ}
    (last : xs.getLast?=some (D i)) : ¬ Fact xs l := by
  intro f
  have len := not_nonterminal_of_unique_earlier_heads f last (fun zc => unique_of_patched (old _ zc))
  obtain ⟨e,_,_,_,ec,g,cap,fix⟩ := terminal_cap_of_length len last f
  have tc : target < D i := D_mono oi
  have te := source_after_first_long tc g
  obtain ⟨j,ji,ej⟩ := (D_normal.lt_iff_exists_lt lim).mp ec
  have oj : origin < j := D_mono.lt_iff_lt.mp (te.trans ej)
  let r := j-origin
  have eq : origin+r=j := Ordinal.add_sub_cancel_of_le oj.le
  have fold : rho*3=origin+rho := by rw [origin,show (3:O)=2+1 by norm_num,mul_add,mul_one]
  have short : r < rho := (isNormal_add_right origin).strictMono.lt_iff_lt.mp
    (by rw [eq,←fold]; exact ji.trans_le it)
  let P : O → Prop := fun x => ∃ xe : x ≤ e,(g.fn ⟨x,xe⟩).val=x
  have start : P (D origin) := ⟨te.le,fix _ te⟩
  have hop : ∀ (k : ℕ) {x y}, P x → x < y → y < D i → RoofIndexLevel k y →
      (∀ z, x < z → z < y → ¬ RoofIndexLevel k z) → P y := by
    intro k x y p xy yc mark least
    obtain ⟨xe,xf⟩ := p
    obtain ⟨ye,yf⟩ := next_level_fixed g cap xe xf xy yc mark least (k := k)
    exact ⟨ye.le,yf⟩
  have out : P (D (origin+r)) := relative_index_run D_mono (enum_grid (D_mono ji) old)
    (D_mono ji) hop origin_aligned short (by rw [eq]) start
  obtain ⟨le,_⟩ := out
  rw [eq] at le
  exact not_lt_of_ge le ej

/-- The full native diagram through θ·3, with precisely one
exceptional long ceiling at θ·2. -/
theorem exact_through_third (c : O) (top : c ≤ third) : PatchedAt c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    by_cases ct : c ≤ target
    · exact patched_before ct
    · have tl := lt_of_not_ge ct
      have old : ∀ z < c, PatchedAt z := fun z zc => ih z zc (zc.le.trans top)
      rcases band_or_limit (cutoff_pos.trans (below_target.trans tl)) (show c ≤ D (rho*3) from top) with
        ⟨j,_,low,upper⟩ | ⟨i,it,lim,eq⟩
      · exact next_band low upper tl old
      · subst c
        have oi : origin < i := D_mono.lt_iff_lt.mp tl
        intro xs l last
        simp only [PatchedFormula,ne_of_gt tl,if_false]
        constructor
        · exact fun f => (limit_after_origin oi it lim old last f).elim
        · rintro ⟨_,_,_,j,e,_⟩
          have e' : i=j+1 := D_mono.injective e
          have ht : j < i := e'.symm ▸ lt_add_one j
          have h' := lim.isSuccPrelimit.succ_lt ht
          rw [succ_eq_add_one,←e'] at h'
          exact ((lt_irrefl _) h').elim

theorem no_roof_at_third {xs : List O} {l : ℕ} (last : xs.getLast?=some third) :
    ¬ Fact xs l := by
  have ix : origin < rho*3 := by
    rw [origin,show (3:O)=2+1 by norm_num,mul_add,mul_one]
    exact lt_add_of_pos_right _ WaveGeometry.rho_pos
  have lim : IsSuccLimit (rho*3) := by
    rw [show (3:O)=2+1 by norm_num,mul_add,mul_one]
    exact isSuccLimit_add _ WaveGeometry.rho_limit
  exact limit_after_origin ix le_rfl lim
    (fun z zc => exact_through_third z zc.le) last

theorem unique_through_third {c x y u v : O} (ct : c ≤ third)
    (f : Fact [x,y,c] 2) (g : Fact [u,v,c] 2) : x=u :=
  unique_of_patched (exact_through_third c ct) f g

theorem nonterminal_after_five_blocks {c : O} {xs : List O} {l : ℕ}
    (f : Fact xs l) (last : xs.getLast?=some c) (wide : l+1<xs.length) :
    cutoff+cutoff+cutoff+cutoff+cutoff<c := by
  have h := nonterminal_beyond_unique_cut (D:=third) f last wide
    (fun ct => unique_through_third ct)
  simpa only [third_formula,←TransfiniteWaveInduction.cutoff_formula] using h

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterFirstLong

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterFirstLong.exact_through_third

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterFirstLong.no_roof_at_third
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AfterFirstLong.nonterminal_after_five_blocks

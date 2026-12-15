import LogicUnity.CrossRepo.ReflectionFirstLongExact
import LogicUnity.CrossRepo.ReflectionIteratedRoofScales

/-! Restart ordinary waves at an already active long roof. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostLongBand

open Ordinal FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open IteratedRoofScales
open Ordinal Order WaveBoundary FirstLongWave FirstLongExact
open TransfiniteWaveInduction (rho cutoff D D_succ D_zero D_mono)
abbrev O := Ordinal.{0}

theorem closed_target : ClosedRoof target := by
  right
  exact at_limit WaveGeometry.rho_mul_two_limit exact_strip

/-- A completed boundary followed by a roof-free open interval forces
the same two-gap row shape, including when the boundary is long. -/
theorem band_of_protected_roofs_terminal {b c : O} (bc : b < c) (bd : ClosedRoof b)
    (upper : c ≤ b+rho+rho)
    (term : ∀ ys k, ys.getLast?=some c → Fact ys k → ys.length=k+1)
    (older : ∀ ys k z, Fact ys k → ys.getLast?=some z → z<c → z≤b)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      c=b+rho+rho ∧ xs.head?=some (b+rho) := by
  constructor
  · intro f
    obtain ⟨e,head,len,steps,_,g,cap,fix⟩ := terminal_cap_of_length (term xs l last f) last f
    have largest : ∀ q : O, b < q → q ≤ c → ¬ ((q<c ∧ Roof q) ∨ LimitRoof q) := by
      intro q bq qc h
      rcases h with ⟨lt,h⟩|h
      · obtain ⟨u,v,f⟩ := h
        exact (not_lt_of_ge (older [u,v,q] 2 q f rfl lt)) bq
      · obtain ⟨z,bz,zq,roof⟩ := h b bq
        obtain ⟨u,v,f⟩ := roof
        exact (not_lt_of_ge (older [u,v,z] 2 z f rfl (zq.trans_le qc))) bz
    have be := last_boundary_fixed g cap fix bc bd largest
    obtain ⟨eqe,eqc,_,_⟩ := terminal_after_boundary f head last be upper
    exact ⟨(fact_shape f).1.1,len,steps,eqc,head.trans (congrArg some eqe)⟩
  · rintro ⟨inc,len,l2,ce,head⟩
    apply OrdinalSplitGame.ordinary_wave_checked head (ce ▸ last) inc len l2
    · intro ys k z f hl lt
      exact older ys k z f hl (ce.symm ▸ lt)
    · intro ys f hl
      have lastC := ce.symm ▸ hl
      obtain ⟨_,_,_,step,_,_,_,_⟩ := terminal_cap_of_length (term ys 1 lastC f) lastC f
      omega

theorem rho_pair_le_cutoff : rho+rho≤cutoff := by
  have h := D_mono.monotone (one_lt_omega0.trans_le
    (Ordinal.right_le_opow ω one_lt_omega0)).le
  rwa [←zero_add (1:O),D_succ,D_zero,zero_add] at h


theorem band_of_protected_roofs {b c : O} (bc : b < c) (bd : ClosedRoof b)
    (upper : c ≤ b+rho+rho) (bound : c ≤ cutoff+cutoff+cutoff)
    (older : ∀ ys k z, Fact ys k → ys.getLast?=some z → z<c → z≤b)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      c=b+rho+rho ∧ xs.head?=some (b+rho) := by
  apply band_of_protected_roofs_terminal bc bd upper _ older last
  intro ys k hl f
  obtain ⟨_,_,len,_,_,_,_,_⟩ := terminal_cap bound hl f
  exact len

/-- Once the left boundary is closed, the next actual band is
determined throughout by transfinite induction inside it. -/
theorem restart_band {b : O} (closed : ClosedRoof b)
    (small : b+rho+rho ≤ cutoff+cutoff+cutoff)
    (c : O) (low : b < c) (high : c ≤ b+rho+rho)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      c=b+rho+rho ∧ xs.head?=some (b+rho) := by
  induction c using (wellFounded_lt (α:=O)).induction generalizing xs l with
  | h c ih =>
    apply band_of_protected_roofs low closed high (high.trans small) _ last
    intro ys k z f hl zc
    by_contra! bz
    have ztop := (ih z zc bz (zc.le.trans high) hl).mp f
    have ze := ztop.2.2.2.1
    rw [ze] at zc
    exact (not_lt_of_ge high) zc

/-- The very next ordinary band after the long wave, in the full
diagram. This includes affirmative native rows at its far endpoint. -/
theorem exact_next_band (c : O) (low : target < c) (high : c ≤ target+rho+rho)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      c=target+rho+rho ∧ xs.head?=some (target+rho) := by
  apply restart_band closed_target _ c low high last
  rw [add_assoc,target_formula]
  exact (isNormal_add_right _).strictMono.monotone rho_pair_le_cutoff

noncomputable def grid (n : ℕ) : O := target+D (n:O)

theorem grid_succ (n : ℕ) : grid (n+1)=grid n+rho+rho := by
  simp only [grid,Nat.cast_succ,D_succ,add_assoc]

theorem grid_bound (n : ℕ) : grid n≤cutoff+cutoff+cutoff := by
  have h : (n:O)<rho := (natCast_lt_omega0 n).trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  rw [grid,target_formula]
  exact (isNormal_add_right _).strictMono.monotone (D_mono h).le

theorem grid_closed (n : ℕ) : ClosedRoof (grid n) := by
  induction n with
  | zero =>
    have h : grid 0=target := by simp [grid,D_zero]
    rw [h]; exact closed_target
  | succ n ih =>
    have gn := grid_succ n
    have high : grid n+rho+rho≤cutoff+cutoff+cutoff := gn ▸ grid_bound (n+1)
    let a := grid n+rho
    have aa : grid n<a := lt_add_of_pos_right _ WaveGeometry.rho_pos
    have ab : a<a+1 := lt_add_one _
    have bc : a+1<grid (n+1) := by
      rw [gn]
      apply (isNormal_add_right _).strictMono
      exact one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
    have lo := aa.trans (ab.trans bc)
    exact Or.inl ⟨a,a+1,(restart_band ih high _ lo gn.le rfl).mpr
      ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,gn,rfl⟩⟩

/-- All finite successor bands after the first long wave, including
the exact geometry of every row at every intermediate cutoff. -/
theorem exact_finite_bands (n : ℕ) (c : O) (low : grid n < c) (high : c≤grid (n+1))
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      c=grid (n+1) ∧ xs.head?=some (grid n+rho) := by
  have e := grid_succ n
  simpa only [←e] using restart_band (grid_closed n)
    (e ▸ grid_bound (n+1)) c low (high.trans e.le) last

theorem no_earlier_marked_roof {b : O} (lt : b < target) : ¬ AtScale 1 b := by
  rintro ⟨⟨x,y,f⟩,cof⟩
  obtain ⟨_,_,_,j,be,_⟩ := (exact_strip b lt _ _ rfl).mp f
  have jlt : D j<b := be.symm ▸ D_mono (lt_add_one j)
  obtain ⟨z,jz,zb,⟨u,v,g⟩⟩ := cof (D j) jlt
  obtain ⟨_,_,_,k,ze,_⟩ := (exact_strip z (zb.trans lt) _ _ rfl).mp g
  have ij : k+1≤j := by
    apply (lt_add_one_iff).mp
    apply D_mono.lt_iff_lt.mp
    rwa [←ze,←be]
  exact (not_lt_of_ge (ze.symm ▸ D_mono.monotone ij)) jz

/-- Seeing the first long roof is elementary, although it is invisible
in its own top-masked view. Every map into a later cap has source
strictly beyond that roof. This applies to nonterminal maps too. -/
theorem source_after_first_long {e c : O} {high : Bool}
    (tc : target < c) (g : Map Fact e c high) : target < e := by
  by_contra! et
  have roofT : Roof target := ⟨cutoff,TransfiniteWaveInduction.H rho,canonical_first_nesting.2.2.1⟩
  have marker : AtScale 1 target := ⟨roofT,at_limit WaveGeometry.rho_mul_two_limit exact_strip⟩
  let φ : language.Sentence := (scaleTest 1).ex
  have realize {b : O} :
      @Sentence.Realize language (Point b) (structureOf (view Fact b high)) φ ↔
      ∃ z : Point b, z.val<b ∧ AtScale 1 z.val := by
    letI := structureOf (view Fact b high)
    change ((scaleTest 1).ex).Realize (Empty.elim : Empty → Point b) Fin.elim0 ↔ _
    rw [BoundedFormula.realize_ex]
    apply exists_congr
    intro z
    exact scale_view z.prop high 1
  have dst := realize.mpr ⟨⟨target,tc.le⟩,tc,marker⟩
  have transfer := @ElementaryEmbedding.map_sentence language (Point e) (Point c)
    (structureOf (view Fact e high)) (structureOf (view Fact c high)) g φ
  obtain ⟨z,ze,h⟩ := realize.mp (transfer.mpr dst)
  exact no_earlier_marked_roof (ze.trans_le et) h

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostLongBand

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostLongBand.exact_next_band

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostLongBand.exact_finite_bands

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostLongBand.source_after_first_long

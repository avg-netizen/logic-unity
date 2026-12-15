import LogicUnity.CrossRepo.ReflectionTwoScaleCore

/-! Exact canonical two-scale waves through ω^(ω·3). -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleExact

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary TwoScaleCore TransfiniteNames
open TransfiniteWaveInduction (rho D H cutoff D_normal D_mono D_zero band_or_limit CorrectAt Formula)
open FirstLongExact (terminal_cap_of_length)
open SecondLong (missing_level)

abbrev O := Ordinal.{0}

theorem overshoot {a j i e : O} (al : ∀ k, OrdinalSplitGame.unit k∣a)
    (ae : D a < e) (ej : e < D j) (ji : j < i) (jr : j < a+rho)
    (old : ∀ z < D i, Correct z) (g : Map Fact e (D i) true)
    (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=D i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : False := by
  have aj : a < j := D_mono.lt_iff_lt.mp (ae.trans ej)
  let r := j-a
  have eq : a+r=j := Ordinal.add_sub_cancel_of_le aj.le
  have short : r < rho := (isNormal_add_right a).strictMono.lt_iff_lt.mp (by rwa [eq])
  let P : O → Prop := fun x => ∃ xe : x ≤ e, (g.fn ⟨x,xe⟩).val=x
  have start : P (D a) := ⟨ae.le,fix _ ae⟩
  have hop : ∀ (k : ℕ) {x y}, P x → x < y → y < D i → RoofIndexLevel k y →
      (∀ z, x < z → z < y → ¬ RoofIndexLevel k z) → P y := by
    intro k x y h xy yc mark min
    obtain ⟨xe,xf⟩ := h
    obtain ⟨ye,yf⟩ := next_level_fixed g cap xe xf xy yc mark min (k := k)
    exact ⟨ye.le,yf⟩
  have out : P (D (a+r)) := relative_index_run D_mono (enum_ordinary old (D_mono ji))
    (D_mono ji) hop al short (by rw [eq]) start
  obtain ⟨le,_⟩ := out
  rw [eq] at le
  exact not_lt_of_ge le ej

theorem force_limit_from_anchor {b i e : O} (be : G b < e) (it : i ≤ stop b) (lim : IsSuccLimit i)
    (old : ∀ z < D i, Correct z) (ec : e < D i)
    (g : Map Fact e (D i) true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=D i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) :
    e=D (center b) ∧ i=stop b := by
  by_cases first : i ≤ center b
  · obtain ⟨j,ji,ej⟩ := (D_normal.lt_iff_exists_lt lim).mp ec
    exact (overshoot (aligned_grid b) be ej ji (ji.trans_le first) old g cap fix).elim
  · have ci : center b < i := lt_of_not_ge first
    have sa : stop b=center b+rho := TransfiniteWaveInduction.D_succ b
    have ecenter : e=D (center b) := by
      rcases lt_trichotomy e (D (center b)) with lt|eq|gt
      · obtain ⟨j,jc,ej⟩ := (D_normal.lt_iff_exists_lt (center_lim b)).mp lt
        exact (overshoot (aligned_grid b) be ej (jc.trans ci) jc old g cap fix).elim
      · exact eq
      · obtain ⟨j,ji,ej⟩ := (D_normal.lt_iff_exists_lt lim).mp ec
        have short : j < center b+rho := sa ▸ ji.trans_le it
        exact (overshoot (aligned_center b) gt ej ji short old g cap fix).elim
    refine ⟨ecenter,?_⟩
    by_contra! ne
    have small : i < center b+rho := sa ▸ lt_of_le_of_ne it ne
    obtain ⟨k,fail⟩ := missing_level (aligned_center b) ci small
    subst e
    have sourceLim := indexed_limit old (D_mono ci).le (center_lim b)
    have source : RoofIndexLevel k (D (center b)) :=
      (level_on_index D_mono (enum_ordinary_limit old (D_mono ci).le (center_lim b)) le_rfl k).mpr
        (aligned_center b k)
    have dst : RoofIndexLevel k (D i) := by
      have pull := map_test g (boundaryLevel k)
        ⟨D (center b),(show D (center b) ≤ D (center b) from le_rfl)⟩
      have ep : g.fn ⟨D (center b),(show D (center b) ≤ D (center b) from le_rfl)⟩ =
          (⟨D i,(show D i ≤ D i from le_rfl)⟩ : Point (D i)) := Subtype.ext cap
      rw [ep] at pull
      exact (boundaryLevel_at_limit true le_rfl (indexed_limit old le_rfl lim) k).mp
        (pull.mpr ((boundaryLevel_at_limit true le_rfl sourceLim k).mpr source))
    exact fail ((level_on_index D_mono (enum_ordinary_limit old le_rfl lim) le_rfl k).mp dst)

theorem force_limit_in_band {b i e : O} (bs : b < rho)
    (bi : G b < D i) (it : i ≤ stop b) (lim : IsSuccLimit i)
    (old : ∀ z < D i, Correct z) (ec : e < D i)
    (g : Map Fact e (D i) true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=D i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) :
    e=D (center b) ∧ i=stop b :=
  force_limit_from_anchor (macro_protects old bi bs ec g cap) it lim old ec g cap fix

theorem index_eq_of_macro_range {j k c : O} (lo : G k < c) (hi : c ≤ G (k+1))
    (eq : c=G (j+1)) : j=k := by
  have jl : k < j+1 := G_mono.lt_iff_lt.mp (eq ▸ lo)
  have jt : j+1 ≤ k+1 := G_mono.le_iff_le.mp (eq ▸ hi)
  have e := le_antisymm jt (add_one_le_iff.mpr jl)
  rw [←succ_eq_add_one,←succ_eq_add_one] at e
  exact le_antisymm (succ_le_succ_iff.mp e.le) (succ_le_succ_iff.mp e.ge)

theorem old_ordinary {b : O} (old : ∀ z < G (b+1), Correct z)
    {z : O} (lo : G b < z) (hi : z < G (b+1)) : CorrectAt z := by
  intro xs l last
  rw [old z hi xs l last]
  constructor
  · rintro ⟨inc,len,step,a,head,⟨j,jz,ja⟩|⟨j,jz,ja⟩⟩
    · exact ⟨inc,len,step,j,jz,head.trans (congrArg some ja)⟩
    · have eq := index_eq_of_macro_range lo hi.le jz
      subst j
      exact ((ne_of_lt hi) jz).elim
  · rintro ⟨inc,len,step,j,jz,head⟩
    exact ⟨inc,len,step,H j,head,Or.inl ⟨j,jz,rfl⟩⟩

theorem inside_macro_from_anchor {c b : O} (lo : G b < c) (hi : c ≤ G (b+1))
    (old : ∀ z < c, Correct z)
    (protect : ∀ {e : O}, e<c → ∀ g : Map Fact e c true,
      (g.fn ⟨e,(show e≤e from le_rfl)⟩).val=c →
      (∀ x : Point e, x.val<e → (g.fn x).val=x.val) → G b<e) : Correct c := by
  have cp : 0 < c := zero_le.trans_lt lo
  rcases band_or_limit cp (show c ≤ D (stop b) from hi) with
    ⟨j,_,jl,jt⟩|⟨i,it,lim,eq⟩
  · exact ordinary_successor old jl jt
  · subst c
    intro xs l last
    constructor
    · intro f
      have len := terminal_of_older old last f
      obtain ⟨e,head,_,step,ec,g,cap,fix⟩ := terminal_cap_of_length len last f
      obtain ⟨eh,it⟩ := force_limit_from_anchor (protect ec g cap fix) it lim old ec g cap fix
      exact ⟨(fact_shape f).1.1,len,step,e,head,Or.inr ⟨b,congrArg D it,eh⟩⟩
    · rintro ⟨inc,len,step,a,head,⟨j,eq,ha⟩|⟨j,eq,ha⟩⟩
      · have ij : i=j+1 := D_mono.injective eq
        have q := lim.isSuccPrelimit.succ_lt (ij.symm ▸ lt_add_one j)
        rw [succ_eq_add_one,←ij] at q
        exact ((lt_irrefl _) q).elim
      · have jb := index_eq_of_macro_range lo hi eq
        subst j
        have it' : i=stop b := D_mono.injective eq
        subst i
        have dst : RelocatedLong.dst (D b)=G (b+1) :=
          congrArg D (stop_formula b).symm
        have s : RelocatedLong.src (D b) < G (b+1) := D_mono (center_before_stop b)
        have skipS (ys : List O) (last : ys.getLast?=some (RelocatedLong.src (D b))) :
            ¬ Fact ys 1 :=
          skip_one (fun z zc => old z (zc.trans s)) ys last
        have skipT (ys : List O) (last : ys.getLast?=some (RelocatedLong.dst (D b))) :
            ¬ Fact ys 1 := by
          rw [dst] at last
          exact skip_one old ys last
        exact RelocatedLong.relocated_fact
          (fun z lo hi => old_ordinary old lo (by rwa [←dst]))
          skipS skipT (head.trans (congrArg some ha)) (by rw [dst]; exact last) inc len step

theorem inside_macro {c b : O} (bs : b < rho) (lo : G b < c) (hi : c ≤ G (b+1))
    (old : ∀ z < c, Correct z) : Correct c :=
  inside_macro_from_anchor lo hi old (fun ec g cap _ => macro_protects old lo bs ec g cap)

theorem D_limit {i : O} (lim : IsSuccLimit i) : IsSuccLimit (D i) := by
  unfold D
  have two : (0:O) < 2 := by exact_mod_cast (show (0:ℕ) < 2 by decide)
  exact isSuccLimit_mul_right WaveGeometry.rho_pos (isSuccLimit_mul_right two lim)

theorem at_macro_limit {i : O} (ir : i ≤ rho) (lim : IsSuccLimit i)
    (old : ∀ z < G i, Correct z) : Correct (G i) := by
  intro xs l last
  constructor
  · intro f
    obtain ⟨_,_,_,e,_,_,ec,g,pins⟩ := (fact_iff_candidate last).mp f
    change Map Fact e (G i) (l != 1) at g
    obtain ⟨j,ji,ej⟩ := (G_normal.lt_iff_exists_lt lim).mp ec
    have jt := macro_protects old (G_mono ji) (ji.trans_le ir) ec g pins.cap
    exact ((not_lt_of_ge jt.le) ej).elim
  · rintro ⟨_,_,_,_,_,⟨j,eq,_⟩|⟨j,eq,_⟩⟩
    · have dj : D i=j+1 := D_mono.injective eq
      have dl := (D_limit lim).isSuccPrelimit.succ_lt (dj.symm ▸ lt_add_one j)
      rw [succ_eq_add_one,←dj] at dl
      exact ((lt_irrefl _) dl).elim
    · have ij : i=j+1 := G_mono.injective eq
      have dl := lim.isSuccPrelimit.succ_lt (ij.symm ▸ lt_add_one j)
      rw [succ_eq_add_one,←ij] at dl
      exact ((lt_irrefl _) dl).elim

theorem at_zero : Correct 0 := by
  intro xs l last
  constructor
  · intro f
    obtain ⟨_,_,_,e,_,_,lt,_,_⟩ := (fact_iff_candidate last).mp f
    exact (not_lt_of_ge (zero_le : 0 ≤ e) lt).elim
  · rintro ⟨_,_,_,_,_,⟨j,eq,_⟩|⟨j,eq,_⟩⟩
    · have h := D_mono (lt_add_one j)
      rw [←eq] at h
      exact (not_lt_of_ge (zero_le : 0 ≤ D j) h).elim
    · have h := G_mono (lt_add_one j)
      rw [←eq] at h
      exact (not_lt_of_ge (zero_le : 0 ≤ G j) h).elim

/-- Exact full native two-scale classification up to the limit of
all macro indices below ρ. No existence or terminality premise. -/
theorem exact_two_scale (c : O) (bound : c ≤ G rho) : Correct c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    by_cases cz : c=0
    · rw [cz]; exact at_zero
    · have old : ∀ z < c, Correct z := fun z zc => ih z zc (zc.le.trans bound)
      rcases IndexedRoofGrid.locate G_zero G_normal (lt_of_le_of_ne zero_le (Ne.symm cz)) bound with
        ⟨j,jr,lo,hi⟩ | ⟨i,ir,lim,eq⟩
      · exact inside_macro jr lo hi old
      · subst c
        exact at_macro_limit ir lim old

theorem scale_bound : G rho=ω^(((ω:O)+ω)+ω) := by
  have theta : D rho=rho*rho := by unfold D; rw [show 2*rho=rho from WaveGeometry.two_mul_rho]
  change D (D rho)=_
  rw [theta]
  change rho*(2*(rho*rho))=_
  rw [←mul_assoc (2:O) rho rho,show 2*rho=rho from WaveGeometry.two_mul_rho]
  simp only [rho,←opow_add,add_assoc]

/-- Nonterminal facts in the full diagram require a head beyond
the complete two-scale cut and then two more θ gaps. -/
theorem nonterminal_above_two_scale {c : O} {xs : List O} {l : ℕ}
    (f : Fact xs l) (last : xs.getLast?=some c) (wide : l+1 < xs.length) :
    ω^(((ω:O)+ω)+ω)+cutoff+cutoff < c := by
  have h := nonterminal_beyond_unique_cut (D:=G rho) f last wide
    (fun h => unique_of_correct (exact_two_scale _ h))
  simpa only [scale_bound,←TransfiniteWaveInduction.cutoff_formula] using h

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleExact

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleExact.exact_two_scale
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleExact.nonterminal_above_two_scale

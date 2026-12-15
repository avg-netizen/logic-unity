import LogicUnity.CrossRepo.ReflectionTransfiniteNames
import LogicUnity.CrossRepo.ReflectionWaveGeometry

/-! The exact initial canonical row fragment. The proof uses actual
masked views and not an independent model of the row formula. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteWaveInduction

open Ordinal Order WaveBoundary
open OrdinalSplitGame (ordinary_wave_checked)
open TransfiniteNames (reachable_of_index)

abbrev O := Ordinal.{0}

noncomputable abbrev rho : Ordinal.{0} := ω^(ω:Ordinal.{0})

noncomputable def D (j : O) : O := rho*(2*j)
noncomputable def H (j : O) : O := D j+rho

theorem D_zero : D 0=0 := by simp [D]

theorem D_succ (j : O) : D (j+1)=D j+rho+rho := by
  simp only [D,mul_add,mul_one]
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one,←add_assoc]

theorem D_normal : IsNormal D := by
  have two : (0:O)<2 := by exact_mod_cast (show (0:ℕ)<2 by decide)
  exact (isNormal_mul_right WaveGeometry.rho_pos).comp (isNormal_mul_right two)

theorem D_mono : StrictMono D := D_normal.strictMono

theorem H_gt_D (j : O) : D j < H j := lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem H_lt_next (j : O) : H j < D (j+1) := by
  rw [D_succ]
  exact lt_add_of_pos_right _ WaveGeometry.rho_pos

def Formula (c : O) (xs : List O) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
    ∃ j : O, c=D (j+1) ∧ xs.head?=some (H j)

def CorrectAt (c : O) : Prop :=
  ∀ xs l, xs.getLast?=some c → (Fact xs l ↔ Formula c xs l)

private theorem unique_of_correct {c : O} (h : CorrectAt c)
    {x y u v : O} (a : Fact [x,y,c] 2) (b : Fact [u,v,c] 2) : x=u := by
  obtain ⟨_,_,_,i,hi,ex⟩ := (h _ _ rfl).mp a
  obtain ⟨_,_,_,j,hj,eu⟩ := (h _ _ rfl).mp b
  have e : i+1=j+1 := D_mono.injective (hi.symm.trans hj)
  have e' : i=j := by
    apply le_antisymm
    · exact (succ_le_succ_iff.mp (by simpa only [succ_eq_add_one] using e.le))
    · exact (succ_le_succ_iff.mp (by simpa only [succ_eq_add_one] using e.ge))
  subst j
  exact Option.some.inj (ex.trans eu.symm)

private theorem roof_in_band {c n : O} (top : c≤D (n+1))
    (older : ∀ z<c, CorrectAt z) {z : O} (zc : z<c) (h : Roof z) : z≤D n := by
  obtain ⟨x,y,f⟩ := h
  obtain ⟨_,_,_,i,eq,_⟩ := (older z zc _ _ rfl).mp f
  have t : D (i+1)<D (n+1) := eq ▸ zc.trans_le top
  exact eq.symm ▸ D_mono.monotone (by
    have q := D_mono.lt_iff_lt.mp t
    exact lt_add_one_iff.mp q)

private theorem actual_roof_before {c j : O} (jc : D (j+1)<c) (older : ∀ z<c, CorrectAt z) :
    Roof (D (j+1)) := by
  let a := H j
  let b := a+1
  have ab : a<b := lt_add_one _
  have bc : b<D (j+1) := by
    rw [D_succ]
    apply (isNormal_add_right _).strictMono
    exact one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  exact ⟨a,b,(older _ jc _ _ rfl).mpr ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,j,rfl,rfl⟩⟩

private theorem closed_before {c n : O} (nc : D n<c) (older : ∀ z<c, CorrectAt z) :
    ClosedRoof (D n) := by
  rcases eq_or_ne n 0 with rfl|nz
  · rw [D_zero]
    exact Or.inr (fun q h => (not_lt_of_ge (zero_le : 0≤q) h).elim)
  · rcases mem_range_succ_or_isSuccPrelimit n with ⟨j,eq⟩ | lim
    · rw [succ_eq_add_one] at eq
      subst n
      exact .inl (actual_roof_before nc older)
    · right
      intro q qn
      have L : IsSuccLimit n := isSuccLimit_iff.mpr ⟨nz,lim⟩
      obtain ⟨j,jn,qj⟩ := (D_normal.lt_iff_exists_lt L).mp qn
      have sj : j+1<n := by rw [←succ_eq_add_one]; exact lim.succ_lt jn
      have t := D_mono sj
      exact ⟨D (j+1),qj.trans (D_mono (lt_add_one j)),t,actual_roof_before (t.trans nc) older⟩

private theorem greatest_boundary_in_band {c n : O}
    (dc : D n<c) (top : c≤D (n+1)) (older : ∀ z<c, CorrectAt z) :
    ClosedRoof (D n) ∧ ∀ q, D n<q → q≤c → ¬((q<c ∧ Roof q) ∨ LimitRoof q) := by
  refine ⟨closed_before dc older,?_⟩
  intro q dq qc h
  rcases h with ⟨lt,roof⟩|lim
  · exact (not_lt_of_ge (roof_in_band top older lt roof)) dq
  · obtain ⟨y,dy,yq,yr⟩ := lim (D n) dq
    exact (not_lt_of_ge (roof_in_band top older (yq.trans_le qc) yr)) dy

private theorem terminal_witness {a c : O} {xs : List O} {l : ℕ}
    (f : Fact xs l) (head : xs.head?=some a) (last : xs.getLast?=some c)
    (len : xs.length=l+1) :
    2≤l ∧ ∃ g : Map Fact a c true,
      (g.fn ⟨a,(show a≤a from le_rfl)⟩).val=c ∧
      ∀ x : Point a, x.val<a → (g.fn x).val=x.val := by
  have low := (fact_iff_candidate last).mp f
  have l2 : 2≤l := by have h := low.2.1; omega
  have high : (l != 1)=true := bne_iff_ne.mpr (by omega)
  rw [high] at low
  obtain ⟨_,_,a',e,h',src,_,g,pins⟩ := low
  have aa : a'=a := Option.some.inj (h'.symm.trans head)
  subst a'
  have index : xs.length-1-l=0 := by omega
  rw [index,←List.head?_eq_getElem?,head] at src
  have ea : a=e := Option.some.inj src
  subst e
  exact ⟨l2,g,pins.cap,pins.fixed⟩

/-- Complete induction step in an open finite wave band. The
source closure is not a new assumption: older exactness gives
unique earlier heads, ruling out every nonterminal candidate. -/
theorem correct_inside_band {c n : O} (dc : D n<c) (top : c≤D (n+1))
    (older : ∀ z<c, CorrectAt z) : CorrectAt c := by
  have uq : ∀ {z x y u v : O}, z<c → Fact [x,y,z] 2 → Fact [u,v,z] 2 → x=u :=
    fun zc => unique_of_correct (older _ zc)
  have allTerminal : ∀ {xs : List O} {l : ℕ}, Fact xs l → xs.getLast?=some c →
      xs.length=l+1 := fun f last => not_nonterminal_of_unique_earlier_heads f last uq
  obtain ⟨bd,maximum⟩ := greatest_boundary_in_band dc top older
  intro xs l last
  constructor
  · intro f
    have len := allTerminal f last
    have inc := (fact_shape f).1.1
    obtain ⟨a,head⟩ : ∃ a, xs.head?=some a := by
      cases xs with
      | nil => simp at len
      | cons a xs => exact ⟨a,rfl⟩
    obtain ⟨l2,g,cap,fix⟩ := terminal_witness f head last len
    have forward : D n<a := last_boundary_fixed g cap fix dc bd maximum
    have lim : c≤D n+rho+rho := by simpa only [D_succ] using top
    obtain ⟨ae,ce,_,_⟩ := terminal_after_boundary f head last forward lim
    exact ⟨inc,len,l2,n,ce.trans (D_succ n).symm,head.trans (congrArg some ae)⟩
  · rintro ⟨inc,len,l2,j,e,head⟩
    have jn : j=n := by
      have ju : D (j+1)≤D (n+1) := e ▸ top
      have jl : D n<D (j+1) := e ▸ dc
      have h1 := D_mono.le_iff_le.mp ju
      have h2 := D_mono.lt_iff_lt.mp jl
      rw [←succ_eq_add_one,←succ_eq_add_one,succ_le_succ_iff] at h1
      rw [←succ_eq_add_one,lt_succ_iff] at h2
      exact le_antisymm h1 h2
    subst j
    have last' : xs.getLast?=some (D n+rho+rho) := by rw [←D_succ,←e]; exact last
    apply ordinary_wave_checked head last' inc len l2
    · intro ys k z hf hl hlt
      obtain ⟨_,_,_,i,eq,_⟩ := (older z (by rwa [e,D_succ]) _ _ hl).mp hf
      have bz : D (i+1)<D (n+1) := by rw [←eq,D_succ]; exact hlt
      exact eq.symm ▸ D_mono.monotone (by have q := D_mono.lt_iff_lt.mp bz; exact lt_add_one_iff.mp q)
    · intro ys hf hl
      have r : ys.getLast?=some c := by simpa only [e,D_succ] using hl
      have a := allTerminal hf r
      have b := ((fact_iff_candidate r).mp hf).2.1
      omega


/-- Every positive cap lies in a successor band or is itself a
nonzero limit boundary, as long as it is bounded by the grid. -/
theorem band_or_limit {c a : O} (pc : 0<c) (hc : c≤D a) :
    (∃ j<a, D j<c ∧ c≤D (j+1)) ∨
      (∃ j≤a, IsSuccLimit j ∧ c=D j) := by
  let S : Set O := {j | j≤a ∧ c≤D j}
  obtain ⟨i,⟨ia,ci⟩,minimal⟩ := (wellFounded_lt (α:=O)).has_min S ⟨a,le_rfl,hc⟩
  have iz : i≠0 := by
    intro e
    rw [e,D_zero] at ci
    exact (not_lt_of_ge ci) pc
  rcases mem_range_succ_or_isSuccPrelimit i with ⟨j,eq⟩ | pre
  · rw [succ_eq_add_one] at eq
    subst i
    have ja : j<a := (lt_add_one j).trans_le ia
    have dc : D j<c := by
      by_contra! q
      exact minimal j ⟨ja.le,q⟩ (lt_add_one j)
    exact .inl ⟨j,ja,dc,ci⟩
  · have lim : IsSuccLimit i := isSuccLimit_iff.mpr ⟨iz,pre⟩
    have eq : c=D i := by
      apply le_antisymm ci
      by_contra! lt
      obtain ⟨j,ji,cj⟩ := (D_normal.lt_iff_exists_lt lim).mp lt
      exact minimal j ⟨ji.le.trans ia,cj.le⟩ ji
    exact .inr ⟨i,ia,lim,eq⟩

/-- On any known initial interval the closed boundary predicate
is exactly the continuous ordinal boundary enumeration. -/
theorem boundary_enum {c n : O} (nc : D n<c) (older : ∀ z<c, CorrectAt z) :
    ∀ z≤D n, ClosedRoof z ↔ ∃ j≤n, D j=z := by
  intro z zn
  constructor
  · intro closed
    rcases eq_or_ne z 0 with rfl|nz
    · exact ⟨0,zero_le,D_zero⟩
    · rcases band_or_limit (lt_of_le_of_ne zero_le (Ne.symm nz)) zn with ⟨j,jn,dj,top⟩|⟨j,jn,_,eq⟩
      · by_cases ztop : z=D (j+1)
        · exact ⟨j+1,add_one_le_iff.mpr jn,ztop.symm⟩
        · have tz : z<D (j+1) := lt_of_le_of_ne top ztop
          have gap : ∀ y, D j<y → y≤z → ¬Roof y := by
            intro y dy yz roof
            have use : D (j+1)<c := (D_mono.monotone (add_one_le_iff.mpr jn)).trans_lt nc
            exact (not_lt_of_ge (roof_in_band (c:=D (j+1)) le_rfl
              (fun a h => older a (h.trans use)) (yz.trans_lt tz) roof)) dy
          rcases closed with roof|limit
          · exact (gap z dj le_rfl roof).elim
          · obtain ⟨y,dy,yz,h⟩ := limit (D j) dj
            exact (gap y dy yz.le h).elim
      · exact ⟨j,jn,eq.symm⟩
  · rintro ⟨j,_,rfl⟩
    exact closed_before (zn.trans_lt nc) older

theorem no_fact_at_limit_boundary {i : O} (ir : i≤rho) (lim : IsSuccLimit i)
    (older : ∀ z<D i, CorrectAt z) {xs : List O} {l : ℕ} (last : xs.getLast?=some (D i)) :
    ¬ Fact xs l := by
  intro f
  obtain ⟨_,_,_,e,_,_,lt,g,pins⟩ := (fact_iff_candidate last).mp f
  change Map Fact e (D i) (l != 1) at g
  obtain ⟨j,ji,ej⟩ := (D_normal.lt_iff_exists_lt lim).mp lt
  have jc := D_mono ji
  have reachable := reachable_of_index D_zero D_mono (boundary_enum jc older) jc le_rfl (ji.trans_le ir)
  obtain ⟨bound,_⟩ := reachable_fixed g pins.cap reachable
  exact (not_lt_of_ge bound) ej

noncomputable def cutoff : O := D rho

theorem cutoff_formula : cutoff=ω^((ω:O)+ω) := by
  change WaveGeometry.ρ*(2*WaveGeometry.ρ)=_
  rw [WaveGeometry.two_mul_rho,opow_add]
  rfl

/-- Kernel-checked transfinite classification, including the
limit boundary at omega^(omega+omega). -/
theorem exact_transfinite_waves (c : O) : c≤cutoff → CorrectAt c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    intro hc
    have older : ∀ z<c, CorrectAt z := fun z zc => ih z zc (zc.le.trans hc)
    rcases eq_or_ne c 0 with rfl|nz
    · intro xs l last
      constructor
      · intro f
        obtain ⟨_,_,_,e,_,_,lt,_⟩ := (fact_iff_candidate last).mp f
        exact (not_lt_of_ge (zero_le : 0≤e) lt).elim
      · rintro ⟨_,_,_,j,e,_⟩
        have q := D_mono (lt_add_one j)
        rw [←e] at q
        exact (not_lt_of_ge (zero_le : 0≤D j) q).elim
    · rcases band_or_limit (lt_of_le_of_ne zero_le (Ne.symm nz)) hc with
        ⟨j,_,low,top⟩ | ⟨i,ir,lim,eq⟩
      · exact correct_inside_band low top older
      · subst c
        intro xs l last
        constructor
        · exact fun f => (no_fact_at_limit_boundary ir lim older last f).elim
        · rintro ⟨_,_,_,j,e,_⟩
          have e' : i=j+1 := D_mono.injective e
          have ht : j < i := e'.symm ▸ lt_add_one j
          have h' := lim.isSuccPrelimit.succ_lt ht
          rw [succ_eq_add_one,←e'] at h'
          exact ((lt_irrefl _) h').elim


/-- The exact transfinite fragment gives a strictly stronger
unconditional lower bound on the first nonterminal roof, including
step one. This is a theorem about the full canonical diagram. -/
theorem nonterminal_after_three_blocks {c : O} {xs : List O} {l : ℕ}
    (fact : Fact xs l) (last : xs.getLast?=some c) (wide : l+1<xs.length) :
    cutoff+cutoff+cutoff<c := by
  have h := nonterminal_beyond_unique_cut (D:=cutoff) fact last wide
    (fun za => unique_of_correct (exact_transfinite_waves _ za))
  simpa only [cutoff_formula] using h

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteWaveInduction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteWaveInduction.boundary_enum
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteWaveInduction.exact_transfinite_waves

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TransfiniteWaveInduction.nonterminal_after_three_blocks

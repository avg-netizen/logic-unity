import LogicUnity.CrossRepo.ReflectionOrdinalSplitGame
import LogicUnity.CrossRepo.ReflectionWaveGeometry

/-! The exact initial canonical row fragment. The proof uses actual
masked views and not an independent model of the row formula. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalWaveInduction

open Ordinal Order WaveBoundary OrdinalSplitGame

noncomputable abbrev rho : Ordinal.{0} := ω^(ω:Ordinal.{0})

noncomputable def D (j : ℕ) : O := rho*(2*(j:O))
noncomputable def H (j : ℕ) : O := D j+rho

theorem D_zero : D 0=0 := by simp [D]

theorem D_succ (j : ℕ) : D (j+1)=D j+rho+rho := by
  simp only [D,Nat.cast_succ,mul_add,mul_one]
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one,←add_assoc]

theorem D_mono : StrictMono D := by
  intro i j h
  have two : (0:O)<2 := by exact_mod_cast (show (0:ℕ)<2 by decide)
  exact (isNormal_mul_right WaveGeometry.rho_pos).strictMono
    ((isNormal_mul_right two).strictMono (Nat.cast_lt.mpr h))

theorem H_gt_D (j : ℕ) : D j < H j := lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem H_lt_next (j : ℕ) : H j < D (j+1) := by
  rw [D_succ]
  exact lt_add_of_pos_right _ WaveGeometry.rho_pos

def Formula (c : O) (xs : List O) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
    ∃ j : ℕ, c=D (j+1) ∧ xs.head?=some (H j)

def CorrectAt (c : O) : Prop :=
  ∀ xs l, xs.getLast?=some c → (Fact xs l ↔ Formula c xs l)

private theorem unique_of_correct {c : O} (h : CorrectAt c)
    {x y u v : O} (a : Fact [x,y,c] 2) (b : Fact [u,v,c] 2) : x=u := by
  obtain ⟨_,_,_,i,hi,ex⟩ := (h _ _ rfl).mp a
  obtain ⟨_,_,_,j,hj,eu⟩ := (h _ _ rfl).mp b
  have e : i+1=j+1 := D_mono.injective (hi.symm.trans hj)
  have e' : i=j := by omega
  subst j
  exact Option.some.inj (ex.trans eu.symm)

private theorem roof_in_band {c : O} {n : ℕ} (top : c≤D (n+1))
    (older : ∀ z<c, CorrectAt z) {z : O} (zc : z<c) (h : Roof z) : z≤D n := by
  obtain ⟨x,y,f⟩ := h
  obtain ⟨_,_,_,i,eq,_⟩ := (older z zc _ _ rfl).mp f
  have t : D (i+1)<D (n+1) := eq ▸ zc.trans_le top
  exact eq.symm ▸ D_mono.monotone (by have h := D_mono.lt_iff_lt.mp t; omega)

private theorem greatest_boundary_in_band {c : O} {n : ℕ}
    (dc : D n<c) (top : c≤D (n+1)) (older : ∀ z<c, CorrectAt z) :
    ClosedRoof (D n) ∧ ∀ q, D n<q → q≤c → ¬((q<c ∧ Roof q) ∨ LimitRoof q) := by
  constructor
  · cases n with
    | zero =>
      rw [D_zero]
      exact Or.inr (fun q h => (not_lt_of_ge (zero_le : 0≤q) h).elim)
    | succ n =>
      left
      let a := H n
      let b := a+1
      have ab : a<b := lt_add_one _
      have bc : b<D (n+1) := by
        rw [D_succ]
        apply (isNormal_add_right _).strictMono
        exact one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
      refine ⟨a,b,(older _ dc _ _ rfl).mpr ?_⟩
      exact ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,n,rfl,rfl⟩
  · intro q dq qc h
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
theorem correct_inside_band {c : O} {n : ℕ} (dc : D n<c) (top : c≤D (n+1))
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
      omega
    subst j
    have last' : xs.getLast?=some (D n+rho+rho) := by rw [←D_succ,←e]; exact last
    apply ordinary_wave_checked head last' inc len l2
    · intro ys k z hf hl hlt
      obtain ⟨_,_,_,i,eq,_⟩ := (older z (by rwa [e,D_succ]) _ _ hl).mp hf
      have bz : D (i+1)<D (n+1) := by rw [←eq,D_succ]; exact hlt
      exact eq.symm ▸ D_mono.monotone (by have := D_mono.lt_iff_lt.mp bz; omega)
    · intro ys hf hl
      have r : ys.getLast?=some c := by simpa only [e,D_succ] using hl
      have a := allTerminal hf r
      have b := ((fact_iff_candidate r).mp hf).2.1
      omega


noncomputable def cut : O := rho*ω

theorem D_lt_cut (n : ℕ) : D n<cut := by
  apply (isNormal_mul_right WaveGeometry.rho_pos).strictMono
  exact isPrincipal_mul_omega0 (natCast_lt_omega0 2) (natCast_lt_omega0 n)

theorem D_cofinal {x : O} (hx : x<cut) : ∃ n, x<D n := by
  have pos := WaveGeometry.rho_pos
  have hdiv : x/rho<ω := (lt_mul_iff_div_lt pos.ne').mp hx
  obtain ⟨n,h⟩ := lt_omega0.mp hdiv
  have p : x<rho*(Order.succ (x/rho)) := (div_le pos.ne').mp le_rfl
  rw [h,succ_eq_add_one] at p
  refine ⟨n+1,p.trans_le ?_⟩
  change rho*((n:O)+1) ≤ rho*(2*((n+1:ℕ):O))
  apply (isNormal_mul_right pos).strictMono.monotone
  exact_mod_cast (show n+1≤2*(n+1) by omega)

private theorem band {c : O} (pc : 0<c) (hc : c<cut) :
    ∃ n, D n<c ∧ c≤D (n+1) := by
  classical
  obtain ⟨n,hn⟩ := D_cofinal hc
  have ex : ∃ n, c≤D n := ⟨n,hn.le⟩
  let k := Nat.find ex
  have hk : c≤D k := Nat.find_spec ex
  have hp : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    rw [eq,D_zero] at hk
    exact (not_lt_of_ge hk) pc
  have ht := Nat.find_min ex (show k-1<k by omega)
  refine ⟨k-1,lt_of_not_ge ht,?_⟩
  rwa [show k-1+1=k by omega]

theorem correct_below_cut (c : O) : c<cut → CorrectAt c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    intro hc
    by_cases hz : c=0
    · subst c
      intro xs l last
      constructor
      · intro f
        obtain ⟨_,_,_,e,_,_,lt,_⟩ := (fact_iff_candidate last).mp f
        exact (not_lt_of_ge (zero_le : 0≤e) lt).elim
      · rintro ⟨_,_,_,j,e,_⟩
        have p := (H_gt_D j).trans (H_lt_next j)
        rw [←e] at p
        exact (not_lt_of_ge (zero_le : 0≤D j) p).elim
    · obtain ⟨j,hj,hi⟩ := band (lt_of_le_of_ne zero_le (Ne.symm hz)) hc
      exact correct_inside_band hj hi (fun z zc => ih z zc (zc.trans hc))

private theorem actual_roof (n : ℕ) : Roof (D (n+1)) := by
  let a := H n
  let b := a+1
  have ab : a<b := lt_add_one _
  have bc : b<D (n+1) := by
    rw [D_succ]
    apply (isNormal_add_right _).strictMono
    exact one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  exact ⟨a,b,(correct_below_cut _ (D_lt_cut _) _ _ rfl).mpr
    ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,n,rfl,rfl⟩⟩

private theorem no_between_roof {i : ℕ} {z : O} (l : D i<z) (r : z<D (i+1)) :
    ¬ Roof z := by
  intro roof
  obtain ⟨x,y,f⟩ := roof
  obtain ⟨_,_,_,k,e,_⟩ := (correct_below_cut z (r.trans (D_lt_cut _)) _ _ rfl).mp f
  have t : D (k+1)<D (i+1) := by simpa [←e] using r
  have b : D (k+1)≤D i := D_mono.monotone (by have := D_mono.lt_iff_lt.mp t; omega)
  exact (not_lt_of_ge (e.symm ▸ b)) l

theorem D_reachable (n : ℕ) : Reachable cut (D n) := by
  induction n with
  | zero => rw [D_zero]; exact .zero
  | succ n ih =>
    apply Reachable.next 0 ih (D_mono (Nat.lt_succ_self n)) (D_lt_cut _)
    · exact Or.inl (actual_roof n)
    · intro z lo hi h
      rcases h with roof|lim
      · exact no_between_roof lo hi roof
      · obtain ⟨a,la,az,roof⟩ := lim (D n) lo
        exact no_between_roof la (az.trans hi) roof

theorem no_fact_at_cut {xs : List O} {l : ℕ} (last : xs.getLast?=some cut) :
    ¬ Fact xs l := by
  intro fact
  obtain ⟨_,_,_,e,_,_,lt,f,pins⟩ := (fact_iff_candidate last).mp fact
  change Map Fact e cut (l != 1) at f
  obtain ⟨n,hn⟩ := D_cofinal lt
  obtain ⟨bound,_⟩ := reachable_fixed f pins.cap (D_reachable n)
  exact (not_lt_of_ge bound) hn

theorem exact_first_waves (c : O) (hc : c≤cut) : CorrectAt c := by
  rcases lt_or_eq_of_le hc with lt|rfl
  · exact correct_below_cut c lt
  · intro xs l last
    constructor
    · exact fun hf => (no_fact_at_cut last hf).elim
    · rintro ⟨_,_,_,j,eq,_⟩
      exact ((ne_of_lt (D_lt_cut (j+1))) eq.symm).elim

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalWaveInduction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalWaveInduction.correct_inside_band

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CanonicalWaveInduction.exact_first_waves

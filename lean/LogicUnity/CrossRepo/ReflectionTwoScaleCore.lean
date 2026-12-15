import LogicUnity.CrossRepo.ReflectionSecondLong
import LogicUnity.CrossRepo.ReflectionIndexedRoofGrid

/-! Geometry and definable boundary grids for the full two-scale
induction. The grid lemmas concern the already verified older roofs. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCore

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary
open TransfiniteWaveInduction (rho D H D_mono D_normal D_zero D_succ H_lt_next cutoff)
open FirstLongWave (cutoff_pos)
open FirstLongExact (terminal_cap_of_length)
open PostLongBand (band_of_protected_roofs_terminal)
open SecondLong (multiple_aligned)
open TransfiniteNames
open OrdinalSplitGame (unit)

abbrev O := Ordinal.{0}
noncomputable def G (j : O) : O := D (D j)
noncomputable def center (j : O) : O := D j+rho
noncomputable def stop (j : O) : O := D (j+1)

theorem G_zero : G 0=0 := by simp [G,D_zero]
theorem G_normal : IsNormal G := D_normal.comp D_normal
theorem G_mono : StrictMono G := G_normal.strictMono

theorem stop_formula (j : O) : stop j=D j+rho*2 := by
  rw [stop,D_succ,show (2:O)=1+1 by norm_num,mul_add,mul_one,add_assoc]

theorem center_lim (j : O) : IsSuccLimit (center j) := isSuccLimit_add _ WaveGeometry.rho_limit
theorem stop_lim (j : O) : IsSuccLimit (stop j) := by rw [stop_formula]; exact isSuccLimit_add _ WaveGeometry.rho_mul_two_limit

theorem center_before_stop (j : O) : center j < stop j := by
  rw [center,stop,D_succ]
  exact lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem aligned_grid (j : O) (k : ℕ) : unit k∣D j := multiple_aligned (2*j) k
theorem aligned_center (j : O) (k : ℕ) : unit k∣center j := by
  change unit k∣rho*(2*j)+rho
  rw [←show rho*(2*j+1)=rho*(2*j)+rho from (by rw [mul_add,mul_one])]
  exact multiple_aligned _ k

def Ends (a c : O) : Prop :=
  (∃ j : O, c=D (j+1) ∧ a=H j) ∨
  (∃ j : O, c=G (j+1) ∧ a=D (center j))

def Layout (c : O) (xs : List O) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2 ≤ l ∧ ∃ a, xs.head?=some a ∧ Ends a c

def Correct (c : O) : Prop :=
  ∀ xs l, xs.getLast?=some c → (Fact xs l ↔ Layout c xs l)

theorem ordinary_not_long (j k : O) : D (j+1)≠G (k+1) := by
  intro eq
  have e : j+1=stop k := D_mono.injective eq
  have h : j < stop k := e ▸ lt_add_one j
  have q := (stop_lim k).isSuccPrelimit.succ_lt h
  rw [succ_eq_add_one,e] at q
  exact (lt_irrefl _) q

theorem ends_unique {a b c : O} (ha : Ends a c) (hb : Ends b c) : a=b := by
  rcases ha with ⟨j,jc,ja⟩|⟨j,jc,ja⟩ <;>
    rcases hb with ⟨k,kc,kb⟩|⟨k,kc,kb⟩
  · have e : j+1=k+1 := D_mono.injective (jc.symm.trans kc)
    rw [←succ_eq_add_one,←succ_eq_add_one] at e
    have eq : j=k := le_antisymm (succ_le_succ_iff.mp e.le) (succ_le_succ_iff.mp e.ge)
    exact ja.trans ((congrArg H eq).trans kb.symm)
  · exact ((ordinary_not_long j k) (jc.symm.trans kc)).elim
  · exact ((ordinary_not_long k j) (kc.symm.trans jc)).elim
  · have e : j+1=k+1 := G_mono.injective (jc.symm.trans kc)
    rw [←succ_eq_add_one,←succ_eq_add_one] at e
    have eq : j=k := le_antisymm (succ_le_succ_iff.mp e.le) (succ_le_succ_iff.mp e.ge)
    exact ja.trans ((congrArg (D ∘ center) eq).trans kb.symm)

theorem unique_of_correct {c x y u v : O} (old : Correct c)
    (f : Fact [x,y,c] 2) (g : Fact [u,v,c] 2) : x=u := by
  obtain ⟨_,_,_,a,head,ha⟩ := (old _ _ rfl).mp f
  obtain ⟨_,_,_,b,head',hb⟩ := (old _ _ rfl).mp g
  exact (Option.some.inj head).trans ((ends_unique ha hb).trans (Option.some.inj head').symm)

theorem terminal_of_older {c : O} (old : ∀ z < c, Correct z)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) (f : Fact xs l) : xs.length=l+1 :=
  not_nonterminal_of_unique_earlier_heads f last (fun zc => unique_of_correct (old _ zc))

theorem skip_one {c : O} (old : ∀ z < c, Correct z) (xs : List O)
    (last : xs.getLast?=some c) : ¬ Fact xs 1 := by
  intro f
  obtain ⟨_,_,_,step,_,_,_,_⟩ := terminal_cap_of_length (terminal_of_older old last f) last f
  omega

theorem roof_on_grid {c z : O} (old : ∀ b < c, Correct b) (zc : z < c)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some z) (f : Fact xs l) :
    ∃ j, D j=z := by
  obtain ⟨_,_,_,_,_,h⟩ := (old z zc xs l last).mp f
  rcases h with ⟨j,e,_⟩|⟨j,e,_⟩
  · exact ⟨j+1,e.symm⟩
  · exact ⟨D (j+1),e.symm⟩

theorem next_point_gap (j : O) : D j+1 < D (j+1) := by
  have h : (1:O) < rho := one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  rw [D_succ]
  exact ((isNormal_add_right (D j)).strictMono h).trans
    (lt_add_of_pos_right _ WaveGeometry.rho_pos)

theorem ordinary_roof {c j : O} (old : ∀ b < c, Correct b) (jc : D (j+1) < c) :
    Roof (D (j+1)) := by
  have ab : H j < H j+1 := lt_add_one _
  have bc : H j+1 < D (j+1) := by
    rw [D_succ]
    exact (isNormal_add_right _).strictMono
      (one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0))
  exact ⟨H j,H j+1,(old _ jc _ _ rfl).mpr
    ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,H j,rfl,Or.inl ⟨j,rfl,rfl⟩⟩⟩

theorem long_roof {c j : O} (old : ∀ b < c, Correct b) (jc : G (j+1) < c) :
    Roof (G (j+1)) := by
  let a := D (center j)
  have ab : a < a+1 := lt_add_one _
  have bc : a+1 < G (j+1) := by
    have p : center j+1 < stop j := by
      rw [stop,D_succ,center]
      exact (isNormal_add_right _).strictMono
        (one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0))
    exact (next_point_gap (center j)).trans (D_mono p)
  exact ⟨a,a+1,(old _ jc _ _ rfl).mpr
    ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,a,rfl,Or.inr ⟨j,rfl,rfl⟩⟩⟩

theorem indexed_limit {c i : O} (old : ∀ b < c, Correct b) (ic : D i ≤ c)
    (lim : IsSuccLimit i) : LimitRoof (D i) :=
  IndexedRoofGrid.cofinal_at_limit D_normal lim (fun _ h => ordinary_roof old (h.trans_le ic))

theorem enum_ordinary {c i : O} (old : ∀ b < c, Correct b) (ic : D i < c) :
    ∀ z ≤ D i, ClosedRoof z ↔ ∃ k ≤ i, D k=z :=
  IndexedRoofGrid.enum D_zero D_normal ic (P:=Roof) (fun _ => ordinary_roof old)
    (fun z zc ⟨x,y,h⟩ => roof_on_grid old zc (xs:=[x,y,z]) rfl h)

theorem enum_ordinary_limit {c i : O} (old : ∀ b < c, Correct b) (ic : D i ≤ c)
    (lim : IsSuccLimit i) : ∀ z ≤ D i, ClosedRoof z ↔ ∃ k ≤ i, D k=z :=
  IndexedRoofGrid.enum_at_limit D_zero D_normal lim (P:=Roof)
    (fun _ h => ordinary_roof old (h.trans_le ic))
    (fun z zc ⟨x,y,h⟩ => roof_on_grid old (zc.trans_le ic) (xs:=[x,y,z]) rfl h)

theorem macro_iff_long {c z : O} (old : ∀ b < c, Correct b) (zc : z < c) :
    MacroRoof z ↔ ∃ j, G (j+1)=z := by
  constructor
  · rintro ⟨⟨x,y,f⟩,cof⟩
    obtain ⟨_,_,_,a,_,h⟩ := (old _ zc _ _ rfl).mp f
    rcases h with ⟨j,eq,_⟩|⟨j,eq,_⟩
    · obtain ⟨q,jq,qz,⟨u,v,g⟩⟩ := cof (D j) (eq.symm ▸ D_mono (lt_add_one j))
      obtain ⟨k,kq⟩ := roof_on_grid old (qz.trans zc) (xs:=[u,v,q]) rfl g
      have below : k < j+1 := D_mono.lt_iff_lt.mp (kq ▸ eq ▸ qz)
      have hi : q ≤ D j := kq ▸ D_mono.monotone (lt_add_one_iff.mp below)
      exact ((not_lt_of_ge hi) jq).elim
    · exact ⟨j,eq.symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨long_roof old zc,indexed_limit old zc.le (stop_lim j)⟩

theorem enum_macro {c i : O} (old : ∀ b < c, Correct b) (ic : G i < c) :
    ∀ z ≤ G i, MacroClosed z ↔ ∃ k ≤ i, G k=z :=
  IndexedRoofGrid.enum G_zero G_normal ic (P:=MacroRoof)
    (fun j h => (macro_iff_long old h).mpr ⟨j,rfl⟩)
    (fun z h m => by obtain ⟨j,e⟩ := (macro_iff_long old h).mp m; exact ⟨j+1,e⟩)

theorem macro_protects {c e k : O} {high : Bool} (old : ∀ z < c, Correct z)
    (kc : G k < c) (ks : k < rho) (ec : e < c)
    (g : Map Fact e c high) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c) :
    G k < e := by
  have name := macro_reachable_of_index G_zero G_mono (enum_macro old kc) kc le_rfl ks
  obtain ⟨le,fix⟩ := macro_reachable_fixed g cap name
  rcases lt_or_eq_of_le le with lt|eq
  · exact lt
  · subst e
    exact ((ne_of_lt ec) (fix.symm.trans cap)).elim

theorem ordinary_successor {c n : O} (old : ∀ z < c, Correct z)
    (lo : D n < c) (hi : c ≤ D (n+1)) : Correct c := by
  intro xs l last
  have older (ys : List O) (k : ℕ) (z : O) (f : Fact ys k)
      (last : ys.getLast?=some z) (zc : z < c) : z ≤ D n := by
    obtain ⟨j,eq⟩ := roof_on_grid old zc last f
    have p : j < n+1 := D_mono.lt_iff_lt.mp (eq ▸ zc.trans_le hi)
    exact eq ▸ D_mono.monotone (lt_add_one_iff.mp p)
  have grid : ClosedRoof (D n) := (enum_ordinary old lo _ le_rfl).mpr ⟨n,le_rfl,rfl⟩
  have step := band_of_protected_roofs_terminal lo grid (D_succ n ▸ hi)
    (fun _ _ last f => terminal_of_older old last f) older (l:=l) last
  rw [step,←D_succ]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨eq,head⟩
    exact ⟨H n,head,Or.inl ⟨n,eq,rfl⟩⟩
  · rintro ⟨a,head,⟨j,jc,ja⟩|⟨j,jc,ja⟩⟩
    · have jl : n < j+1 := D_mono.lt_iff_lt.mp (jc ▸ lo)
      have jt : j+1 ≤ n+1 := D_mono.le_iff_le.mp (jc ▸ hi)
      have e := le_antisymm jt (add_one_le_iff.mpr jl)
      rw [←succ_eq_add_one,←succ_eq_add_one] at e
      have jn : j=n := le_antisymm (succ_le_succ_iff.mp e.le) (succ_le_succ_iff.mp e.ge)
      subst j
      exact ⟨jc,head.trans (congrArg some ja)⟩
    · change c=D (stop j) at jc
      have g : D n < D (stop j) := jc ▸ lo
      have h : D (stop j) ≤ D (n+1) := jc ▸ hi
      have eq : stop j=n+1 := le_antisymm (D_mono.le_iff_le.mp h)
        (add_one_le_iff.mpr (D_mono.lt_iff_lt.mp g))
      exact ((ordinary_not_long n j) (congrArg D eq.symm)).elim

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCore

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCore.enum_macro
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCore.macro_protects
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCore.ordinary_successor

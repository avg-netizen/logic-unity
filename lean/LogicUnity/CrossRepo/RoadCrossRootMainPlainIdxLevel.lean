import LogicUnity.CrossRepo.RoadCrossRootMainPlainIdxMap
import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterProof

/-!
# Maps, critical points and formulas for the iterates of the library

For a level L_δ[V], δ = ω^(ω^a), with a normal V, and the iterates `dsit` along any linear orders. `map_index`: the map of the library is the index map. `map_bounded`, `map_sigma_one`:
bounded formulas, and one existential quantifier before them. `cofinal`: each element of an iterate is an element of the image of some B. `crit_dsit`: the elements below a point.
`toSit`: for δ with ω^δ = δ the two iterates of the library, `dsit` and `sit`, are the same; so the theorems on all formulas apply (`map_all`, `cst_all`, `not_all`).
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_lt place_inj place_onto NormalAt LimC Ample SFun SName ZV Bd mem_kap mem_zs zs ZL dm Fm SIter siterS kapL normalAt_iff sfun_bounded inner)
open MainCoitPart.Rel (Lev lev_transitive lev_mono)
open MainCoitPart.Dir (kp cst cl pt cl_eq exists_cl Lg up up_onto up_lt up_el)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)

/-- **The map of the library is the index map.** -/
theorem map_index : IsIndexMap (S₀ := levA A V) (N := dsit hE H I) (N' := dsit hE H J) (kp V c) (cst hE H I) (pt hE H) (cst hE H J) (pt hE H) σ
    (MainCoitPart.Dir.map hE H hσ) := fun n f b y hf hy => by
  obtain ⟨G, hG, -, h2⟩ := fun_name hE H n f hf
  obtain rfl := (h2 I b y).mp hy
  exact (h2 J (σ ∘ b) _).mpr rfl

theorem map_bounded {n : ℕ} {φ : Fml n} (hφ : Bounded φ) (x : Fin n → (dsit hE H I).M) :
    Sat (dsit hE H J) φ (fun l => MainCoitPart.Dir.map hE H hσ (x l)) ↔ Sat (dsit hE H I) φ x := by
  obtain ⟨ψ, hψ⟩ := bd_to hφ
  exact (hψ (dsit hE H J) _).trans ((MainCoitPart.Dir.map_sat hE H hσ ψ x).trans (hψ (dsit hE H I) x).symm)

/-- **The image of L_δ[V] is cofinal.** -/
theorem cofinal (y : (dsit hE H I).M) : ∃ B : Lev V (typeLT A), (dsit hE H I).E y (cst hE H I B) := by
  obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl y
  obtain ⟨D, hD, bd⟩ := sfun_bounded hE.lims hf
  obtain ⟨B, hB, e⟩ := MainCoitPart.Rel.lev_cut (V := V) (a := D) (n := 0) (MainCoitPart.Rel.not' MainCoitPart.Rel.bot') Fin.elim0
  refine ⟨⟨B, lev_mono (Order.succ_le_of_lt hD) hB⟩, MainCoitPart.ae_of_forall _ fun s => ?_⟩
  exact (e _).mpr ⟨bd _, fun h => h⟩

theorem map_sigma_one {n : ℕ} {φ : Fml (n+1)} (hφ : Bounded φ) (x : Fin n → (dsit hE H I).M) :
    (∃ y, Sat (dsit hE H J) φ (Fin.snoc (fun l => MainCoitPart.Dir.map hE H hσ (x l)) y)) ↔ ∃ y, Sat (dsit hE H I) φ (Fin.snoc x y) := by
  have sn (y : (dsit hE H I).M) : (fun l => MainCoitPart.Dir.map hE H hσ ((Fin.snoc x y : Fin (n+1) → (dsit hE H I).M) l)) =
      (Fin.snoc (fun l => MainCoitPart.Dir.map hE H hσ (x l)) (MainCoitPart.Dir.map hE H hσ y) : Fin (n+1) → (dsit hE H J).M) := funext fun l => by
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨B, hB⟩ := cofinal hE H y
    obtain ⟨ψ, hψ⟩ := bd_to hφ
    have b : Bd.{u+1} (n+1) fun S v => ∃ z, S.E z (v (Fin.last n)) ∧ ψ.Sat S (Fin.snoc (fun l : Fin n => v l.castSucc) z) := by
      refine Bd.ex (Q := fun S v z => ψ.Sat S (Fin.snoc (fun l : Fin n => v l.castSucc) z)) ⟨Fin.last n, fun _ _ => rfl⟩ ?_
      exact Bd.sub_snoc (Q := fun S v => ψ.Sat S v) ⟨ψ, fun _ _ => Iff.rfl⟩ (f := fun l S v => v l.castSucc.castSucc) (fun l => ⟨l.castSucc.castSucc, fun _ _ => rfl⟩)
        (g := fun S v => v (Fin.last _)) ⟨Fin.last _, fun _ _ => rfl⟩
    have k := MainCoitPart.Dir.map_bd hE H hσ b (Fin.snoc x (cst hE H I B))
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at k
    obtain ⟨z, -, hz⟩ := k.mp ⟨y, hB, (hψ (dsit hE H J) _).mp hy⟩
    exact ⟨z, (hψ (dsit hE H I) _).mpr hz⟩
  · rintro ⟨y, hy⟩
    refine ⟨MainCoitPart.Dir.map hE H hσ y, ?_⟩
    rw [← sn]; exact (map_bounded hE H hσ hφ _).mpr hy

/-! ### The elements below a point -/

/-- **The elements below κ_a are the values below j(κ) of functions at points below a.** -/
theorem crit_dsit (a : I) (y : (dsit hE H I).M) : (dsit hE H I).E y (pt hE H a) ↔ (dsit hE H I).E y (cst hE H I (kp V c)) ∧
    ∃ (n : ℕ) (f : Lev V (typeLT A)) (b : Fin n → I), (levA A V).FunN n f (kp V c) ∧ (∀ l, b l < a) ∧ (dsit hE H I).ValN (cst hE H I f) (fun l => pt hE H (b l)) y := by
  constructor
  · intro h
    have k : (dsit hE H I).E y (cst hE H I (kp V c)) := by
      obtain ⟨F, rfl⟩ := exists_cl y
      refine MainCoitPart.AE.mono h fun s hs => ?_
      have hs : F.1 s ∈ (place (s a).1).toZFSet := hs
      obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp hs
      change F.1 s ∈ (place c).toZFSet
      rw [← e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ho.trans (place_lt.mpr (s a).2))
    refine ⟨k, ?_⟩
    obtain ⟨q, rfl⟩ := up_onto hE H k
    have es : up hE H ((dm hE.lims H).seed a) = pt hE H a := up_el hE H _ (MainCoitPart.ae_of_forall _ fun _ => rfl)
    have l : q < (dm hE.lims H).seed a := (up_lt hE H).mp (by rw [es]; exact h)
    obtain ⟨n, g, b, hg, -, lt, rfl⟩ := (dm hE.lims H).below_seed l
    have hG : SFun V fun t => (place (g t).1).toZFSet := hg
    obtain ⟨f, hf, kf⟩ := name_val hE H n hG
    exact ⟨n, f, b, hf, lt, (kf I b _).mpr (up_el hE H _ (MainCoitPart.ae_of_forall _ fun _ => rfl))⟩
  · rintro ⟨k, n, f, b, hf, lt, hy⟩
    obtain ⟨G, hG, -, h2⟩ := fun_name hE H n f hf
    obtain rfl := (h2 I b y).mp hy
    have k : Lg hE.lims H I {s | G (s ∘ b) ∈ (place c).toZFSet} := k
    have t : Lg hE.lims H I {s | s a ∈ {x : Iio c | G (s ∘ b) ∈ (place c).toZFSet → G (s ∘ b) ∈ (place x.1).toZFSet}} :=
      (dm hE.lims H).ae_snoc (a := b) (i := a) lt (fun t => {x : Iio c | G t ∈ (place c).toZFSet → G t ∈ (place x.1).toZFSet}) (MainCoitPart.ae_of_forall _ fun s => by
        by_cases h : G (s ∘ b) ∈ (place c).toZFSet
        · obtain ⟨x, e⟩ := mem_kap.mp h
          refine Filter.mem_of_superset ((dm hE.lims H).tail x) fun y (hy : x < y) _ => ?_
          rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hy)
        · change {x : Iio c | G (s ∘ b) ∈ (place c).toZFSet → G (s ∘ b) ∈ (place x.1).toZFSet} ∈ (dm hE.lims H).D
          exact Filter.univ_mem' fun y h' => absurd h' h)
    exact MainCoitPart.AE.mono (MainCoitPart.AE.inter k t) fun s hs => hs.2 hs.1
end Level

/-! ### All formulas -/

section All
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (hL : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)

/-- The two constructions of the library use the same filter. -/
theorem same_filter : (inner (hE.limC (MainCoitPart.pos_type c)) ((normalAt_iff hE).mp H).2).D = MainCoitPart.dfil hL.lims H := by
  have hV := ((normalAt_iff hE).mp H).1
  have e (Y : Set (Iio c)) : MainCoitPart.Rel.os (place c) (MainCoitPart.im c Y) = zs c Y := ZFSet.ext fun z => MainCoitPart.mem_oim.trans mem_zs.symm
  ext X
  constructor
  · rintro ⟨Y, h1, h2, h3⟩
    have h2 := (MainCoitPart.numb_lev hV hE Y).mp h2
    rw [e] at h2
    refine ⟨Y, h2, ?_, h1⟩
    rw [← e]; exact h3
  · rintro ⟨Y, h1, h2, h3⟩
    refine ⟨Y, h3, (MainCoitPart.numb_lev hV hE Y).mpr (by rw [e]; exact h1), ?_⟩
    change MainCoitPart.Rel.os (place c) (MainCoitPart.im c Y) ∈ V
    rw [e]; exact h2

theorem same_lg (T : Set (I → Iio c)) : MainCoitPart.Lg hE H I T ↔ Lg hL.lims H I T := by
  change MainCoitPart.AE (fun _ : I => (inner (hE.limC (MainCoitPart.pos_type c)) ((normalAt_iff hE).mp H).2).D) T ↔ MainCoitPart.AE (fun _ : I => MainCoitPart.dfil hL.lims H) T
  rw [same_filter hE hL H]

variable (I) in
include hE in
/-- From the one iterate to the other. -/
def toSit : (dsit hL H I).M → (sit hE H I).M := Quotient.lift (fun F => SIter.cl hE H F) fun _ _ e => (MainCoitPart.cl_eq hE H).mpr ((same_lg hE hL H _).mpr e)

theorem toSit_iso : IsIso (S := dsit hL H I) (T := sit hE H I) (toSit hE hL H I) := by
  refine ⟨⟨fun x y => ?_, fun y => ?_⟩, fun x y => ?_, fun x => ?_⟩
  · obtain ⟨F, rfl⟩ := exists_cl x; obtain ⟨G, rfl⟩ := exists_cl y
    exact fun e => cl_eq.mpr ((same_lg hE hL H _).mp ((MainCoitPart.cl_eq hE H).mp e))
  · obtain ⟨F, rfl⟩ := MainCoitPart.exists_cl hE H y; exact ⟨cl hL.lims H F, rfl⟩
  · obtain ⟨F, rfl⟩ := exists_cl x; obtain ⟨G, rfl⟩ := exists_cl y
    exact (same_lg hE hL H _).symm
  · obtain ⟨F, rfl⟩ := exists_cl x
    exact (same_lg hE hL H _).symm

theorem toSit_map (x : (dsit hL H I).M) : toSit hE hL H J (MainCoitPart.Dir.map hL H hσ x) = SIter.map hE H hσ (toSit hE hL H I x) := by
  obtain ⟨F, rfl⟩ := exists_cl x; rfl

include hE in
theorem map_all {ν : Cardinal.{u}} (hν : ℵ₀ < ν) (e : typeLT A = ν.ord) (ne : (typeLT A).cof ≠ (place c).cof) :
    Elementary (S := dsit hL H I) (T := dsit hL H J) (MainCoitPart.Dir.map hL H hσ) := fun n φ x => by
  obtain ⟨ψ, hψ⟩ := fml_to φ
  refine ((toSit_iso hE hL H (I := J)).elementary n φ _).symm.trans (Iff.trans ?_ ((toSit_iso hE hL H (I := I)).elementary n φ x))
  simp only [toSit_map]
  exact (hψ (sit hE H J) _).trans ((MainCoitPart.card_map hE H hν e ne hσ ψ _).trans (hψ (sit hE H I) _).symm)

variable (I) in
include hE in
theorem cst_all {ν : Cardinal.{u}} (hν : ℵ₀ < ν) (e : typeLT A = ν.ord) (ne : (typeLT A).cof ≠ (place c).cof) :
    Elementary (S := levA A V) (T := dsit hL H I) (cst hL H I) := fun n φ x => by
  obtain ⟨ψ, hψ⟩ := fml_to φ
  refine ((toSit_iso hE hL H (I := I)).elementary n φ _).symm.trans ?_
  exact (hψ (sit hE H I) _).trans ((MainCoitPart.card_cst hE H hν e ne I ψ x).trans (hψ (levA A V) x).symm)

variable (I) in
include hE in
/-- **A formula that is not preserved**, for the δ of the library. -/
theorem not_all_dsit [Nonempty I] (e : typeLT A = MainCoitPart.Cert.supC (place c)) :
    ∃ φ : Fml 1, Sat (levA A V) φ (fun _ => kp V c) ∧ ¬ Sat (dsit hL H I) φ fun _ => cst hL H I (kp V c) := by
  obtain ⟨φ, -, hφ⟩ := bd_of.{u+1} MainCoitPart.Cert.badF.{u}
  let χ : Fml 1 := .all (.imp (.mem 1 0) (.imp (.all (.imp φ .false)) .false))
  have key (S : Str.{u+1}) (k : S.M) : Sat S χ (fun _ => k) ↔ MainCoitPart.Cert.Sent (lib S) k := by
    refine forall_congr' fun a => imp_congr Iff.rfl ?_
    have s (w : S.M) : (Fin.snoc (Fin.snoc (fun _ : Fin 1 => k) a : Fin 2 → S.M) w : Fin 3 → S.M) = ![k, a, w] := by
      funext l; fin_cases l <;> rfl
    change ((∀ w, Sat S φ (Fin.snoc (Fin.snoc (fun _ : Fin 1 => k) a : Fin 2 → S.M) w) → False) → False) ↔ _
    simp only [s, hφ]
    exact not_forall_not
  refine ⟨χ, (key _ _).mpr (MainCoitPart.Cert.sent_true hE H e), fun h => ?_⟩
  refine MainCoitPart.Cert.sent_false hE H e I ((key (sit hE H I) _).mp ?_)
  exact ((toSit_iso hE hL H (I := I)).elementary 1 χ _).mpr h
end All

end LogicUnity.CrossRepo.PlainMeas

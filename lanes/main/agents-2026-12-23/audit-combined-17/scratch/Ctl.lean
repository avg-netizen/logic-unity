import LogicUnity.CrossRepo.RoadWeakBaseRefSen
import LogicUnity.CrossRepo.RoadWeakBaseRefDep
/-! Axioms, the central definitions, and uses of the theorems. -/
namespace LogicUnity.CrossRepo.WeakBase.Ref
open LogicUnity.CrossRepo.WeakBase Res Rea Reb RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- `RebB` is `RebM` for all numbers of points, and for one m > 1 it is the same. -/
example : RebB 𝔐 ↔ ∀ m, RebM 𝔐 m := rebB_iff
example {m : 𝔐.N} (hm : 1 < m) : RebM 𝔐 m ↔ RebB 𝔐 := (rebM_iff hm).trans reb_iff.symm
/-- One point: WO(ω^ω) is needed already for β = 0 over the world ω. -/
example (h : RebAt Set.univ (NLt 𝔐) 0 1) : RebM 𝔐 1 := rebM_one.mpr (woo_of_reb zero_lt_one'.ne' h)
/-- `RebF` for all numbers of terms at once is `RebM`. -/
example {m : 𝔐.N} : RebM 𝔐 m ↔ ∀ n, RebF 𝔐 m n := ⟨fun h _ D L w B hB _ => h D L w B hB, fun h D L w B hB => h _ D L w B hB le_rfl⟩
/-- With BΣ⁰₂ and WO(ω^(ω²)) one list serves for X and all its initial segments that contain β. -/
example (S2 : BSig2 𝔐) (W : WOq 𝔐) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (m : 𝔐.N) {Θ : Set 𝔐.N} (hΘ : Θ ∈ 𝔐.sets) : ∃ T, Srv D L B m Θ T ∧
    ∀ D', D' ∈ 𝔐.sets → (∀ x, x ∈ D' → x ∈ D) → (∀ x y, x ∈ D → y ∈ D' → Less L x y → x ∈ D') → B ∈ Pw D' L → Srv D' L B m Θ T := by
  obtain ⟨T, h⟩ := reb_up W S2 D L w B hB m Θ hΘ
  exact ⟨T, h, fun D' h1 h2 h3 h4 => srv_ini w h1 h2 h3 h4 (lea_iff.mpr S2 D L w B hB) h⟩
#print axioms e2_wo
#print axioms typ_rel
#print axioms fil_lt
#print axioms fil_least
#print axioms woq_of_two
#print axioms bnd_of_two
#print axioms rebM_iff
#print axioms woo_of_reb
#print axioms typ_one
#print axioms least_pt
#print axioms reb_one
#print axioms rebM_one
#print axioms lea_init
#print axioms lea_bd
#print axioms goodF
#print axioms reb_fix
#print axioms rebF_iff
#print axioms typB_sub
#print axioms srv_ini
#print axioms no_common
#print axioms Syn.tru_rf
#print axioms Syn.tru_rfF
#print axioms Syn.rf_one_prv
#print axioms Syn.rf_prv
#print axioms Syn.rt_prv
#print axioms Syn.rf_reb_prv
#print axioms Syn.rfF_prv
#print RebM
#print RebF
#print Srv
/-! Second reader: the definitions unfold to the wording of the note. -/
example (m : 𝔐.N) : RebM 𝔐 m ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → ∀ Θ, Θ ∈ 𝔐.sets → ∃ T, Srv D L B m Θ T := Iff.rfl
example (m n : 𝔐.N) : RebF 𝔐 m n ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → len B ≤ n → ∀ Θ, Θ ∈ 𝔐.sets → ∃ T, Srv D L B m Θ T := Iff.rfl

#check @rebF_iff
#check @rebM_iff
#check @Syn.tru_rf
#check @Syn.tru_rt
#check @Syn.tru_rfF
#check @Syn.rf_one_prv
#check @Syn.rfF_prv
end LogicUnity.CrossRepo.WeakBase.Ref

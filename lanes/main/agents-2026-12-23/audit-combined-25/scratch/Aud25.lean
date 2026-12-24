import LogicUnity.CrossRepo.RoadWeakBaseOnlSen
import LogicUnity.CrossRepo.RoadWeakBaseOnlStd
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Onl LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Reb LogicUnity.CrossRepo.WeakBase.Ref RCA0
set_option autoImplicit false
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- `Has1` is the older `OccB`. -/
example (D L : Set 𝔐.N) (B P : 𝔐.N) : Has1 D L B P ↔ OccB D L B P := Iff.rfl
/-- `Srv` for all Θ is the restriction theorem for this world. -/
example (D L : Set 𝔐.N) (B m : 𝔐.N) : RebAt D L B m ↔ ∀ Θ, Θ ∈ 𝔐.sets → ∃ T, Srv D L B m Θ T := Iff.rfl
/-- For β = 0 gap 0 is the whole order; gaps with a number above the number of terms are the lowest gap. -/
example (D L : Set 𝔐.N) (x : 𝔐.N) : Gp D L 0 0 x ↔ x ∈ D := ⟨fun h => h.1, fun h => ⟨h, fun k hk => absurd (len_zero (𝔐 := 𝔐) ▸ hk) (not_lt_zero k)⟩⟩
example (D L : Set 𝔐.N) (B j x : 𝔐.N) (h : len B ≤ j) : Gp D L B j x ↔ Gp D L B (len B) x := by
  refine and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun hk => ?_
  exact ⟨fun q => ⟨fun _ => q.1 (hk.trans_le h), fun c => absurd hk (not_lt.mpr c)⟩, fun q => ⟨fun _ => q.1 hk, fun c => absurd hk (not_lt.mpr (h.trans c))⟩⟩
/-- A gap between equal terms is empty. -/
example {D L : Set 𝔐.N} (l : Lin D L) {B j x : 𝔐.N} (hB : B ∈ Pw D L) (h : j + 1 < len B) (e : ent B j = ent B (j + 1)) : ¬ Gp D L B (j + 1) x := fun g =>
  l.asymm g.1 (hB.2.1 _ h) (e ▸ (g.2 j ((lt_succ_self j).trans h)).1 (lt_succ_self j)) ((g.2 _ h).2 le_rfl)
/-- With `no_common`-like worlds: the terms agree, the lower gaps differ, no common list; no hypothesis on the top gaps. -/
example (H : BSig2 𝔐) {D L D' L' : Set 𝔐.N} {B B' : 𝔐.N} (w : WO D L) (w' : WO D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (T : SamT B B') (n : ¬ LowG D L B D' L' B') : ¬ Com2 D L B D' L' B' := fun C =>
  n (low_of_lists ⟨w, hB, lea_iff.mpr H D L w B hB⟩ ⟨w', hB', lea_iff.mpr H D' L' w' B' hB'⟩ T C)
#check @srv_same
#check @srv_bsig2
#check @samP_iff
#check @srv_top
#check @terms_of_lists
#check @gap_of_lists
#check @one_list_iff
#check @one_list_all
#print axioms one_list_iff
#print axioms one_list_all
#print axioms terms_of_lists
#print axioms gap_of_lists
#print axioms same_prv
#print axioms gaps_prv
#print axioms iff_prv
#print axioms liesM_true
#print axioms liesB_true
#print axioms fewM_true
#print axioms fewB_true

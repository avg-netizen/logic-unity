import LogicUnity.CrossRepo.RoadWeakBaseOnlSen
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Onl LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Reb LogicUnity.CrossRepo.WeakBase.Ref RCA0
set_option autoImplicit false
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- The hypotheses can be met: under BΣ⁰₂ every well-order with a name is a world. -/
example (H : BSig2 𝔐) {D L : Set 𝔐.N} {B : 𝔐.N} (w : WO D L) (hB : B ∈ Pw D L) : Wld D L B := ⟨w, hB, lea_iff.mpr H D L w B hB⟩
/-- `gap_of_lists` is not empty: the world {1} and the world ω, β = ω^1 in both; the lowest gap has 0 and 1 elements. The terms agree, and there is no common list for two points. -/
example (H : BSig2 𝔐) : ∃ (D : Set 𝔐.N) (B : 𝔐.N), Wld D (NLt 𝔐) B ∧ Wld Set.univ (NLt 𝔐) B ∧ SamT B B ∧ ¬ Com2 D (NLt 𝔐) B Set.univ (NLt 𝔐) B := by
  have w := nat_wo (𝔐 := 𝔐)
  have hD : {x : 𝔐.N | x = 1} ∈ 𝔐.sets := set0 (by bdd)
  have w' := w.sub hD fun _ _ => Set.mem_univ _
  obtain ⟨B, hB, B1, B2⟩ := one_pw (D := {x : 𝔐.N | x = 1}) (L := NLt 𝔐) (c := 1) rfl
  have hB' : B ∈ Pw Set.univ (NLt 𝔐) := pw_sub (fun _ _ => Set.mem_univ _) hB
  have W : Wld _ _ B := ⟨w', hB, lea_iff.mpr H _ _ w' B hB⟩
  have W' : Wld _ _ B := ⟨w, hB', lea_iff.mpr H _ _ w B hB'⟩
  have T : SamT B B := ⟨rfl, fun _ _ _ _ => Iff.rfl⟩
  refine ⟨_, B, W, W', T, fun C => ?_⟩
  obtain ⟨o, o1, o2, o3⟩ := one_term (0 : 𝔐.N)
  have i0 : (0 : 𝔐.N) < len B := B1 ▸ zero_lt_one'
  have M : Many Set.univ (NLt 𝔐) B (0 + 1) 1 := ⟨o, ⟨o1, o2⟩, fun i hi => by
    obtain rfl := lt_one hi
    refine ⟨trivial, fun k hk => ?_⟩
    obtain rfl := lt_one (B1 ▸ hk)
    rw [o3, B2]
    exact ⟨fun _ => nlt.mpr zero_lt_one', fun h => absurd (h.trans_lt' (lt_succ_self 0)) (RCA0.irrefl _)⟩, fun i hi k hk => by obtain rfl := lt_one hi; exact absurd hk (not_lt_zero k)⟩
  obtain ⟨e, -, h2, -⟩ := gap_of_lists W' W T C.symm i0 M
  obtain ⟨a, b⟩ := h2 0 zero_lt_one'
  have := (b 0 i0).1 (lt_succ_self 0)
  rw [show ent e 0 = 1 from a, B2] at this
  exact RCA0.irrefl _ (nlt.mp this)
#print axioms srv_same
#print axioms srv_bsig2
#print axioms samP_iff
#print axioms srv_top
#print axioms one_list_iff
#print axioms same_prv
#print axioms gaps_prv
#print axioms iff_prv

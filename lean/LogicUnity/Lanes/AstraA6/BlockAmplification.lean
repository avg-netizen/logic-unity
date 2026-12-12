import LogicUnity.Lanes.AstraA2.Grow
import Mathlib.Data.List.GetD

namespace LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

/-- The arbitrary suffix starting at h, relocated above its fixed external addresses. -/
def suffixLayout (h : ℕ) (B : Pat) (pos : 0 < B.length)
    (bd : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h + B.length) : Layout where
  floor := h
  width := B.length
  pos := pos
  atRow j := B.map (mapRow (sh h (j-h)))
  len := by simp
  bound := by
    intro j hj r hr v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have H := bd s hs x hx
    dsimp [sh]
    split <;> omega
  move := by
    intro a j d ha hj
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    dsimp [Function.comp,sh]
    split_ifs <;> omega

theorem E_suffix {h : ℕ} {U B : Pat} (hu : U.length+1 = h) (ht : 3 ≤ h)
    (pos : 0 < B.length) (bd : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h + B.length)
    (j m : ℕ) :
    E ((U ++ B) ++ [nodeRow h j]) m =
      some (U ++ (suffixLayout h B pos bd).blocks h (2^m)) := by
  have init : (suffixLayout h B pos bd).atRow h = B := by
    have e : sh h 0 = id := by funext x; simp [sh]
    have er : mapRow (sh h 0) = id := by funext r; simp [mapRow,e]
    simp [suffixLayout,er]
  simpa only [init] using (suffixLayout h B pos bd).E_leaf hu le_rfl ht j m

theorem omega_gain {cuts : ℕ → Pat} {p : Pat} {δ β α : O}
    (first : HasRankRaw (cuts 0) β) (hc : Raw.case p = .limit)
    (he : ∀ m : ℕ, E p (m+1) = some (cuts (2^(m+1)-1)))
    (step : ∀ k {γ : O}, HasRankRaw (cuts (k+1)) γ →
      ∃ η, HasRankRaw (cuts k) η ∧ η+δ ≤ γ)
    (hp : HasRankRaw p α) : β + δ*ω ≤ α := by
  have finite (k : ℕ) {γ : O} (hr : HasRankRaw (cuts k) γ) : β+δ*k ≤ γ := by
    induction k generalizing γ with
    | zero => simp [hasRankRaw_unique first hr]
    | succ k ih =>
      obtain ⟨η,hr',hle⟩ := step k hr
      rw [Nat.cast_succ,mul_add_one,← add_assoc]
      exact (add_le_add (ih hr') le_rfl).trans hle
  rw [← iSup_mul_natCast,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro n
  obtain ⟨γ,hγα,hr⟩ := below_E n hc (he n) hp
  have hn : n ≤ 2^(n+1)-1 := by
    have := Nat.lt_two_pow_self (n := n+1)
    omega
  exact (add_le_add le_rfl (mul_le_mul_right (by exact_mod_cast hn) δ)).trans ((finite _ hr).trans hγα)

/-- A completion witness in the copied suffix survives insertion of d rows before it. -/
theorem local_shift {U D B : Pat} {h : ℕ} (hu : U.length + 1 = h)
    {r : Row × ℕ} (hr : Local (U ++ B) r) :
    Local ((U ++ D) ++ B.map (mapRow (sh h D.length))) (mapRow (sh h D.length) r) := by
  let f := sh h D.length
  have f0 : f 0 = 0 := by change sh h D.length 0 = 0; simp [sh,show 0<h by omega]
  have fm : Monotone f := by
    intro a b hab
    dsimp [f,sh]
    split_ifs <;> omega
  have e (s : Row) (i : ℕ) : (s.map f).getD i 0 = f (s.getD i 0) := by
    conv_lhs => rw [← f0]
    rw [List.getD_map]
  let v := r.1.getD r.2 0
  let u := r.1.getD (r.2-1) 0
  change v ≤ u ∨ (v-1 < (U ++ B).length ∧ fromEnd ((U ++ B).getD (v-1) ([],0)).1 3 ≤ u) at hr
  change Local ((U ++ D) ++ B.map (mapRow f)) (mapRow f r)
  simp only [Local,mapRow,e]
  change f v ≤ f u ∨ (f v-1 < ((U ++ D) ++ B.map (mapRow f)).length ∧
    fromEnd (((U ++ D) ++ B.map (mapRow f)).getD (f v-1) ([],0)).1 3 ≤ f u)
  rcases hr with h | ⟨hv, hw⟩
  · exact Or.inl (fm h)
  by_cases hv0 : v=0
  · apply Or.inl; apply fm; omega
  apply Or.inr
  simp only [List.length_append,List.length_map] at hv ⊢
  by_cases hvh : v < h
  · have eqv : f v = v := by simp [f,sh,hvh]
    rw [eqv,List.getD_append (U++D) _ _ _ (by simp; omega),List.getD_append U D _ _ (by omega)]
    rw [List.getD_append U B _ _ (by omega)] at hw
    exact ⟨by omega,hw.trans (by dsimp [f,sh]; split <;> omega)⟩
  · have eqv : f v = v+D.length := by simp [f,sh,hvh]
    rw [eqv,List.getD_append_right (U++D) _ _ _ (by simp; omega)]
    rw [List.getD_append_right U B _ _ (by omega)] at hw
    have ix : v + D.length - 1 - (U++D).length = v-1-U.length := by simp; omega
    rw [ix]
    have rowD : mapRow f ([],0) = ([],0) := rfl
    rw [← rowD,List.getD_map]
    change _ ∧ fromEnd ((B.getD (v-1-U.length) ([],0)).1.map f) 3 ≤ f u
    constructor
    · omega
    · simp only [fromEnd,List.length_map,e]
      exact fm hw

def LocallyStable (P : Pat) := ∀ r ∈ P, suitable r.1 = true → Local P r

theorem local_append {P : Pat} {r : Row × ℕ} (hr : Local P r) (tail : Pat) :
    Local (P ++ tail) r := by
  unfold Local at *
  dsimp only at *
  rcases hr with eq | ⟨hv,hw⟩
  · exact Or.inl eq
  · exact Or.inr ⟨by rw [List.length_append]; omega, by rwa [List.getD_append P tail _ _ hv]⟩

theorem certify_shift_append {U D B : Pat} {h : ℕ} (hu : U.length+1 = h)
    (hD : LocallyStable (U++D)) (hB : LocallyStable (U++B)) :
    LocallyStable ((U++D) ++ B.map (mapRow (sh h D.length))) := by
  intro r hr hs
  rcases List.mem_append.mp hr with h | h
  · exact local_append (hD r h hs) _
  · obtain ⟨s,hsB,rfl⟩ := List.mem_map.mp h
    exact local_shift hu (hB s (List.mem_append_right _ hsB) (by simpa [mapRow,suitable] using hs))

theorem blocks_local {U B : Pat} {h : ℕ} (hu : U.length+1 = h)
    (pos : 0 < B.length) (bd : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h + B.length)
    (hU : LocallyStable U) (hB : LocallyStable (U++B)) (k : ℕ) :
    LocallyStable (U ++ (suffixLayout h B pos bd).blocks h k) := by
  let b := suffixLayout h B pos bd
  change LocallyStable (U ++ b.blocks h k)
  induction k with
  | zero => simpa [Layout.blocks] using hU
  | succ k ih =>
    have len : (b.blocks h k).length = B.length*k := b.blocks_len le_rfl k
    have hstep := certify_shift_append hu ih hB
    rw [Layout.blocks,← List.append_assoc]
    rw [len] at hstep
    change LocallyStable ((U ++ b.blocks h k) ++ B.map (mapRow (sh h (h+B.length*k-h))))
    simpa only [Nat.add_sub_cancel_left] using hstep

theorem copied_cut_stable {U B C : Pat} {h : ℕ} (hu : U.length+1 = h)
    (pos : 0 < B.length) (bd : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h + B.length)
    (hU : LocallyStable U) (hB : LocallyStable (U++B)) (hC : LocallyStable (U++C))
    (k : ℕ) : Stable ((U ++ (suffixLayout h B pos bd).blocks h k) ++
      C.map (mapRow (sh h (B.length*k)))) := by
  let b := suffixLayout h B pos bd
  have len : (b.blocks h k).length = B.length*k := b.blocks_len le_rfl k
  apply stable_of_local
  change LocallyStable ((U ++ b.blocks h k) ++ C.map (mapRow (sh h (B.length*k))))
  simpa only [len] using (certify_shift_append hu (blocks_local hu pos bd hU hB k) hC :
    LocallyStable ((U ++ b.blocks h k) ++ C.map (mapRow (sh h (b.blocks h k).length))))

private theorem chain_nonempty (P : Pat) (lo fuel x : ℕ) : chainXs P lo fuel x ≠ [] := by
  cases fuel with
  | zero => simp [chainXs]
  | succ k => simp only [chainXs]; split <;> simp

/-- In a pattern beginning with the base rows, stability supplies the local certificate
as soon as the inspected address occurs in the pattern. -/
theorem locally_of_stable {R : Pat} (hs : Stable (base ++ R))
    (hb : ∀ r ∈ base ++ R, suitable r.1 = true → r.1.getD r.2 0 ≤ (base ++ R).length) :
    LocallyStable (base ++ R) := by
  let P := base ++ R
  intro r hr hsu
  let v := r.1.getD r.2 0
  let u := r.1.getD (r.2-1) 0
  change v ≤ u ∨ (v-1 < P.length ∧ fromEnd (P.getD (v-1) ([],0)).1 3 ≤ u)
  by_cases hle : v ≤ u
  · exact Or.inl hle
  have hv : v ≤ P.length := hb r hr hsu
  refine Or.inr ⟨by omega,?_⟩
  have ht := hs [] r hr hsu
  rw [List.append_nil] at ht
  change ((chainXs P u v v).drop 1).dropLast = [] at ht
  obtain _ | _ | k := v
  · omega
  · change 0 ≤ u; omega
  · by_contra h
    rw [chainXs,if_pos (by omega),List.drop_succ_cons,List.drop_zero,
      chainXs,if_pos (by omega)] at ht
    generalize eq : chainXs P u k _ = xs at ht
    cases xs with
    | nil => exact chain_nonempty _ _ _ _ eq
    | cons z zs => simp at ht

/-- A prefix inherits local completion certificates whenever its suitable rows point inside it. -/
theorem locally_prefix {P K : Pat} (hP : LocallyStable P) (hp : K <+: P)
    (hb : ∀ r ∈ K, suitable r.1 = true → r.1.getD r.2 0 ≤ K.length) : LocallyStable K := by
  obtain ⟨tail,rfl⟩ := hp
  intro r hr hsu
  have H := hP r (List.mem_append_left _ hr) hsu
  have hv := hb r hr hsu
  unfold Local at *
  dsimp only at *
  rcases H with he | ⟨_,hw⟩
  · exact Or.inl he
  by_cases he : r.1.getD r.2 0 = 0
  · exact Or.inl (by omega)
  have hh : r.1.getD r.2 0 - 1 < K.length := by omega
  rw [List.getD_append K tail _ _ hh] at hw
  exact Or.inr ⟨hh,hw⟩

/-- If the initial segment of each new block gains at least δ, the literal
limit node gains at least δ · ω above its original complete block. -/
theorem repeated_block_gain {U B C : Pat} {h j : ℕ} {δ β α : O}
    (hu : U.length+1 = h) (ht : 3 ≤ h)
    (pos : 0 < B.length) (bd : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h + B.length)
    (hU : LocallyStable U) (hB : LocallyStable (U++B)) (hC : LocallyStable (U++C))
    (hc : C <+: B) (hk : Raw.case ((U++B)++[nodeRow h j]) = .limit)
    (first : HasRankRaw (U++B) β)
    (step : ∀ k : ℕ, 0 < k → ∀ {γ : O},
      let T := U ++ (suffixLayout h B pos bd).blocks h k
      HasRankRaw (T ++ C.map (mapRow (sh h (B.length*k)))) γ →
        ∃ η, HasRankRaw T η ∧ η + δ ≤ γ)
    (hp : HasRankRaw ((U++B)++[nodeRow h j]) α) : β + δ*ω ≤ α := by
  let b := suffixLayout h B pos bd
  let cuts (k : ℕ) := U ++ b.blocks h (k+1)
  have shift_zero : sh h 0 = id := by funext x; simp [sh]
  have map_zero : mapRow (sh h 0) = id := by funext r; simp [mapRow, shift_zero]
  have initial : cuts 0 = U++B := by simp [cuts,b,Layout.blocks,suffixLayout,map_zero]
  apply omega_gain (cuts := cuts) (initial.symm ▸ first) hk _ _ hp
  · intro m
    change E _ _ = some (U ++ b.blocks h ((2^(m+1)-1)+1))
    rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]
    exact E_suffix hu ht pos bd j (m+1)
  · intro k γ hr
    let T := cuts k
    let f := mapRow (sh h (B.length*(k+1)))
    have es : cuts (k+1) = T ++ B.map f := by
      simp [cuts,T,b,Layout.blocks,suffixLayout,f,List.append_assoc]
    have pref : T ++ C.map f <+: cuts (k+1) := by
      obtain ⟨tail,e⟩ := hc
      refine ⟨tail.map f,?_⟩
      rw [es,List.append_assoc,← List.map_append,e]
    have hs : Stable (T++C.map f) := copied_cut_stable hu pos bd hU hB hC (k+1)
    have hl : 2 ≤ (T++C.map f).length := by
      simp only [T,cuts,List.length_append,List.length_map]
      omega
    obtain ⟨ξ,hξ,hrξ⟩ := rank_prefix hs hl hr pref
    obtain ⟨η,hrη,hη⟩ := step (k+1) (by omega) hrξ
    exact ⟨η,hrη,hη.trans hξ⟩

end LogicUnity.Lanes.AstraA6.BlockAmplification

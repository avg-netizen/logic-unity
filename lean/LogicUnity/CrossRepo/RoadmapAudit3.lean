import LogicUnity.CrossRepo.ImageMoverShift
import LogicUnity.CrossRepo.JointPinsCoreLocation
import LogicUnity.CrossRepo.ImageCoreStages
import LogicUnity.CrossRepo.ImageCoreRanks
import LogicUnity.CrossRepo.MeasureDependentMitchell

/-! # Exchange 3 Audit Theorems (`lanes/astra/R-roadmap/COMMENT-3.md`)

Six Lean theorems produced by Astra 6.3 high during Exchange 3 (2026-12-17):
- `ImageMover.double_complete` & `ImageMover.square_instance`: lifts `A-R1556` to `|A| = 2`
  with a second mover `k` at `κ` (including `up ∘ up` and `up` on seeds).
- `Review.gap`: strict monotonicity forces `s₂ < r(s₁) < s₃` (`r(s₁) ∉ range s`) for two
  proposed applications `k = j · j`, `r = k · j`, ruling out seed-reindexing shifts alone.
- `JointPinsCoreLocation.clean_rank_first` & `ImageCore.rank_first`: under a normal measure,
  valid clean ranks sit strictly below stage-1 `S_E` and all valid ranks sit strictly below
  stage-1 `S_I = ImageCore.next 0`.
- `MeasureDependentMitchell.finite_depth`: canonical sets `D n` satisfy `D n ∈ U ↔ depth n U`,
  separating finite Mitchell depth canonically without an ad-hoc distinguishing subset.
-/

namespace LogicUnity.CrossRepo.ImageMover
open SubtleOmega SubtleReflection
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {j k : Ω → Ω} {κ a b : Ω}
theorem short_iff (J : MoverI j κ) (ha : κ < a) (hb : a < b) (hu : b < j κ) :
    Fact [κ,a,b,j κ,j a,j b] 3 ↔ Fact [j κ,j a,j b] 1 := by
  have h : [κ,a,b].Pairwise (· < ·) := by simp [ha, hb, ha.trans hb]
  have lo : ∀ x ∈ [κ,a,b], x < j κ := by
    simpa using And.intro J.moves (And.intro (hb.trans hu) hu)
  constructor
  · intro f
    have p := (fact_unfold (c := j b) rfl f).1.2.2 rfl rfl
    exact fact_of_basic (c := j b) rfl ⟨p.1,p.2,by simp⟩ (by simp [Suitable])
  · intro f
    have p := (fact_unfold (c := j b) rfl f).1
    apply fact_of_basic (c := j b) rfl _ (by simp [Suitable])
    refine ⟨⟨inc_pair J rfl h lo, by decide, by simp⟩, ?_, fun _ _ => ⟨p.1,p.2.1⟩⟩
    refine refl_gen J (c₀ := b) (by simp) ?_ le_rfl (J.mono.le_apply)
    intro i x y hx hy
    have hi := (List.getElem?_eq_some_iff.mp hy).choose
    simp only [List.length_dropLast, List.length_cons, List.length_nil] at hi
    have hii : i < 2 := by omega
    interval_cases i <;> simp at hx hy <;> rw [← hx, ← hy]
theorem short_two (J : MoverI j κ) (K : MoverI k κ)
    (keep : ∀ xs l, Fact xs l → Fact (xs.map j) l)
    (hb : k κ < b) (hu : b < j κ) : Fact [κ,k κ,b,j κ,j (k κ),j b] 3 := by
  apply (short_iff J K.moves hb hu).mpr
  apply keep [κ,k κ,b] 1
  apply fact_of_basic (c := b) rfl _ (by simp [Suitable])
  refine ⟨⟨by simp [K.moves,hb,K.moves.trans hb], by decide, by simp⟩, ?_,by simp⟩
  refine refl_gen K (c₀ := b) (by simp) ?_ (K.mono.le_apply) le_rfl
  intro i x y hx hy
  cases i with
  | zero => simp at hx hy; rw [← hx,← hy]
  | succ i => simp at hy
open LogicUnity.CrossRepo.CompletionLos (answer_iff Place)
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape
local notation "Fct" => SubtleOmega.Fact
theorem double_even (J : MoverI j κ) (K : MoverI k κ)
    (keep : ∀ xs l, Fact xs l → Fact (xs.map j) l)
    {A : List Ω} (hd : A.head? = some κ) (inc : A.Pairwise (· < ·)) (lt : ∀ x ∈ A, x < j κ)
    (pref : ∃ L, A = κ :: k κ :: L) : Fact (A ++ A.map j) A.length := by
  by_cases len : A.length = 3
  · obtain ⟨L, rfl⟩ := pref
    have h : L.length = 1 := by simpa using len
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h
    exact short_two J K keep ((List.pairwise_cons.mp (List.pairwise_cons.mp inc).2).1 b (by simp)) (lt b (by simp))
  · exact even_fact J hd inc lt len
theorem double_complete (J : MoverI j κ) (K : MoverI k κ)
    (keep : ∀ xs l, Fact xs l → Fact (xs.map j) l) {c : Ω} (hc : j (j κ) ≤ c) :
    ∀ A : List Ω, A.head? = some κ → A.Pairwise (· < ·) → (∀ a ∈ A, a < j κ) →
      (∃ L, A = κ :: k κ :: L) → Fct (A ++ (A.map j ++ [c])) A.length := by
  intro A₀ hd₀ inc₀ lt₀ len₀
  let G : Set (List Ω × ℕ) := {q | ∃ A : List Ω, A.head? = some κ ∧ A.Pairwise (· < ·) ∧
    (∀ a ∈ A, a < j κ) ∧ (∃ L, A = κ :: k κ :: L) ∧ q = (A ++ (A.map j ++ [c]), A.length)}
  refine coinduct c G ?_ _ ⟨A₀, hd₀, inc₀, lt₀, len₀, rfl⟩
  rintro q ⟨A, hd, inc, lt, pref, rfl⟩
  have len : 2 ≤ A.length := by obtain ⟨L,rfl⟩ := pref; simp
  have more (B : List Ω) : ∃ L, A ++ B = κ :: k κ :: L := by
    obtain ⟨L,rfl⟩ := pref
    exact ⟨L ++ B, rfl⟩
  have lB : (A.map j).length = A.length := List.length_map _
  have hdl : (A ++ (A.map j ++ [c])).dropLast = A ++ A.map j := by
    rw [← List.append_assoc, List.dropLast_concat]
  have htake : (A ++ (A.map j ++ [c])).take A.length = A := by simp
  have hdrop : (A ++ (A.map j ++ [c])).drop A.length = A.map j ++ [c] := by simp
  have hdrop2 : (A ++ (A.map j ++ [c])).drop (2 * A.length) = [c] := by
    rw [two_mul, ← List.drop_drop, hdrop]
    simp
  have below_c : ∀ x ∈ A ++ A.map j, x < c := fun x hx =>
    (pair_lt J hd inc lt x hx).trans_le hc
  have shape : Shape (A ++ (A.map j ++ [c])) A.length := by
    refine ⟨?_, by omega, by simp⟩
    rw [← List.append_assoc, List.pairwise_append]
    exact ⟨inc_pair J hd inc lt, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton] at hb
      rw [hb]
      exact below_c a ha⟩
  refine ⟨by simp, ⟨shape, ?_, fun _ e => ?_⟩, ?_⟩
  · change Refl (BelowR Fct c) (A ++ (A.map j ++ [c])).dropLast c A.length
    rw [hdl]
    exact refl_gen J (c₀ := c) (List.mem_append_left _ (kappa_mem J hd inc lt))
      (pins_of fun i b hb => hb) J.mono.le_apply le_rfl
  · exfalso
    change (A ++ (A.map j ++ [c])).length = 6 at e
    simp at e
    omega
  · intro suit us req
    change ReqAt (A ++ (A.map j ++ [c])) A.length us at req
    change ∃ ys, Answer (BelowR Fct c) (A ++ (A.map j ++ [c])) A.length us ys ∧
      (fList (A ++ (A.map j ++ [c])) us ys A.length, A.length + us.length) ∈ G
    obtain ⟨une, uinc, upos⟩ := req
    rw [htake, hdrop] at upos
    have uA : ∀ u ∈ us, ∀ a ∈ A, a < u := fun u hu a ha => (upos u hu).1 a ha
    have uj : ∀ u ∈ us, u < j κ := fun u hu =>
      (upos u hu).2 (j κ) (List.mem_append_left _ (List.mem_map_of_mem (kappa_mem J hd inc lt)))
    -- the extended list
    have ext : ∀ t : List Ω, (∀ u ∈ t, u ∈ us) → t.Pairwise (· < ·) →
        (A ++ t).head? = some κ ∧ (A ++ t).Pairwise (· < ·) ∧ ∀ a ∈ A ++ t, a < j κ := by
      intro t sub tinc
      refine ⟨?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil]
        · exact hd
        · intro h
          rw [h] at hd
          simp at hd
      · rw [List.pairwise_append]
        exact ⟨inc, tinc, fun a ha u hu => uA u (sub u hu) a ha⟩
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact lt a h
        · exact uj a (sub a h)
    refine ⟨us.map j, (answer_iff _ _ _ _ _).mpr ⟨⟨by simp, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [List.pairwise_map]
      exact uinc.imp fun h => J.mono h
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      rw [hdl, hdrop2]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with h | h
        · exact (lt x h).trans_le (J.mono.monotone
            ((kappa_le J hd inc lt x h).trans (uA u hu x h).le))
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
          exact J.mono (uA u hu a ha)
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact (J.mono (uj u hu)).trans_le hc
    · intro k hk
      obtain ⟨hd₂, inc₂, lt₂⟩ := ext (us.take (k + 1))
        (fun u hu => List.mem_of_mem_take hu) (uinc.sublist (List.take_sublist _ _))
      have len₂ : (A ++ us.take (k + 1)).length = A.length + k + 1 := by
        rw [List.length_append, List.length_take]
        omega
      have f := double_even J K keep hd₂ inc₂ lt₂ (more _)
      have e : kList (A ++ (A.map j ++ [c])) us (us.map j) A.length k =
          (A ++ us.take (k + 1)) ++ (A ++ us.take (k + 1)).map j := by
        rw [kList, htake, hdrop, List.dropLast_concat, List.map_append, List.map_take]
        simp only [List.append_assoc]
      rw [e, ← len₂]
      refine ⟨f, fun d hd' => ?_⟩
      exact (pair_lt J hd₂ inc₂ lt₂ d (List.mem_of_getLast? hd')).trans_le hc
    · obtain ⟨hd₃, inc₃, lt₃⟩ := ext us (fun u hu => hu) uinc
      refine ⟨A ++ us, hd₃, inc₃, lt₃, more us, ?_⟩
      have e : fList (A ++ (A.map j ++ [c])) us (us.map j) A.length =
          (A ++ us) ++ ((A ++ us).map j ++ [c]) := by
        rw [fList, htake, hdrop, hdrop2, List.dropLast_concat, List.map_append]
        simp only [List.append_assoc]

      rw [e, List.length_append]
#print axioms double_complete

theorem mover_square (K : MoverI k κ) : MoverI (k ∘ k) κ := by
  classical
  refine ⟨K.mono.comp K.mono, fun a ha => by simp [K.fix a ha],
    K.moves.trans (K.mono K.moves), ?_⟩
  intro c F low
  obtain ⟨h, hm, hi, hl, hf⟩ := K.back (k c) F low
  have mem : ∀ x ∈ F, h x ∈ F.image h := fun x hx => Finset.mem_image_of_mem h hx
  obtain ⟨g, gm, gi, gl, gf⟩ := K.back c (F.image h) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hl p hp)
  refine ⟨g ∘ h, fun p hp q hq e => gm _ (mem p hp) _ (mem q hq) (hm p hp q hq e),
    ?_, fun p hp => gl _ (mem p hp), ?_⟩
  · intro a ha
    have e := hi (k a) ha
    change g (h (k (k a))) = a
    rw [e]
    exact gi a (e ▸ mem (k (k a)) ha)
  · intro ys m f sub
    rw [← List.map_map]
    refine gf _ _ (hf _ _ f sub) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mem x (sub x hx)
open TriplesMeasureSeeds JointPins
theorem square_instance {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] (M : NormalMeasure Λ)
    (c : IterUlt M) (hc : seed (M := M) 4 ≤ c)
    (A : List (IterUlt M)) (inc : A.Pairwise (· < ·))
    (lt : ∀ x ∈ A, x < seed (M := M) 2)
    (pref : ∃ L, A = seed (M := M) 0 :: seed (M := M) 1 :: L) :
    Fact (A ++ (A.map (up M ∘ up M) ++ [c])) A.length := by
  have K := up_moverI M
  have es (i : ℕ) : up M (seed (M := M) i) = seed (M := M) (i+1) := shift_seed M _ succ_strict i
  refine double_complete (mover_square K) K ?_ ?_ _ ?_ inc ?_ ?_
  · intro xs l f
    rw [← List.map_map]
    exact (CompletionLos.fact_shift succ_strict _ _).mpr ((CompletionLos.fact_shift succ_strict _ _).mpr f)
  · simpa only [Function.comp_apply, es] using hc
  · obtain ⟨L,rfl⟩ := pref
    rfl
  · simpa only [Function.comp_apply, es] using lt
  · rwa [es]
#print axioms square_instance
end LogicUnity.CrossRepo.ImageMover

namespace Review
variable {X : Type*} [LinearOrder X]
theorem gap {s : ℕ → X} (hs : StrictMono s) {j k r : X → X}
    (hj : ∀ n, j (s n) = s (n+1)) (hk : k (s 0) = s 0)
    (square : ∀ x, k (j x) = j (j x)) (hr : StrictMono r)
    (square' : ∀ x, r (k x) = k (j x)) :
    s 2 < r (s 1) ∧ r (s 1) < s 3 ∧ r (s 1) ∉ Set.range s := by
  have h1 : k (s 1) = s 2 := by simpa only [hj] using square (s 0)
  have h2 : k (s 2) = s 3 := by simpa only [hj] using square (s 1)
  have r0 : r (s 0) = s 2 := by rw [← hk, square', hj, h1]
  have r2 : r (s 2) = s 3 := by rw [← h1, square', hj, h2]
  have lo : s 2 < r (s 1) := r0 ▸ hr (hs (show 0 < 1 by decide))
  have hi : r (s 1) < s 3 := r2 ▸ hr (hs (show 1 < 2 by decide))
  refine ⟨lo, hi, ?_⟩
  rintro ⟨i, he⟩
  rw [← he] at lo hi
  have := hs.lt_iff_lt.mp lo
  have := hs.lt_iff_lt.mp hi
  omega
#print axioms gap
end Review

namespace LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ReflectionCertificates.CleanRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawCallOrder
open RawMacroLeaves RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA8
open Ordinal

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
theorem first_copy (reg : OmegaRegular Ω) (F : Finset Ω) : ∃ h : Ω → Ω,
    (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧ (∀ p ∈ F, h p < (iterCore reg 1).1) ∧
      ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (h ∘ u) (h ∘ v) := by
    classical
    let a := (iterCore reg 1).1
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp, fun _ _ _ h _ => h⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
      let e : Fin (k + 1) ↪o Ω := F.orderEmbOfFin hk
      have memF (i : Fin (k + 1)) : e i ∈ F := Finset.orderEmbOfFin_mem F hk i
      have surjF : ∀ p ∈ F, ∃ i : Fin (k + 1), e i = p := by
        intro p hp
        have hmem : p ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hp
        exact hmem
      let D : PosDemand (k + 1) :=
        Finset.univ.filter (fun r : RowReq (k + 1) =>
          E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
            (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
      have realE : Realizes D e := ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
      obtain ⟨t, ht⟩ := exists_leastTop ⟨e, realE⟩
      have ta : t < a := by
        change t ∈ Set.Iio (iterCore reg 1).1
        rw [Iio_iterCore_one_eq_leastTops reg]
        exact Set.mem_iUnion.mpr ⟨⟨k,D⟩,t,ht,le_rfl⟩
      obtain ⟨w, hw, hwt⟩ := ht.1
      have w_lt_a (i : Fin (k + 1)) : w i < a := by
        rcases (Fin.le_last i).eq_or_lt with rfl | hlt
        · rwa [hwt]
        · exact (hw.1 hlt).trans (hwt ▸ ta)
      let h : Ω → Ω := fun p => if hp : p ∈ F then w (surjF p hp).choose else p
      have he (i : Fin (k + 1)) : h (e i) = w i := by
        have hp : e i ∈ F := memF i
        simp only [h, dif_pos hp]
        have eq := (surjF (e i) hp).choose_spec
        rw [e.injective eq]
      refine ⟨h, ?_, ?_, ?_⟩
      · intro p hp q hq pq
        obtain ⟨i, rfl⟩ := surjF p hp
        obtain ⟨j, rfl⟩ := surjF q hq
        rw [he i, he j]
        exact hw.1 (e.strictMono.lt_iff_lt.mp pq)
      · intro p hp
        obtain ⟨i, rfl⟩ := surjF p hp
        rw [he i]
        exact w_lt_a i
      · intro m u v hE inF
        have mk : m < k + 1 := by
          let g : Fin (m + 1) → Fin (k + 1) := fun i => (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose
          have ginj : Function.Injective g := by
            intro i j hij
            have eq1 := (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
            have eq2 := (surjF (u j.1) (inF j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
            have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
            by_contra hne'
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
            · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
            · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
          have hcard := Fintype.card_le_of_injective g ginj
          simpa using hcard
        let φ : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose
        let ψ : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjF (v i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).2).choose
        have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
          (surjF (u i) (inF i hi).1).choose_spec
        have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = v i :=
          (surjF (v i) (inF i hi).2).choose_spec
        let r : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
        have hr : r ∈ D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
          · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
          · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
        have hEw := hw.2 r hr
        refine hEw.congr (fun i hi => ?_) (fun i hi => ?_)
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
          rw [← eφ i hi, he]
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
          rw [← eψ i hi, he]
theorem first_cert (reg : OmegaRegular Ω) {P : Pat} (v : Valid P)
    {θ : ℕ → Ω} (c : ReflectionCertificates.CleanRows.Cert (system Ω) P θ) :
    ∃ θ' : ℕ → Ω, ReflectionCertificates.CleanRows.Cert (system Ω) P θ' ∧
      ∀ i ≤ P.length + 1, θ' i < (iterCore reg 1).1 := by
  classical
  let F : Finset Ω := (Finset.range (P.length + 2)).image θ
  have inF (i) (hi : i ≤ P.length + 1) : θ i ∈ F :=
    Finset.mem_image_of_mem θ (Finset.mem_range.mpr (by omega))
  obtain ⟨h, mono, bound, keep⟩ := first_copy reg F
  refine ⟨h ∘ θ, ⟨fun i j ij hj => mono _ (inF i (by omega)) _ (inF j hj) (c.mono i j ij hj), ?_⟩,
    fun i hi => bound _ (inF i hi)⟩
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows k hk
  have ent (x) (hx : x ∈ P[k].1) : θ x ∈ F := inF x (by have := row.entry_le hx; omega)
  obtain ⟨main, ptr⟩ := c.rows _ hr
  refine ⟨fun three => ?_, fun p i j eq => ?_⟩
  · have := act_map keep (main three) fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact ent x hx
    rwa [List.map_map] at this
  · have mem (x) (hx : x ∈ [p, i, j]) : θ x ∈ F :=
      ent x (by rw [eq]; exact List.mem_append_right [0, 1, 2] hx)
    exact act_map keep (ptr p i j eq) fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      exacts [mem p (by simp), mem i (by simp), mem j (by simp)]

theorem clean_rank_first {P : Pat} (v : Valid P) (cl : Clean P)
    (cert : ∃ θ, Cert (system Ordinal.{0}) P θ) :
    ∃ α, HasRankRaw P α ∧ α < (iterCore ordinal_omegaRegular 1).1 := by
  obtain ⟨θ, c⟩ := cert
  obtain ⟨θ', c', hlt⟩ := first_cert ordinal_omegaRegular v c
  obtain ⟨α, hα⟩ := clean_ranked_of_cert (system Ordinal.{0}) v cl c'
  exact ⟨α, hα, (hasRankRaw_le_cert_top hα v cl c').trans_lt (hlt (P.length + 1) le_rfl)⟩
#print axioms clean_rank_first
end LogicUnity.CrossRepo.JointPinsCoreLocation

namespace LogicUnity.CrossRepo.ImageCore
open SubtleOmega
local notation "Fct" => SubtleOmega.Fact
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed in
open LogicUnity.CrossRepo.ReflectionCertificates in
theorem cert_below_cover {a b : Ω} (core : Covers b a) {P : Pat} {θ : ℕ → Ω}
    (c : Cert (imageSystem Ω).toSys P θ) :
    ∃ θ' : ℕ → Ω, Cert (imageSystem Ω).toSys P θ' ∧ ∀ i, θ' i < a := by
  classical
  let I : List ℕ := List.range (P.length + 2) ++ P.flatMap (·.1)
  let F : Finset Ω := (I.map θ).toFinset
  obtain ⟨h, ch, lt⟩ := core F
  have mem : ∀ i ∈ I, θ i ∈ F := fun i hi => List.mem_toFinset.mpr (List.mem_map_of_mem hi)
  have inI : ∀ i, i ≤ P.length + 1 → i ∈ I := fun i hi =>
    List.mem_append_left _ (List.mem_range.mpr (by omega))
  refine ⟨fun i => if i ∈ I then h (θ i) else h (θ 0), ⟨?_, ?_⟩, ?_⟩
  · intro i j ij jtop
    have hi : i ∈ I := inI i (by omega)
    have hj : j ∈ I := inI j jtop
    simp only [if_pos hi, if_pos hj]
    exact ch.1 _ (mem i hi) _ (mem j hj) (c.mono i j ij jtop)
  · intro r hr
    have sub : ∀ i ∈ r.1, i ∈ I := fun i hi =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hi⟩)
    have e : r.1.map (fun i => if i ∈ I then h (θ i) else h (θ 0)) = (r.1.map θ).map h := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => by simp only [if_pos (sub i hi), Function.comp]
    change Fct (r.1.map fun i => if i ∈ I then h (θ i) else h (θ 0)) r.2
    rw [e]
    exact (ch.2.2 (r.1.map θ) r.2 (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact mem i (sub i hi))).mp (c.rows r hr)
  · intro i
    by_cases hi : i ∈ I
    · simp only [if_pos hi]
      exact lt _ (mem i hi)
    · simp only [if_neg hi]
      exact lt _ (mem 0 (inI 0 (by omega)))

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed ReflectionCertificates ReflectionCompletion
theorem rank_first {P : Pat} (v : Valid P)
    {θ : ℕ → Ordinal.{0}} (cert : Cert (imageSystem Ordinal.{0}).toSys P θ) :
    ∃ α, HasRankRaw P α ∧ α < ImageCore.next (0 : Ordinal.{0}) := by
  have z : (Set.Iio (0 : Ordinal.{0})).Countable := by simp
  obtain ⟨θ',c',lt⟩ := cert_below_cover (next_spec reg_ordinal z).2.1 cert
  obtain ⟨α,hr⟩ := ranked_of_imageCert (imageSystem Ordinal.{0}) v c'
  exact ⟨α,hr,(hasRankRaw_le_top _ (imageSystem Ordinal.{0}).chainImage hr v c').trans_lt (lt _)⟩
#print axioms rank_first
end LogicUnity.CrossRepo.ImageCore

namespace LogicUnity.CrossRepo.MeasureDependentMitchell
open SubtleOmega
variable {Ω : Type*} [LinearOrder Ω]
def D : ℕ → Set Ω
  | 0 => Set.univ
  | n+1 => {x | ∃ N : NormalMeasure (Set.Iio x), restrictTo (D n) x ∈ N.U}
def depth : ℕ → NormalMeasure Ω → Prop
  | 0, _ => True
  | n+1, U => ∃ W, MitchellLT W U ∧ depth n W
theorem finite_depth (n : ℕ) (U : NormalMeasure Ω) : D n ∈ U.U ↔ depth n U := by
  induction n generalizing U with
  | zero => exact iff_of_true Filter.univ_mem trivial
  | succ n ih =>
    constructor
    · intro h
      let w : DepMeasureName Ω := ⟨D (n+1), fun _ hx => Classical.choose hx⟩
      refine ⟨decodeMeasure U w h, decodeMeasure_mitchellLT U w h, (ih _).mp ?_⟩
      rw [mem_decodeMeasure_iff]
      exact Filter.mem_of_superset h fun x hx => ⟨hx, Classical.choose_spec hx⟩
    · rintro ⟨W, ⟨w, _, rep⟩, hw⟩
      exact Filter.mem_of_superset ((rep _).mp ((ih W).mpr hw))
        fun x hx => ⟨w.localM x hx.1, hx.2⟩
#print axioms finite_depth
end LogicUnity.CrossRepo.MeasureDependentMitchell

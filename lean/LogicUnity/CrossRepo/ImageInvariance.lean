import LogicUnity.CrossRepo.CompletionLos

/-! Invariance of the image system with completion under closed maps.

`ClosedI f`: the strictly increasing map `f : α → β` between well-orders is closed under the
choices that the facts of `β` make at points of `α`: responses to finite sets of points of
`α`, a finite set that refutes a reflection clause, answers to completion requests, and the
spoiler's requests.

`fact_closed`: for such a map, a list of points of `α` is a fact of the largest image system
of `α` exactly when its image is a fact of the largest image system of `β`. -/

namespace LogicUnity.CrossRepo.ImageInvariance

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.CompletionLos (Keeps Place answer_iff kList_map fList_map Resp
  fList_top not_fact_nil)

set_option linter.unusedSectionVars false

universe u v
variable {α : Type u} {β : Type v} [LinearOrder α] [WellFoundedLT α] [LinearOrder β]
  [WellFoundedLT β] (f : α → β)

local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape
local notation "Fct" => SubtleOmega.Fact

structure ClosedI : Prop where
  resp : ∀ (xs : List α) (c : α) (l : ℕ) (F : Finset α),
    (∃ h, Resp (BelowR Fct (f c)) (xs.map f) (f c) l (F.image f) h) →
    ∃ h, Resp (BelowR Fct (f c)) (xs.map f) (f c) l (F.image f) h ∧
      ∀ p ∈ F, h (f p) ∈ Set.range f
  bad : ∀ (xs : List α) (c : α) (l : ℕ), ¬ Refl (BelowR Fct (f c)) (xs.map f) (f c) l →
    ∃ F : Finset α, (∀ y ∈ F, y < c) ∧
      ¬ ∃ h, Resp (BelowR Fct (f c)) (xs.map f) (f c) l (F.image f) h
  ans : ∀ (ws us : List α) (c : α) (k : ℕ), ws.getLast? = some c → Suitable ws k →
    (∃ ys', Answer (BelowR Fct (f c)) (ws.map f) k (us.map f) ys' ∧
      Fct (fList (ws.map f) (us.map f) ys' k) (k + us.length)) →
    ∃ ys : List α, Answer (BelowR Fct (f c)) (ws.map f) k (us.map f) (ys.map f) ∧
      Fct (fList (ws.map f) (us.map f) (ys.map f) k) (k + us.length)
  req : ∀ (ws : List α) (c : α) (k : ℕ), ws.getLast? = some c → (ws.map f, k) ∈ S (f c) →
    Basic (BelowR Fct (f c)) (f c) (ws.map f) k →
    ∃ us : List α, us.map f = choice (f c) (ws.map f, k)

variable {f}

theorem keeps_of_mono (mono : StrictMono f) (A : List α) : Keeps A f :=
  fun _ _ _ _ => mono.lt_iff_lt.symm

theorem top_map {zs : List α} {c : α} (top : zs.getLast? = some c) :
    (zs.map f).getLast? = some (f c) := by
  rw [List.getLast?_map, top]
  rfl

/-- The statement at all tops below `c`. -/
def IH (f : α → β) (c : α) : Prop :=
  ∀ d < c, ∀ (zs : List α) (l : ℕ), zs.getLast? = some d → (Fct zs l ↔ Fct (zs.map f) l)

theorem low_iff (mono : StrictMono f) {c : α} (ih : IH f c) (ys : List α) (m : ℕ) :
    BelowR Fct c ys m ↔ BelowR Fct (f c) (ys.map f) m := by
  cases hl : ys.getLast? with
  | none =>
    have e : ys = [] := List.getLast?_eq_none_iff.mp hl
    subst e
    constructor <;> rintro ⟨fa, -⟩ <;> exact absurd fa (not_fact_nil m)
  | some d =>
    constructor
    · rintro ⟨fa, h⟩
      have dc := h d hl
      refine ⟨(ih d dc ys m hl).mp fa, fun d' e => ?_⟩
      rw [top_map hl] at e
      cases e
      exact mono dc
    · rintro ⟨fb, h⟩
      have dc : d < c := mono.lt_iff_lt.mp (h (f d) (top_map hl))
      refine ⟨(ih d dc ys m hl).mpr fb, fun d' e => ?_⟩
      rw [hl] at e
      cases e
      exact dc

theorem refl_fwd (mono : StrictMono f) (cl : ClosedI f) {c : α} (ih : IH f c) {xs : List α}
    {l : ℕ} (r : Refl (BelowR Fct c) xs c l) :
    Refl (BelowR Fct (f c)) (xs.map f) (f c) l := by
  classical
  by_contra nr
  obtain ⟨F, lt, no⟩ := cl.bad xs c l nr
  obtain ⟨h, hm, hf, hp, hk⟩ := r F lt
  apply no
  let pre : β → α := fun q => if hq : ∃ p, p ∈ F ∧ f p = q then hq.choose else c
  have pre_f : ∀ p ∈ F, pre (f p) = p := by
    intro p hp
    have hq : ∃ p', p' ∈ F ∧ f p' = f p := ⟨p, hp, rfl⟩
    simp only [pre, dif_pos hq]
    exact mono.injective hq.choose_spec.2
  let h' : β → β := fun q => if q ∈ F.image f then f (h (pre q)) else q
  have h'f : ∀ p ∈ F, h' (f p) = f (h p) := by
    intro p hp
    simp only [h', if_pos (Finset.mem_image_of_mem f hp), pre_f p hp]
  refine ⟨h', ?_, ?_, ?_, ?_⟩
  · intro y' hy' z' hz' yz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    rw [h'f y hy, h'f z hz]
    exact mono (hm y hy z hz (mono.lt_iff_lt.mp yz))
  · intro y' hy' below
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    rw [h'f y hy, hf y hy fun z hz => mono.lt_iff_lt.mp (below _ (List.mem_map_of_mem hz))]
  · intro i a' b' ha' hb' bF
    rw [List.getElem?_map] at ha' hb'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ha'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨p, hp', e⟩ := Finset.mem_image.mp bF
    have bF' : b ∈ F := by rw [← mono.injective e]; exact hp'
    rw [h'f b bF', hp i a b ha hb bF']
  · intro ys' m low sub
    obtain ⟨ys, hys⟩ : ∃ ys : List α, ys = ys'.map pre := ⟨_, rfl⟩
    have e1 : ys.map f = ys' := by
      rw [hys, List.map_map]
      conv_rhs => rw [← List.map_id ys']
      refine List.map_congr_left fun y' hy' => ?_
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp (sub y' hy')
      simp only [Function.comp, pre_f p hp', id]
    have sub' : ∀ y ∈ ys, y ∈ F := by
      intro y hy
      rw [hys] at hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp (sub y' hy')
      rw [pre_f p hp']
      exact hp'
    have l1 : BelowR Fct c ys m := (low_iff mono ih ys m).mpr (by rw [e1]; exact low)
    have l2 := (low_iff mono ih _ m).mp (hk ys m l1 sub')
    have e2 : (ys.map h).map f = (ys.map f).map h' := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp' => (h'f p (sub' p hp')).symm
    rw [e2, e1] at l2
    exact l2

theorem refl_bwd (mono : StrictMono f) (cl : ClosedI f) {c : α} (ih : IH f c) {xs : List α}
    {l : ℕ} (r : Refl (BelowR Fct (f c)) (xs.map f) (f c) l) : Refl (BelowR Fct c) xs c l := by
  classical
  intro F lt
  obtain ⟨h', ⟨hm, hf, hp, hk⟩, inr⟩ := cl.resp xs c l F (r (F.image f) (by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact mono (lt p hp)))
  let h : α → α := fun p => if hp : p ∈ F then (inr p hp).choose else p
  have hh : ∀ p ∈ F, f (h p) = h' (f p) := fun p hp => by
    simp only [h, dif_pos hp]
    exact (inr p hp).choose_spec
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro y hy z hz yz
    apply mono.lt_iff_lt.mp
    rw [hh y hy, hh z hz]
    exact hm _ (Finset.mem_image_of_mem f hy) _ (Finset.mem_image_of_mem f hz) (mono yz)
  · intro y hy below
    apply mono.injective
    rw [hh y hy]
    refine hf _ (Finset.mem_image_of_mem f hy) fun z' hz' => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
    exact mono (below z hz)
  · intro i a b ha hb bF
    apply mono.injective
    rw [hh b bF]
    exact hp i (f a) (f b) (by simp [ha]) (by simp [hb]) (Finset.mem_image_of_mem f bF)
  · intro ys m low sub
    have l1 := (low_iff mono ih ys m).mp low
    have l2 := hk _ m l1 (by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem f (sub p hp))
    have e : (ys.map f).map h' = (ys.map h).map f := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => (hh p (sub p hp)).symm
    rw [e] at l2
    exact (low_iff mono ih _ m).mpr l2

theorem good_iff (mono : StrictMono f) (cl : ClosedI f) {c : α} (ih : IH f c) (ws : List α)
    (k : ℕ) : (Shape ws k ∧ Refl (BelowR Fct c) ws.dropLast c k) ↔
      (Shape (ws.map f) k ∧ Refl (BelowR Fct (f c)) (ws.map f).dropLast (f c) k) := by
  rw [(keeps_of_mono mono ws).shape (fun _ h => h) k, ← List.map_dropLast]
  exact and_congr Iff.rfl ⟨refl_fwd mono cl ih, refl_bwd mono cl ih⟩

theorem basic_iff (mono : StrictMono f) (cl : ClosedI f) {c : α} (ih : IH f c) (zs : List α)
    (l : ℕ) : Basic (BelowR Fct c) c zs l ↔ Basic (BelowR Fct (f c)) (f c) (zs.map f) l := by
  constructor
  · rintro ⟨sh, r, ptr⟩
    have g := (good_iff mono cl ih zs l).mp ⟨sh, r⟩
    refine ⟨g.1, g.2, fun e1 e2 => ?_⟩
    rw [← List.map_drop]
    exact (good_iff mono cl ih (zs.drop 3) 1).mp (ptr e1 (by simpa using e2))
  · rintro ⟨sh, r, ptr⟩
    have g := (good_iff mono cl ih zs l).mpr ⟨sh, r⟩
    refine ⟨g.1, g.2, fun e1 e2 => (good_iff mono cl ih (zs.drop 3) 1).mpr ?_⟩
    have p := ptr e1 (by simp [e2])
    rw [← List.map_drop] at p
    exact p

theorem answer_low (mono : StrictMono f) {c : α} (ih : IH f c) (xs us ys : List α) (l : ℕ) :
    Answer (BelowR Fct c) xs l us ys ↔
      Answer (BelowR Fct (f c)) (xs.map f) l (us.map f) (ys.map f) := by
  rw [answer_iff, answer_iff, (keeps_of_mono mono (xs ++ ys)).place
    (fun x hx => List.mem_append_left _ hx) (fun x hx => List.mem_append_right _ hx) l]
  simp only [List.length_map, kList_map]
  exact and_congr Iff.rfl (forall₂_congr fun k _ => low_iff mono ih _ _)

theorem fact_bwd (mono : StrictMono f) (cl : ClosedI f) {c : α} (ih : IH f c) {zs : List α}
    {l : ℕ} (top : zs.getLast? = some c) (fb : Fct (zs.map f) l) : Fct zs l := by
  let G : Set (List α × ℕ) := {q | q.1.getLast? = some c ∧ Fct (q.1.map f) q.2}
  refine coinduct c G ?_ (zs, l) ⟨top, fb⟩
  intro q hq
  obtain ⟨ws, k⟩ := q
  obtain ⟨tp, fb'⟩ := hq
  change ws.getLast? = some c at tp
  change Fct (ws.map f) k at fb'
  obtain ⟨basicB, compB⟩ := fact_unfold (top_map tp) fb'
  refine ⟨tp, (basic_iff mono cl ih ws k).mpr basicB, ?_⟩
  intro suit us req
  change Suitable ws k at suit
  change ReqAt ws k us at req
  change ∃ ys, Answer (BelowR Fct c) ws k us ys ∧ (fList ws us ys k, k + us.length) ∈ G
  have suit' : Suitable (ws.map f) k := by simpa [Suitable] using suit
  have req' : ReqAt (ws.map f) k (us.map f) :=
    ((keeps_of_mono mono (ws ++ us)).reqAt (fun x hx => List.mem_append_left _ hx)
      (fun x hx => List.mem_append_right _ hx) k).mpr req
  have ex := compB suit' _ req'
  rw [List.length_map] at ex
  obtain ⟨ys, ans, fl⟩ := cl.ans ws us c k tp suit ex
  refine ⟨ys, (answer_low mono ih ws us ys k).mpr ans, fList_top suit tp, ?_⟩
  change Fct ((fList ws us ys k).map f) (k + us.length)
  rw [← fList_map]
  exact fl

theorem fact_fwd_aux (mono : StrictMono f) (cl : ClosedI f) {c : α} (ih : IH f c) :
    ∀ (ρ : Ordinal.{v}) (zs : List α) (l : ℕ), zs.getLast? = some c →
      (zs.map f, l) ∈ S (f c) → rank (f c) (zs.map f, l) = ρ → ¬ Fct zs l := by
  intro ρ
  induction ρ using WellFoundedLT.induction with
  | ind ρ ihρ =>
    intro zs l tp inS hr fa
    obtain ⟨basicA, compA⟩ := fact_unfold tp fa
    have basicB := (basic_iff mono cl ih zs l).mp basicA
    obtain ⟨suit', req', win⟩ := choice_spec inS basicB
    obtain ⟨us, eus⟩ := cl.req zs c l tp inS basicB
    rw [← eus] at req' win
    have suit : Suitable zs l := by simpa [Suitable] using suit'
    have req : ReqAt zs l us :=
      ((keeps_of_mono mono (zs ++ us)).reqAt (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx) l).mp req'
    obtain ⟨ys, ans, fl⟩ := compA suit us req
    have w := win (ys.map f) ((answer_low mono ih zs us ys l).mp ans)
    rw [fList_map, List.length_map] at w
    exact ihρ _ (hr ▸ w.2) (fList zs us ys l) (l + us.length) (fList_top suit tp) w.1 rfl fl

theorem fact_fwd (mono : StrictMono f) (cl : ClosedI f) {c : α} (ih : IH f c) {zs : List α}
    {l : ℕ} (top : zs.getLast? = some c) (fa : Fct zs l) : Fct (zs.map f) l := by
  by_contra nb
  have inS : (zs.map f, l) ∈ S (f c) := by
    by_contra out
    exact nb (fact_of_not_mem (top_map top) out)
  exact fact_fwd_aux mono cl ih _ zs l top inS rfl fa

/-- **Facts are the same along a closed map.** -/
theorem fact_closed (mono : StrictMono f) (cl : ClosedI f) :
    ∀ (c : α) (zs : List α) (l : ℕ), zs.getLast? = some c → (Fct zs l ↔ Fct (zs.map f) l) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro zs l top
    exact ⟨fact_fwd mono cl ih top, fact_bwd mono cl ih top⟩

theorem fact_closed' (mono : StrictMono f) (cl : ClosedI f) (zs : List α) (l : ℕ) :
    Fct zs l ↔ Fct (zs.map f) l := by
  cases hl : zs.getLast? with
  | none =>
    have e : zs = [] := List.getLast?_eq_none_iff.mp hl
    subst e
    constructor <;> intro fa <;> exact absurd fa (not_fact_nil l)
  | some c => exact fact_closed mono cl c zs l hl

end LogicUnity.CrossRepo.ImageInvariance

#print axioms LogicUnity.CrossRepo.ImageInvariance.fact_closed

-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightPalette; 133 of 150 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import Alexander313.Carlson.FiniteOrderMaps
import LogicUnity.CrossRepo.DotAnswerCoreWallRelative

/-! # DotWilkenHeightPalette

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`cofinal_palette_fibre`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Classical Ordinal

open RnCarlson2016Part1Sec2

open DotAnswerCoreWall (O BinaryRow Cover Cof)

open Alexander313.Carlson (card_image_of_mono orderEmbOfFin_image)

private abbrev Colour (K : Finset O) (n : ℕ) :=
  (Fin (n+1)) × (Fin n → K → Bool) × (Fin n → Fin n → Bool) ×
    (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)

private noncomputable def atSlot (F : Finset O) (i : ℕ) : O :=
  if h : i<F.card then F.orderEmbOfFin rfl ⟨i,h⟩ else 0

private noncomputable def colour (ρ : O) (r s : BinaryRow) (K : Finset O) (n : ℕ)
    (F : Finset O) : Colour K n :=
  (⟨min F.card n,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩,
   fun i j => decide (rem ρ (atSlot F i) = j.1),
   fun i j => decide (fOp ρ 0 (atSlot F i) = atSlot F j),
   fun i j => decide (r (atSlot F i) (atSlot F j)),
   fun i j => decide (s (atSlot F i) (atSlot F j)))

private theorem slot_val (F : Finset O) (x : O) (hx : x∈F) :
    atSlot F ((F.orderIsoOfFin rfl).symm ⟨x,hx⟩).val = x := by
  simp only [atSlot,dif_pos ((F.orderIsoOfFin rfl).symm ⟨x,hx⟩).isLt,Fin.eta]
  exact congrArg Subtype.val ((F.orderIsoOfFin rfl).apply_symm_apply ⟨x,hx⟩)

private theorem coloured_cover {ρ : O} (hp : 0<ρ) {r s : BinaryRow} {K : Finset O}
    {n : ℕ} {X Y Z : Finset O}
    (hb : (X∪Y).card≤n) (hc : (X∪Z).card≤n)
    (h : colour ρ r s K n (X∪Y)=colour ρ r s K n (X∪Z))
    (inK : ∀ x∈X∪Y,rem ρ x∈K)
    (cl : IsRhoClosed ρ (↑(X∪Y) : Set O))
    (ls : ∀ x∈X,∀ y∈Y,x<y) (lt : ∀ x∈X,∀ z∈Z,x<z) :
    ∃ f : O→O, Cover ρ r s X Y f ∧ ∀ y∈Y,f y∈Z := by
  let F := X∪Y
  let G := X∪Z
  have card : F.card=G.card := by
    have e := congrArg (fun c : Colour K n=>c.1.val) h
    simpa only [colour,Nat.min_eq_left hb,Nat.min_eq_left hc] using e
  let e := (F.orderIsoOfFin rfl).symm.trans (G.orderIsoOfFin card.symm)
  let f : O→O := fun x=>if hx:x∈F then (e ⟨x,hx⟩).val else x
  have fx (x : O) (hx : x∈F) : f x=(e ⟨x,hx⟩).val := dif_pos hx
  have inG (x : O) (hx : x∈F) : f x∈G := fx x hx ▸ (e ⟨x,hx⟩).2
  have onto (z : O) (hz : z∈G) : ∃ x∈F,f x=z := by
    refine ⟨(e.symm ⟨z,hz⟩).val,(e.symm ⟨z,hz⟩).2,?_⟩
    rw [fx]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  have mono : StrictMonoOn f (↑F : Set O) := by
    intro x hx y hy xy
    rw [fx x hx, fx y hy]
    exact e.strictMono (show (⟨x,hx⟩ : F)<⟨y,hy⟩ from xy)
  let ix (x : O) (hx : x∈F) : Fin n :=
    ⟨((F.orderIsoOfFin rfl).symm ⟨x,hx⟩).1,
      ((F.orderIsoOfFin rfl).symm ⟨x,hx⟩).2.trans_le hb⟩
  have atF (x : O) (hx : x∈F) : atSlot F (ix x hx).val=x := slot_val F x hx
  have atG (x : O) (hx : x∈F) : atSlot G (ix x hx).val=f x := by
    unfold atSlot
    rw [dif_pos (((F.orderIsoOfFin rfl).symm ⟨x,hx⟩).2.trans_le card.le),fx]
    rfl
  have rems (x : O) (hx : x∈F) : rem ρ x=rem ρ (f x) := by
    have p := congrArg (fun c:Colour K n=>c.2.1 (ix x hx) ⟨rem ρ x,inK x hx⟩) h
    change decide (rem ρ (atSlot F (ix x hx)) = rem ρ x) =
      decide (rem ρ (atSlot G (ix x hx)) = rem ρ x) at p
    rw [atF x hx,atG x hx] at p
    exact ((decide_eq_decide.mp p).mp rfl).symm
  have floor (x : O) (hx : x∈F) (y : O) (hy : y∈F) :
      (fOp ρ 0 x=y ↔ fOp ρ 0 (f x)=f y) := by
    have p := congrArg (fun c:Colour K n=>c.2.2.1 (ix x hx) (ix y hy)) h
    change decide (fOp ρ 0 (atSlot F (ix x hx)) = atSlot F (ix y hy)) =
      decide (fOp ρ 0 (atSlot G (ix x hx)) = atSlot G (ix y hy)) at p
    rwa [atF x hx,atF y hy,atG x hx,atG y hy,decide_eq_decide] at p
  have emb : IsRhoEmb ρ (↑F : Set O) f := by
    refine ⟨mono,?_⟩
    intro x hx y hy ξ hi
    have hxy := floor x hx y hy
    have hyx := floor y hy x hx
    rw [fOp_zero,fOp_zero] at hxy hyx
    rw [fOp_eq_iff_rem hp hi,fOp_eq_iff_rem hp hi]
    exact or_congr (and_congr (by rw [rems y hy]) (Eq.comm.trans (hyx.trans Eq.comm)))
      (and_congr (by rw [rems x hx]) (Eq.comm.trans (hxy.trans Eq.comm)))
  have imgX : X.image f=X := by
    have mf : StrictMonoOn f (↑X:Set O) := mono.mono (fun _ hx=>Finset.mem_union_left _ hx)
    have cardX := card_image_of_mono X f mf
    apply Finset.eq_of_subset_of_card_le _ cardX.ge
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    by_contra no
    have FZ := (Finset.mem_union.mp (inG x (Finset.mem_union_left _ hx))).resolve_left no
    have subset : X ⊆ X.image f := by
      intro p hp
      obtain ⟨w,hw,eq⟩ := onto p (Finset.mem_union_left _ hp)
      rcases Finset.mem_union.mp hw with hxw|hyw
      · exact Finset.mem_image.mpr ⟨w,hxw,eq⟩
      · exact False.elim (((mono (Finset.mem_union_left _ hx) hw (ls x hx w hyw)).trans_eq eq).not_gt
          (lt p hp (f x) FZ))
    exact no ((Finset.eq_of_subset_of_card_le subset cardX.le) ▸ Finset.mem_image_of_mem _ hx)
  have fix := Alexander313.Carlson.eqOn_of_strictMonoOn_image_eq
    (f:=f) (g:=id) (S:=X)
    (fun x hx y hy q=>mono (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) q)
    (fun _ _ _ _ q=>q) (by simpa using imgX)
  refine ⟨f,⟨⟨cl,emb,?_⟩,fix⟩,?_⟩
  · intro x hx y hy
    have u := congrArg (fun c:Colour K n=>c.2.2.2.1 (ix x hx) (ix y hy)) h
    have v := congrArg (fun c:Colour K n=>c.2.2.2.2 (ix x hx) (ix y hy)) h
    change decide (r (atSlot F (ix x hx)) (atSlot F (ix y hy))) =
      decide (r (atSlot G (ix x hx)) (atSlot G (ix y hy))) at u
    change decide (s (atSlot F (ix x hx)) (atSlot F (ix y hy))) =
      decide (s (atSlot G (ix x hx)) (atSlot G (ix y hy))) at v
    rw [atF x hx,atF y hy,atG x hx,atG y hy,decide_eq_decide] at u v
    exact ⟨u.mp,v.mp⟩
  · intro y hy
    apply (Finset.mem_union.mp (inG y (Finset.mem_union_right _ hy))).resolve_left
    intro fxX
    have bad := mono (Finset.mem_union_left _ fxX) (Finset.mem_union_right _ hy)
      (ls (f y) fxX y hy)
    rw [fix _ fxX] at bad
    exact bad.false

theorem cofinal_palette_fibre {ρ : O} (hp : 0<ρ) {r s : BinaryRow}
    {a : O} (ha : 0<a) {X K : Finset O} {n : ℕ} {B : Set (Finset O)}
    (hcof : ∀ u<a, ∃ Y∈B, ∀ y∈Y,u<y)
    (bounds : ∀ Y∈B, (X∪Y).card≤n ∧ (∀ y∈Y,y<a) ∧ (∀ x∈X,∀ y∈Y,x<y) ∧
      (∀ z∈X∪Y, rem ρ z∈K) ∧ IsRhoClosed ρ (↑(X∪Y):Set O)) :
    ∃ Y∈B, Cof ρ r s X Y a := by
  let C (i : Colour K n) (u : O) :=
    ∃ Y∈B, colour ρ r s K n (X∪Y)=i ∧ ∀ y∈Y,u<y
  letI := Fintype.ofFinite (Colour K n)
  have ex : ∃ i,∀ u<a,C i u := by
    by_contra h
    push Not at h
    choose d da hn using h
    have da' : Finset.univ.sup d<a := (Finset.sup_lt_iff ha).2 (fun x _=>da x)
    obtain ⟨Y,hY,gt⟩ := hcof _ da'
    let i := colour ρ r s K n (X∪Y)
    exact hn i ⟨Y,hY,rfl,fun y hy=>(Finset.le_sup (Finset.mem_univ i)).trans_lt (gt y hy)⟩
  obtain ⟨i,hi⟩ := ex
  obtain ⟨Y,hY,eY,_⟩ := hi 0 ha
  refine ⟨Y,hY,?_⟩
  intro u ua
  obtain ⟨Z,hZ,eZ,hgt⟩ := hi u ua
  obtain ⟨f,hf,hz⟩ := coloured_cover hp (bounds Y hY).1 (bounds Z hZ).1
    (eY.trans eZ.symm) (bounds Y hY).2.2.2.1 (bounds Y hY).2.2.2.2
    (bounds Y hY).2.2.1 (bounds Z hZ).2.2.1
  exact ⟨f,hf,fun y hy=>⟨hgt _ (hz y hy),(bounds Z hZ).2.1 _ (hz y hy)⟩⟩

end LogicUnity.CrossRepo.DotWilkenHeight

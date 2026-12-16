import LogicUnity.CrossRepo.RnEncoderRawBLP
import LogicUnity.CrossRepo.RnKruskalCover
import LogicUnity.CrossRepo.RnBeyondCore

namespace LogicUnity.CrossRepo.RnFiniteCoverDispatch

open Ordinal OriginalProblems.Patterns
open RnKruskalCover RnCorrespondenceCap

/-- Fields of the source code relevant to a covering into a target of size N.
The numeric code itself is not bounded because irrelevant bits can vary. -/
abbrev Profile (N : ℕ) :=
  Fin (N+1) × (Fin 2 → Fin N → Fin N → Bool)

def profile (N c : ℕ) (h : size c ≤ N) : Profile N :=
  (⟨size c, Nat.lt_succ_of_le h⟩, fun r i j => c.unpair.2.testBit (Nat.pair (r.val+1) (Nat.pair i.val j.val)))

theorem cover_size {c d : ℕ} (h : CodeCovers c d) : size c ≤ size d := by
  obtain ⟨g,hmono,_⟩ := h
  have hh := Fintype.card_le_of_injective g hmono.injective
  change Fintype.card (Fin (size c)) ≤ Fintype.card (Fin (size d)) at hh
  simpa only [Fintype.card_fin] using hh

theorem profiles_cover {N c d : ℕ} (hc : size c ≤ N) (hd : size d ≤ N)
    (h : profile N c hc = profile N d hd) : CodeCovers c d := by
  have sz : size c = size d := congrArg (fun p : Profile N => p.1.val) h
  refine codeCovers_of id (by simpa only [id,sz] using fun i hi => hi) ?_ ?_
  · intro i j lt _; exact lt
  · intro r hr i hi j hj hcij
    have hr1 : 0 < r := by omega
    let ri : Fin 2 := ⟨r-1,by omega⟩
    have re : ri.val+1 = r := by simp [ri]; omega
    have eq := congrArg (fun p : Profile N => p.2 ri
      ⟨i,hi.trans_le hc⟩ ⟨j,hj.trans_le hc⟩) h
    change c.unpair.2.testBit (Nat.pair (ri.val+1) (Nat.pair i j)) =
      d.unpair.2.testBit (Nat.pair (ri.val+1) (Nat.pair i j)) at eq
    rw [re] at eq
    have hr0 : r ≠ 0 := by omega
    simpa only [rel,if_neg hr0,id_eq,←eq] using hcij

theorem equal_of_profiles {rows : Rows} {N c d : ℕ} {α β : Ord}
    (hc : pattern 2 c) (hd : pattern 2 d) (cb : size c ≤ N) (db : size d ≤ N)
    (h : profile N c cb = profile N d db)
    (ha : valueIs rows 2 c α) (hb : valueIs rows 2 d β) : α = β :=
  le_antisymm
    (value_le_of_codeCovers hc.1 (profiles_cover cb db h) ha hb)
    (value_le_of_codeCovers hd.1 (profiles_cover db cb h.symm) hb ha)

/-- Even allowing arbitrary representatives, one finite target can
never dispatch an infinite fan with distinct canonical values. -/
theorem no_infinite_distinct_cover_fan {rows : Rows} {D : ℕ} {a : ℕ → Ord}
    (distinct : Function.Injective a)
    (fan : ∀ i, ∃ c, pattern 2 c ∧ valueIs rows 2 c (a i) ∧ CodeCovers c D) : False := by
  classical
  choose c hc hv covers using fan
  let F (i : ℕ) := profile (size D) (c i) (cover_size (covers i))
  have hi : Function.Injective F := by
    intro i j eq
    exact distinct (equal_of_profiles (hc i) (hc j) _ _ eq (hv i) (hv j))
  letI : Finite ℕ := Finite.of_injective F hi
  exact not_finite ℕ

open Proofs.N61
open RnSerialCalibration RnKappaIndex RnAnFamily RnBeyondCore

/-- Pull back both actual rows along an increasing finite chart. -/
noncomputable def induced (rows : Rows) (S : Finset Ord) : ℕ := by
  classical
  exact encodeMatrix 2 S.card (fun r i j =>
    if hi : i < S.card then
      if hj : j < S.card then decide (rows r (S.orderEmbOfFin rfl ⟨i,hi⟩) (S.orderEmbOfFin rfl ⟨j,hj⟩))
      else false
    else false)

theorem induced_size (rows : Rows) (S : Finset Ord) : size (induced rows S) = S.card := by
  unfold induced
  exact size_encodeMatrix _ _ _

noncomputable def chart (rows : Rows) (S : Finset Ord) (i : Fin (size (induced rows S))) : Ord :=
  S.orderEmbOfFin (induced_size rows S).symm i

theorem chart_mono (rows : Rows) (S : Finset Ord) : StrictMono (chart rows S) :=
  (S.orderEmbOfFin (induced_size rows S).symm).strictMono

theorem chart_mem (rows : Rows) (S : Finset Ord) (i : Fin (size (induced rows S))) :
    chart rows S i ∈ S := Finset.orderEmbOfFin_mem S (induced_size rows S).symm i

theorem chart_onto (rows : Rows) (S : Finset Ord) {x : Ord} (hx : x ∈ S) :
    ∃ i, chart rows S i = x := by
  let i := (S.orderIsoOfFin (induced_size rows S).symm).symm ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val ((S.orderIsoOfFin (induced_size rows S).symm).apply_symm_apply ⟨x,hx⟩)⟩

theorem induced_rel {rows : Rows} (hR : presents (· ≤ 2) false rows) (S : Finset Ord)
    {r : ℕ} (hr : r ≤ 2) (i j : Fin (size (induced rows S))) :
    rel (induced rows S) r i j ↔ rows r (chart rows S i) (chart rows S j) := by
  classical
  by_cases hz : r = 0
  · subst r
    rw [hR.1]
    change (if (0 : ℕ) = 0 then i.val ≤ j.val else _) ↔ _
    rw [if_pos rfl]
    exact (chart_mono rows S).le_iff_le.symm
  · have hi : i.val < S.card := induced_size rows S ▸ i.isLt
    have hj : j.val < S.card := induced_size rows S ▸ j.isLt
    unfold induced
    rw [rel_encodeMatrix _ _ _ (Nat.pos_of_ne_zero hz) hr hi hj]
    simp only [dif_pos hi,dif_pos hj,decide_eq_true_eq]
    rfl

theorem induced_pattern {rows : Rows} (hR : presents (· ≤ 2) false rows) (S : Finset Ord)
    (hS : S.Nonempty) : pattern 2 (induced rows S) := by
  have H : 0 < size (induced rows S) := (induced_size rows S).symm ▸ Finset.card_pos.2 hS
  refine ⟨H,?_⟩
  intro k hk x hx y hy z hz
  let a := chart rows S ⟨x,hx⟩
  let b := chart rows S ⟨y,hy⟩
  let c := chart rows S ⟨z,hz⟩
  have hxy (r : ℕ) (hr : r ≤ 2) :
      rel (induced rows S) r x y ↔ rows r a b := induced_rel hR S hr ⟨x,hx⟩ ⟨y,hy⟩
  have hxz (r : ℕ) (hr : r ≤ 2) :
      rel (induced rows S) r x z ↔ rows r a c := induced_rel hR S hr ⟨x,hx⟩ ⟨z,hz⟩
  have hyz (r : ℕ) (hr : r ≤ 2) :
      rel (induced rows S) r y z ↔ rows r b c := induced_rel hR S hr ⟨y,hy⟩ ⟨z,hz⟩
  have hxx : rel (induced rows S) (k+1) x x :=
    (induced_rel hR S (show k+1 ≤ 2 by omega) ⟨x,hx⟩ ⟨x,hx⟩).2
      (rows_refl hR (by omega) (by omega) a)
  refine ⟨hxx,?_,?_,?_⟩
  · intro hr
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · apply (hxy 0 (by decide)).2
      exact (hR.1 _ _).2 (((hR.2 1 (by decide) (by decide) a b).1 ((hxy 1 (by decide)).1 hr)).1)
    · exact (hxy 1 (by decide)).2 (rows2_rows1 hR ((hxy 2 le_rfl).1 hr))
  · intro xy yz
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact (hxz 1 (by decide)).2 (rows1_trans hR ((hxy 1 (by decide)).1 xy) ((hyz 1 (by decide)).1 yz))
    · exact (hxz 2 le_rfl).2 (rows2_trans hR ((hxy 2 le_rfl).1 xy) ((hyz 2 le_rfl).1 yz))
  · intro xy yz xz
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact (hxy 1 (by decide)).2 (rows1_between hR ((hR.1 _ _).1 ((hxy 0 (by decide)).1 xy))
        ((hR.1 _ _).1 ((hyz 0 (by decide)).1 yz)) ((hxz 1 (by decide)).1 xz))
    · exact (hxy 2 le_rfl).2 (RnAllRowCore313.rowTwo_between_of_rowOne hR
        (by decide) le_rfl ((hxz 2 le_rfl).1 xz) ((hyz 1 (by decide)).1 yz)
        (((hR.2 1 (by decide) (by decide) a b).1 ((hxy 1 (by decide)).1 xy)).1)
        (((hR.2 1 (by decide) (by decide) b c).1 ((hyz 1 (by decide)).1 yz)).1))

theorem into_induced {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (S : Finset Ord) {c : ℕ} {f : Fin (size c) → Ord}
    (hf : covers rows 2 c f) (hS : ∀ j, f j ∈ S) : CodeCovers c (induced rows S) := by
  let g (j : Fin (size c)) :=
    (S.orderIsoOfFin (induced_size rows S).symm).symm ⟨f j,hS j⟩
  have hg (j) : chart rows S (g j) = f j :=
    congrArg Subtype.val ((S.orderIsoOfFin (induced_size rows S).symm).apply_symm_apply ⟨f j,hS j⟩)
  refine ⟨g, ?_,?_⟩
  · intro i j l
    exact (chart_mono rows S).lt_iff_lt.1 (by rw [hg,hg]; exact hf.1 l)
  · intro k hk i j rel
    have hn : k ≤ 2 := by omega
    apply (induced_rel hR S hn (g i) (g j)).2
    rw [hg,hg]
    exact hf.2 k hn i j rel

/-- Amalgamate any given finite family below the chosen parent
endpoint. It may enlarge the parent's code but cannot change its
least maximum. -/
theorem finite_cover_dispatch {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {D : ℕ} {δ : Ord} (hD : pattern 2 D) (vD : valueIs rows 2 D δ)
    {I : Type*} [Fintype I] (c : I → ℕ) (a : I → Ord)
    (hv : ∀ i, valueIs rows 2 (c i) (a i))
    (hbound : ∀ i, a i ≤ δ) :
    ∃ G, pattern 2 G ∧ valueIs rows 2 G δ ∧ CodeCovers D G ∧
      ∀ i, CodeCovers (c i) G := by
  classical
  obtain ⟨f,hf,top⟩ := vD.1
  have ex (i : I) := (hv i).1
  choose g hg tops using ex
  let S := Finset.univ.image f ∪ Finset.univ.biUnion (fun i => Finset.univ.image (g i))
  have memD (j) : f j ∈ S := by simp [S]
  have memC (i j) : g i j ∈ S := by
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨i,Finset.mem_univ _,Finset.mem_image.2 ⟨j,Finset.mem_univ _,rfl⟩⟩)
  obtain ⟨j,hj⟩ := top.1
  have memTop : δ ∈ S := hj ▸ memD j
  have ubS : ∀ y ∈ S, y ≤ δ := by
    intro y hy
    rcases Finset.mem_union.1 hy with h|h
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 h
      exact top.2 ⟨k,rfl⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.1 h
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hi
      exact ((tops i).2 ⟨k,rfl⟩).trans (hbound i)
  let G := induced rows S
  have pG : pattern 2 G := induced_pattern hR S ⟨δ,memTop⟩
  have dG : CodeCovers D G := into_induced hR S hf memD
  have vG := (RnCoreConverse313.signed_comparison hR).1 G pG
  have low : δ ≤ RnCarlson313.value G := value_le_of_codeCovers hD.1 dG vD vG
  have up : RnCarlson313.value G ≤ δ := by
    apply vG.2
    refine ⟨chart rows S,⟨chart_mono rows S,?_⟩,⟨chart_onto rows S memTop,?_⟩⟩
    · intro r hr i j h
      exact (induced_rel hR S hr i j).1 h
    · rintro y ⟨i,rfl⟩
      exact ubS _ (chart_mem rows S i)
  exact ⟨G,pG,(le_antisymm up low) ▸ vG,dG,fun i => into_induced hR S (hg i) (memC i)⟩

theorem codeCover_trans {A B C : ℕ} (h : CodeCovers A B) (k : CodeCovers B C) :
    CodeCovers A C := by
  obtain ⟨f,hf,ha⟩ := h
  obtain ⟨g,hg,hb⟩ := k
  exact ⟨g ∘ f,hg.comp hf,fun r hr i j h => hb r hr _ _ (ha r hr i j h)⟩

/-- Exact simultaneous-cover criterion with prescribed representatives.
Size is the only uniformity condition beyond the value ceiling. -/
theorem uniform_dispatch_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {D : ℕ} {δ : Ord} (hD : pattern 2 D) (vD : valueIs rows 2 D δ)
    {I : Type*} (c : I → ℕ) (a : I → Ord)
    (hc : ∀ i, pattern 2 (c i)) (hv : ∀ i, valueIs rows 2 (c i) (a i)) :
    (∃ G, pattern 2 G ∧ valueIs rows 2 G δ ∧ CodeCovers D G ∧ ∀ i, CodeCovers (c i) G) ↔
      (∀ i, a i ≤ δ) ∧ ∃ N, ∀ i, size (c i) ≤ N := by
  constructor
  · rintro ⟨G,_,vG,_,go⟩
    exact ⟨fun i => value_le_of_codeCovers (hc i).1 (go i) (hv i) vG,
      size G, fun i => cover_size (go i)⟩
  · rintro ⟨ub,N,bound⟩
    classical
    let F (i : I) := profile N (c i) (bound i)
    let J := Set.range F
    letI : Fintype J := Fintype.ofFinite J
    let chooseI (j : J) : I := Classical.choose j.2
    have he (j : J) : F (chooseI j) = j.val := Classical.choose_spec j.2
    obtain ⟨G,pG,vG,dG,go⟩ := finite_cover_dispatch hR hD vD (c ∘ chooseI)
      (a ∘ chooseI) (fun j => hv (chooseI j)) (fun j => ub (chooseI j))
    refine ⟨G,pG,vG,dG,fun i => ?_⟩
    let j : J := ⟨F i,⟨i,rfl⟩⟩
    exact codeCover_trans (profiles_cover (bound i) (bound (chooseI j)) (he j).symm) (go j)

/-- A countable fan admits a nested covering sequence of finite representatives
of the same parent value. The previous parent code is retained by covering. -/
theorem directed_dispatch {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {D : ℕ} {δ : Ord} (hD : pattern 2 D) (vD : valueIs rows 2 D δ)
    (c : ℕ → ℕ) (a : ℕ → Ord)
    (hv : ∀ i, valueIs rows 2 (c i) (a i)) (ha : ∀ i, a i ≤ δ) :
    ∃ G : ℕ → ℕ, G 0 = D ∧ (∀ i, pattern 2 (G i) ∧ valueIs rows 2 (G i) δ) ∧
      ∀ i, CodeCovers (G i) (G (i+1)) ∧ CodeCovers (c i) (G (i+1)) := by
  classical
  let Carrier := {d : ℕ // pattern 2 d ∧ valueIs rows 2 d δ}
  have out (i : ℕ) (d : Carrier) :
      ∃ e : Carrier, CodeCovers d.val e.val ∧ CodeCovers (c i) e.val := by
    obtain ⟨e,hp,hv',hde,hce⟩ := finite_cover_dispatch hR d.2.1 d.2.2
      (fun _ : Unit => c i) (fun _ : Unit => a i) (fun _ => hv i) (fun _ => ha i)
    exact ⟨⟨e,hp,hv'⟩,hde,hce ()⟩
  choose step spec using out
  let trace (i : ℕ) : Carrier := Nat.rec ⟨D,hD,vD⟩ step i
  exact ⟨fun i => (trace i).1,rfl,fun i => (trace i).2,fun i => spec i (trace i)⟩

open RnEncoderRawBLP RnEncoderCore
open LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- Strictly increasing raw limit children cannot be serviced by one
finite representative, no matter how child representatives are chosen. -/
theorem raw_fan_no_fixed_dispatch {rows : Rows} {D : ℕ}
    {q : ℕ → Pat} {f : ℕ → Ord} (ranks : ∀ i, HasRankRaw (q i) (f i))
    (h : ∀ i, f i < canonicalAnswer 2) (strict : StrictMono f)
    (fan : ∀ i, ∃ c, pattern 2 c ∧
      valueIs rows 2 c (rawEncoder 2 (q i) (f i) (ranks i) (h i)).val ∧ CodeCovers c D) : False := by
  apply no_infinite_distinct_cover_fan (D := D) (a := fun i =>
    (rawEncoder 2 (q i) (f i) (ranks i) (h i)).val) _ fan
  apply StrictMono.injective
  intro a b ab
  exact (rawEncoder_lt_iff (ranks a) (ranks b) (h a) (h b)).2 (strict ab)

/-- No maximum, rather than a particular strict enumeration, is all
the limit obstruction uses. -/
theorem raw_noMax_fan_no_fixed_dispatch {rows : Rows} {D : ℕ}
    {q : ℕ → Pat} {f : ℕ → Ord} (ranks : ∀ i, HasRankRaw (q i) (f i))
    (h : ∀ i, f i < canonicalAnswer 2) (noMax : ∀ i, ∃ j, f i < f j)
    (fan : ∀ i, ∃ c, pattern 2 c ∧
      valueIs rows 2 c (rawEncoder 2 (q i) (f i) (ranks i) (h i)).val ∧ CodeCovers c D) : False := by
  classical
  choose next hn using noMax
  let idx : ℕ → ℕ := fun i => Nat.rec 0 (fun _ j => next j) i
  have strict : StrictMono (fun i => f (idx i)) :=
    strictMono_nat_of_lt_succ (fun i => hn (idx i))
  exact raw_fan_no_fixed_dispatch (q := q ∘ idx) (f := f ∘ idx)
    (fun i => ranks (idx i)) (fun i => h (idx i)) strict (fun i => fan (idx i))

end LogicUnity.CrossRepo.RnFiniteCoverDispatch

#print axioms LogicUnity.CrossRepo.RnFiniteCoverDispatch.no_infinite_distinct_cover_fan
#print axioms LogicUnity.CrossRepo.RnFiniteCoverDispatch.finite_cover_dispatch
#print axioms LogicUnity.CrossRepo.RnFiniteCoverDispatch.uniform_dispatch_iff
#print axioms LogicUnity.CrossRepo.RnFiniteCoverDispatch.raw_fan_no_fixed_dispatch
#print axioms LogicUnity.CrossRepo.RnFiniteCoverDispatch.directed_dispatch
#print axioms LogicUnity.CrossRepo.RnFiniteCoverDispatch.raw_noMax_fan_no_fixed_dispatch


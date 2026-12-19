import LogicUnity.CrossRepo.MixedIterUlt

/-!
# Least finite supports for the iterated ultrapower

If a class has one name on F and another on G, we may erase any index of F
outside G. At a fixed earlier prefix, choose one value for that index whose
section agrees with the name on a large set of tails. Choosing by the first
name alone prevents reintroducing any dependence on G outside F.
-/

namespace LogicUnity.CrossRepo.MixedIter

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds (nonempty_of_normalMeasure)
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

/-- Updating an unquantified parameter commutes with all the quantifiers. -/
theorem Q_update (i : I) (v : Ω) (T : Set (I → Ω)) :
    ∀ (L : List I), i ∉ L → ∀ b,
      Q S L {s | update s i v ∈ T} b ↔ Q S L T (update b i v)
  | [], _, _ => Iff.rfl
  | j :: L, h, b => by
    have ne : j ≠ i := fun e => h (List.mem_cons.mpr (.inl e.symm))
    have hn : i ∉ L := fun m => h (List.mem_cons_of_mem _ m)
    simp only [Q]
    have e : {x | Q S L {s | update s i v ∈ T} (update b j x)} =
        {x | Q S L T (update (update b i v) j x)} := by
      ext x
      exact (Q_update i v T L hn (update b j x)).trans (by rw [Function.update_comm ne]; rfl)
    rw [e]

/-- A witness to equality with an i-independent name gives a constant section
at this prefix. Its value may depend on the prefix but never on the tail. -/
theorem Q_section (f g : Fn I Ω) {i : I} (ig : i ∉ g.F) (L : List I) (il : i ∉ L)
    (b : I → Ω) (h : Q S (i :: L) {t | f.f t = g.f t} b) :
    ∃ v : Ω, Q S (i :: L) {t | f.f t = f.f (update t i v)} b := by
  obtain ⟨v,hv⟩ := (S i).U.nonempty_of_mem h
  have q : Q S (i :: L) {t | f.f (update t i v) = g.f t} b := by
    refine Filter.mem_of_superset Filter.univ_mem fun x _ => ?_
    have a := (Q_update S i v {s | f.f s = g.f s} L il (update b i x)).mpr
      (by rw [Function.update_idem]; exact hv)
    refine Q_mono S L ?_ _ a
    intro s (e : f.f (update s i v) = g.f (update s i v))
    refine e.trans (g.sup _ _ fun j m => ?_)
    exact Function.update_of_ne (fun w : j = i => ig (w ▸ m)) _ _
  exact ⟨v,Q_mono S _ (fun _ e => Eq.trans e.1 (Eq.symm e.2)) _ (Q_inter S _ _ h q)⟩

theorem erase_index {f g : Fn I Ω} (e : mk S f = mk S g) {i : I}
    (hi : i ∈ f.F) (ig : i ∉ g.F) :
    ∃ a : Fn I Ω, mk S a = mk S f ∧ a.F = f.F.erase i := by
  haveI : Nonempty Ω := nonempty_of_normalMeasure (S i)
  let K := f.F ∪ g.F
  let L := (srt K).filter (i < ·)
  let A := (srt K).filter (· < i)
  have sp : srt K = A ++ i :: L :=
    split_at (srt_pairwise K) (mem_srt.mpr (Finset.mem_union_left _ hi))
  have il : i ∉ L := fun m => lt_irrefl i (by simpa using (List.mem_filter.mp m).2)
  let pick := fun b => Classical.epsilon fun v =>
    Q S (i :: L) {t | f.f t = f.f (update t i v)} b
  have pick_eq (s t : I → Ω) (h : ∀ j ∈ f.F, j ∉ i :: L → s j = t j) : pick s = pick t := by
    apply congrArg (Classical.epsilon (α := Ω))
    funext v
    have u : Sup f.F {b | f.f b = f.f (update b i v)} := by
      intro a b z (ha : f.f a = f.f (update a i v))
      have eq : f.f (update a i v) = f.f (update b i v) := by
        refine f.sup _ _ fun j hj => ?_
        by_cases ji : j = i
        · simp [ji]
        · simpa [Function.update_of_ne ji] using z j hj
      exact (f.sup _ _ z).symm.trans (ha.trans eq)
    exact propext ⟨Q_cong S u _ _ _ h, Q_cong S u _ _ _ fun j hj n => (h j hj n).symm⟩
  let a : Fn I Ω := ⟨fun s => f.f (update s i (pick s)),f.F.erase i,by
    intro s t z
    have w := pick_eq s t fun j hj n =>
      z j (Finset.mem_erase.mpr ⟨fun h => n (List.mem_cons.mpr (.inl h)),hj⟩)
    refine f.sup _ _ fun j hj => ?_
    by_cases ji : j = i
    · simp [ji,w]
    · simpa [Function.update_of_ne ji] using z j (Finset.mem_erase.mpr ⟨ji,hj⟩)⟩
  refine ⟨a,Eq.symm ((mk_eq S).mpr ?_),rfl⟩
  have sa : Sup K {t | f.f t = a.f t} :=
    (sup_rel (· = ·) f a).mono (Finset.union_subset
      (Finset.subset_union_left) (Finset.Subset.trans (Finset.erase_subset _ _) Finset.subset_union_left))
  refine ae_of_sup sa fun b => ?_
  have hb : Q S (srt K) {t | f.f t = g.f t} b :=
    ((mk_eq S).mp e).at (sup_rel (· = ·) f g) b
  rw [sp, Q_append] at hb ⊢
  refine Q_mono S _ ?_ _ hb
  intro s (hs : Q S (i :: L) {t | f.f t = g.f t} s)
  have v : Q S (i :: L) {t | f.f t = f.f (update t i (pick s))} s :=
    Classical.epsilon_spec (Q_section S f g ig L il s hs)
  refine Q_mono S (i :: L) ?_ s (Q_fix S _ _ _ v)
  rintro t ⟨ht,fix⟩
  change f.f t = f.f (update t i (pick t))
  rw [pick_eq t s fun j _ n => fix j n]
  exact ht

/-- There is a single representative whose support is contained in that of
every other representative, including when the index order is empty. -/
theorem least_name (p : Ult S) :
    ∃ a : Fn I Ω, mk S a = p ∧ ∀ g, mk S g = p → a.F ⊆ g.F := by
  classical
  have ex : ∃ n, ∃ a : Fn I Ω, mk S a = p ∧ a.F.card = n :=
    ⟨_,out S p,mk_out S p,rfl⟩
  obtain ⟨a,ha,ca⟩ := Nat.find_spec ex
  refine ⟨a,ha,fun g hg i hi => ?_⟩
  by_contra ig
  obtain ⟨b,hb,cb⟩ := erase_index S (ha.trans hg.symm) hi ig
  have le : Nat.find ex ≤ b.F.card := Nat.find_min' ex ⟨b,hb.trans ha,rfl⟩
  rw [←ca,cb] at le
  exact (Finset.card_erase_lt_of_mem hi).not_ge le

noncomputable def name (p : Ult S) := (least_name S p).choose
noncomputable def support (p : Ult S) := (name S p).F

theorem mk_name (p : Ult S) : mk S (name S p) = p := (least_name S p).choose_spec.1

theorem support_mk (f : Fn I Ω) : support S (mk S f) ⊆ f.F :=
  (least_name S (mk S f)).choose_spec.2 f rfl

def Supports (p : Ult S) (F : Finset I) := ∃ f : Fn I Ω, mk S f = p ∧ f.F ⊆ F

theorem supports_iff {p : Ult S} {F : Finset I} : Supports S p F ↔ support S p ⊆ F := by
  constructor
  · rintro ⟨g,rfl,hg⟩
    exact (support_mk S g).trans hg
  · exact fun h => ⟨name S p,mk_name S p,h⟩

theorem supports_inter {p : Ult S} {F G : Finset I} :
    Supports S p (F ∩ G) ↔ Supports S p F ∧ Supports S p G := by
  simp only [supports_iff,Finset.subset_inter_iff]

theorem support_empty (p : Ult S) : support S p = ∅ ↔ ∃ c, p = konst S c := by
  constructor
  · intro e
    exact ⟨_, (mk_name S p).symm.trans (mk_empty S (g := name S p) e)⟩
  · rintro ⟨c,rfl⟩
    exact Finset.subset_empty.mp (support_mk S ⟨fun _ => c,∅,fun _ _ _ => rfl⟩)

/-- The seeds cut out exactly the lower support segments. -/
theorem lt_seed_iff (p : Ult S) (i : I) :
    p < seed S i ↔ ∀ j ∈ support S p, j < i := by
  constructor
  · intro h
    obtain ⟨a,rfl,ha⟩ := below_seed S h
    exact fun j hj => ha j (support_mk S a hj)
  · intro h
    exact (mk_name S p) ▸ (lt_seed_of_sup S (g := name S p) h)

theorem support_seed (i : I) : support S (seed S i) = {i} := by
  have sub : support S (seed S i) ⊆ {i} :=
    support_mk S ⟨fun s => s i,{i},fun _ _ a => a i (Finset.mem_singleton_self i)⟩
  refine Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr ?_)
  by_contra m
  exact lt_irrefl _ ((lt_seed_iff S (seed S i) i).mpr fun j hj =>
    False.elim (m ((Finset.mem_singleton.mp (sub hj)) ▸ hj)))

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.erase_index
#print axioms LogicUnity.CrossRepo.MixedIter.least_name
#print axioms LogicUnity.CrossRepo.MixedIter.supports_inter
#print axioms LogicUnity.CrossRepo.MixedIter.support_empty
#print axioms LogicUnity.CrossRepo.MixedIter.lt_seed_iff
#print axioms LogicUnity.CrossRepo.MixedIter.support_seed

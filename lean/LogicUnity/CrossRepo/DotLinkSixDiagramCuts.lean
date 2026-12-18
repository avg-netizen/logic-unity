import LogicUnity.CrossRepo.DotLinkSixFiniteDiagram
import LogicUnity.CrossRepo.DotLinkSixElementaryCuts

namespace LogicUnity.CrossRepo.DotLinkSixDiagramCuts
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 Cover Cof)
open RnCarlson2016Part1Sec2
open DotLinkSixFiniteDiagram DotLinkSixElementaryCuts

structure DiagramCut (ambient a : O) : Prop where
  below : a<ambient
  copy : ∀ {n : ℕ} (s : Shape n) (ρ u : O) (v pin : Fin n→O),
    ρ<a → u<a → (∀ i,v i<a) → (∀ i,pin i<a) →
    (∃ g, Places ρ ambient ambient u s v pin g) →
    ∃ g, Places ρ ambient a u s v pin g
  stop : ∀ {n : ℕ} (s : Shape n) (ρ : O) (v pin : Fin n→O),
    ρ<a → (∀ i,v i<a) → (∀ i,pin i<a) →
    (∀ u<a, ∃ g, Places ρ ambient ambient u s v pin g) →
    ∀ u<ambient, ∃ g, Places ρ ambient ambient u s v pin g

private theorem places_mono {ρ ambient a b u : O} {n : ℕ} {s : Shape n} {v pin g : Fin n→O}
    (ab : a≤b) (H : Places ρ ambient a u s v pin g) : Places ρ ambient b u s v pin g := by
  obtain ⟨M,L,rest⟩ := H
  exact ⟨M,fun i => (L i).trans_le ab,rest⟩

private theorem places_pin {ρ ambient a u : O} {n : ℕ} {s : Shape n} {v pin pin' g : Fin n→O}
    (E : ∀ i∈s.pins,pin i=pin' i)
    (H : Places ρ ambient a u s v pin g) : Places ρ ambient a u s v pin' g := by
  obtain ⟨M,L,F,R,P,rest⟩ := H
  exact ⟨M,L,F,R,fun i hi=>(P i hi).trans (E i hi),rest⟩

private theorem diagram_transfer {ρ ambient a : O}  
    (p : 0<ρ) (ρa : ρ<a) (X Y : Finset O) (xa : ∀ x∈X,x<a)
    (cl : IsRhoClosed ρ (↑(X∪Y):Set O)) (tag : O→Prop) :
    ∃ n : ℕ, ∃ s : Shape n, ∃ v pin : Fin n→O,
      (∀ i,v i<a) ∧ (∀ i,pin i<a) ∧
      ∀ cut u : O,
      (∃ g, Places ρ ambient cut u s v pin g) ↔
      ∃ h, Cover ρ (rel1 ρ) (rel2 ρ) X Y h ∧ (∀ z∈X∪Y,h z<cut) ∧
        (∀ y∈Y,u<h y) ∧ ∀ y∈X∪Y,tag y → rel1 ρ (h y) ambient := by
  let F := X∪Y
  let f : Fin F.card ↪o O := F.orderEmbOfFin rfl
  have R : Set.range f=↑F := Finset.range_orderEmbOfFin _ _
  have cl' (i) : ∃ j,fOp ρ 0 (f i)=f j := by
    have hm : f i∈(↑F:Set O) := R ▸ Set.mem_range_self i
    have fm := (lemma_2_2_3_f0 p).1 cl _ hm
    change fOp ρ 0 (f i)∈(↑F:Set O) at fm
    rw [←R] at fm
    obtain ⟨j,r⟩ := fm
    exact ⟨j,r.symm⟩
  let s := grid f cl' X Y tag
  let v (i : Fin F.card) := rem ρ (f i)
  let pin (i : Fin F.card) := if f i∈X then f i else 0
  have pi (i) (h : i∈s.pins) : f i=pin i :=
    (if_pos (Finset.mem_filter.1 h).2).symm
  refine ⟨F.card,s,v,pin,fun i=>(rem_lt p _).trans ρa,?_ ,?_⟩
  · intro i
    by_cases e : f i∈X
    · simpa only [pin,if_pos e] using xa _ e
    · simpa only [pin,if_neg e] using p.trans ρa
  · intro cut u
    constructor
    · rintro ⟨g,G⟩
      exact places_to_cover cl' p f.strictMono R cl (places_pin (fun i hi=>(pi i hi).symm) G)
    · rintro ⟨g,G,bd,low,flags⟩
      refine ⟨g ∘ f,places_pin pi (grid_places cl' g G p f.strictMono R bd low fun i h=>?_ )⟩
      exact flags _ (by change f i∈(↑F:Set O); rw [←R]; exact Set.mem_range_self i) h

theorem diagramCut_to_cutTransfer {ρ ambient a : O} (C : DiagramCut ambient a) (p : 0<ρ) (ρa : ρ<a) :
    CutTransfer ρ ambient a := by
  have ap := p.trans ρa
  refine ⟨C.below.le,?_,?_⟩
  · intro X Y xa ya cl
    obtain ⟨n,s,v,pin,V,P,T⟩ := diagram_transfer p ρa X Y xa cl
      (fun z=>rel1 ρ z ambient)
    have idC : Cover ρ (rel1 ρ) (rel2 ρ) X Y id :=
      ⟨⟨cl,⟨fun a _ b _ h=>h,fun _ _ _ _ _ _=>Iff.rfl⟩,fun _ _ _ _=>⟨id,id⟩⟩,fun _ _=>rfl⟩
    have bd (z) (hz : z∈X∪Y) : z<ambient := by
      rcases Finset.mem_union.1 hz with hx|hy
      · exact (xa z hx).trans C.below
      · exact (ya z hy).2
    have Q := (T ambient 0).2 ⟨id,idC,bd,fun y hy=>ap.trans_le (ya y hy).1,fun _ _ h=>h⟩
    obtain ⟨h,H,hb,_,flags⟩ := (T a 0).1 (C.copy s ρ 0 v pin ρa ap V P Q)
    refine ⟨h,H,?_,fun y hy=>hb y (Finset.mem_union_right _ hy),
      fun y hy=>flags y (Finset.mem_union_right _ hy)⟩
    intro x hx y hy
    have q := H.1.2.1.1 (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
      ((xa x hx).trans_le (ya y hy).1)
    simpa only [H.2 x hx] using q
  · intro X Y xa ya
    have convert (cut u : O) :
        (∃ h, Cover ρ (rel1 ρ) (rel2 ρ) X Y h ∧ ∀ y∈Y,u<h y ∧ h y<cut) →
        IsRhoClosed ρ (↑(X∪Y):Set O) := by
      rintro ⟨h,G,_⟩; exact G.1.1
    have expand (cut u : O) (ac : a≤cut) (h : O→O)
        (G : Cover ρ (rel1 ρ) (rel2 ρ) X Y h) (H : ∀ y∈Y,u<h y ∧ h y<cut) :
        (∀ z∈X∪Y,h z<cut) ∧ (∀ y∈Y,u<h y) := by
      refine ⟨fun z hz=>?_,fun y hy=>(H y hy).1⟩
      rcases Finset.mem_union.1 hz with hx|hy
      · rw [G.2 z hx]; exact (xa z hx).trans_le ac
      · exact (H z hy).2
    constructor
    · intro F
      have cl := convert a 0 (F 0 ap)
      obtain ⟨n,s,v,pin,V,P,T⟩ := diagram_transfer p ρa X Y xa cl (fun _=>False)
      intro u ub
      have all (w) (wa : w<a) : ∃ g, Places ρ ambient ambient w s v pin g := by
        obtain ⟨h,H,hy⟩ := F w wa
        obtain ⟨bd,low⟩ := expand a w le_rfl h H hy
        obtain ⟨g,G⟩ := (T a w).2 ⟨h,H,bd,low,fun _ _ f=>f.elim⟩
        exact ⟨g,places_mono C.below.le G⟩
      obtain ⟨h,H,bd,low,_⟩ := (T ambient u).1 (C.stop s ρ v pin ρa V P all u ub)
      exact ⟨h,H,fun y hy=>⟨low y hy,bd y (Finset.mem_union_right _ hy)⟩⟩
    · intro F
      have cl := convert ambient 0 (F 0 (ap.trans C.below))
      obtain ⟨n,s,v,pin,V,P,T⟩ := diagram_transfer p ρa X Y xa cl (fun _=>False)
      intro u ua
      obtain ⟨h,H,hy⟩ := F u (ua.trans C.below)
      obtain ⟨bd,low⟩ := expand ambient u C.below.le h H hy
      have Q := (T ambient u).2 ⟨h,H,bd,low,fun _ _ f=>f.elim⟩
      obtain ⟨g,G,gb,gl,_⟩ := (T a u).1 (C.copy s ρ u v pin ρa ua V P Q)
      exact ⟨g,G,fun y hy=>⟨gl y hy,gb y (Finset.mem_union_right _ hy)⟩⟩

#print axioms diagramCut_to_cutTransfer
end LogicUnity.CrossRepo.DotLinkSixDiagramCuts

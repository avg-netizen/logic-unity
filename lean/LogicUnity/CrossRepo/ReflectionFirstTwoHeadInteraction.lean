import LogicUnity.CrossRepo.ReflectionCountableNativeMotion

/-! Two terminal heads of one roof already force a real elementary
triangle, and the lower head has cofinally many earlier roofs. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstTwoHeadInteraction

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType WaveBoundary
open CountableNativeCuts (push_comp MultipleHeads)
open PureTailChart (pushCap pushCap_old pushCap_top)
abbrev O := Ordinal.{0}

theorem terminal_push {a x c : O} (f : Fact [a,x,c] 2) :
    ∃ ac : a<c, ∃ g : Map Fact a c true, g.fn=pushCap ac := by
  obtain ⟨e,head,_,_,ec,g,cap,fix⟩ := FirstLongExact.terminal_cap_of_length (c:=c) rfl rfl f
  have eq : a=e := Option.some.inj head
  subst e
  refine ⟨ec,g,?_⟩
  funext t
  apply Subtype.ext
  rcases lt_or_eq_of_le (show t.val≤a from t.prop) with low|top
  · rw [pushCap_old ec t low]
    exact fix t low
  · have te : t=(⟨a,show a≤a from le_rfl⟩ : Point a) := Subtype.ext top
    rw [te,pushCap_top]
    exact cap

noncomputable def factor {a b c : O} (ab : a<b) (bc : b<c)
    (f : Map Fact a c true) (fe : f.fn=pushCap (ab.trans bc))
    (g : Map Fact b c true) (ge : g.fn=pushCap bc) :
    Map Fact a b true := by
  letI : language.Structure (Point a) := structureOf (view Fact a true)
  letI : language.Structure (Point b) := structureOf (view Fact b true)
  letI : language.Structure (Point c) := structureOf (view Fact c true)
  refine ⟨pushCap ab,?_⟩
  intro n φ xs
  have p := f.map_formula φ xs
  have q := g.map_formula φ (pushCap ab ∘ xs)
  change Formula.Realize φ (f.fn ∘ xs) ↔ _ at p
  change Formula.Realize φ (g.fn ∘ (pushCap ab ∘ xs)) ↔ _ at q
  rw [fe] at p
  rw [ge] at q
  have eq : pushCap bc ∘ (pushCap ab ∘ xs)=pushCap (ab.trans bc) ∘ xs :=
    funext (fun i => push_comp ab bc (xs i))
  rw [eq] at q
  exact q.symm.trans p

theorem factor_fn {a b c : O} (ab : a<b) (bc : b<c)
    (f : Map Fact a c true) (fe : f.fn=pushCap (ab.trans bc))
    (g : Map Fact b c true) (ge : g.fn=pushCap bc) :
    (factor ab bc f fe g ge).fn=pushCap ab := rfl

def isPred : language.Formula Bool :=
  orderFormula false true ⊓
    (((BoundedFormula.rel Symbol.lt ![.var (.inr 0),.var (.inl true)])).imp
      (BoundedFormula.rel Symbol.lt ![.var (.inl false),.var (.inr 0)]).not).all

def hasPred : WaveBoundary.Unary :=
  ((BoundedFormula.rel Symbol.lt ![.var (.inr 1),.var (.inr 0)]) ⊓
    (((BoundedFormula.rel Symbol.lt ![.var (.inr 2),.var (.inr 0)])).imp
      (BoundedFormula.rel Symbol.lt ![.var (.inr 1),.var (.inr 2)]).not).all :
      language.BoundedFormula Empty 2).ex

theorem pred_realize {c : O} {high : Bool} (x z : Point c) :
    letI := structureOf (view Fact c high)
    isPred.Realize (fun i => if i then z else x) ↔
      x<z ∧ ∀ y : Point c, y<z → y≤x := by
  letI := structureOf (view Fact c high)
  unfold isPred
  rw [Formula.realize_inf,realize_order (view Fact c high)]
  change _ ∧ (∀ y : Point c, _ → ¬ _) ↔ _
  exact and_congr Iff.rfl (forall_congr' (fun _ => imp_congr Iff.rfl not_lt))

theorem hasPred_realize {c : O} {high : Bool} (z : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) hasPred Empty.elim z ↔
      ∃ x : Point c, x<z ∧ ∀ y : Point c, y<z → y≤x := by
  letI := structureOf (view Fact c high)
  unfold hasPred Holds
  simp only [BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_not]
  apply exists_congr
  intro x
  change (x<z ∧ ∀ y : Point c, y<z → ¬x<y) ↔ _
  exact and_congr Iff.rfl (forall_congr' (fun _ => imp_congr Iff.rfl not_lt))

theorem push_gap {a b : O} (ab : a<b) (g : Map Fact a b true) (ge : g.fn=pushCap ab) :
    a+1<b := by
  by_contra! no
  have eq : b=a+1 := le_antisymm no (add_one_le_iff.mpr ab)
  let src : Point a := ⟨a,show a≤a from le_rfl⟩
  let dst : Point b := ⟨b,show b≤b from le_rfl⟩
  have d : g.fn src=dst := by rw [ge]; exact pushCap_top ab
  have prop : ∃ x : Point b, x<dst ∧ ∀ y : Point b, y<dst → y≤x := by
    refine ⟨⟨a,ab.le⟩,ab,?_⟩
    intro y yy
    change y.val≤a
    change y.val<b at yy
    exact lt_add_one_iff.mp (yy.trans_le eq.le)
  have h := map_test g hasPred src
  rw [d,hasPred_realize,hasPred_realize] at h
  obtain ⟨p,pa,pp⟩ := h.mp prop
  letI : language.Structure (Point a) := structureOf (view Fact a true)
  letI : language.Structure (Point b) := structureOf (view Fact b true)
  have fo := g.map_formula isPred (fun i => if i then src else p)
  have vn : g.fn ∘ (fun i : Bool => if i then src else p) =
      (fun i : Bool => if i then dst else g.fn p) := by funext i; cases i <;> simp [d]
  change isPred.Realize (g.fn ∘ (fun i => if i then src else p)) ↔ _ at fo
  rw [vn,pred_realize,pred_realize] at fo
  obtain ⟨_,bound⟩ := fo.mpr ⟨pa,pp⟩
  have no' := bound ⟨a,ab.le⟩ ab
  rw [ge,pushCap_old ab p pa] at no'
  exact (not_lt_of_ge no') pa

theorem row_between_heads {a x b y c : O} (ab : a<b) (p : Fact [a,x,c] 2)
    (q : Fact [b,y,c] 2) : Fact [a,a+1,b] 2 := by
  obtain ⟨_,f,fe⟩ := terminal_push p
  obtain ⟨bc,g,ge⟩ := terminal_push q
  let k := factor ab bc f fe g ge
  have ke := factor_fn ab bc f fe g ge
  have gap := push_gap ab k ke
  exact FirstLongWave.terminal_fact_from_pushCap ab k ke rfl rfl
    (by simp [ab,lt_add_one a,gap]) rfl (by decide)


/-- The lower head of a two-head roof already has cofinally many
roofs below the upper head; reflect the intermediate terminal row
down the upper head's cap-push. -/
theorem common_head_cofinal {a x b y c : O} (ab : a<b) (p : Fact [a,x,c] 2)
    (q : Fact [b,y,c] 2) :
    ∀ q<b, ∃ s t, q<t ∧ t<b ∧ Fact [a,s,t] 2 := by
  intro d db
  have between := row_between_heads ab p q
  have ax : a<a+1 := lt_add_one _
  have xb : a+1<b := (List.pairwise_cons.mp (fact_shape between).1.1.of_cons).1 b (by simp)
  obtain ⟨bc,g,ge⟩ := terminal_push q
  let A : Point b := ⟨a,ab.le⟩
  let D : Point b := ⟨d,db.le⟩
  let T : Point b := ⟨b,show b≤b from le_rfl⟩
  let vs : Fin 5 → Point c := ![⟨a,(ab.trans bc).le⟩,⟨d,(db.trans bc).le⟩,
    ⟨a+1,(xb.trans bc).le⟩,⟨b,bc.le⟩,⟨c,show c≤c from le_rfl⟩]
  let pins : Fin 5 → Option (Point b) := ![some A,some D,none,none,some T]
  let row : List (Fin 5) × ℕ := ([0,2,3],2)
  have ap : g.fn A=vs 0 := by rw [ge,pushCap_old bc A ab]; rfl
  have dp : g.fn D=vs 1 := by rw [ge,pushCap_old bc D db]; rfl
  have tp : g.fn T=vs 4 := by rw [ge,pushCap_top]; rfl
  have pin (i : Fin 5) (z : Point b) (eq : pins i=some z) : vs i=g.fn z := by
    fin_cases i
    · have qz : A=z := Option.some.inj eq
      rw [←qz,ap]; rfl
    · have qz : D=z := Option.some.inj eq
      rw [←qz,dp]; rfl
    · cases eq
    · cases eq
    · have qz : T=z := Option.some.inj eq
      rw [←qz,tp]; rfl
  have visible : view Fact c true (row.1.map vs) row.2 := by
    refine ⟨between,Or.inl ?_⟩
    intro z zm
    change z∈[vs 0,vs 2,vs 3] at zm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
    rcases zm with rfl|rfl|rfl
    exacts [ab.trans bc,xb.trans bc,bc]
  obtain ⟨w,inc,keep,facts⟩ := reflect_diagram
    (view Fact b true) (view Fact c true) g vs pins [row] pin
    (by intro t ht; obtain rfl := List.mem_singleton.mp ht; exact visible)
  have hA := keep 0 A rfl
  have hD := keep 1 D rfl
  have hT := keep 4 T rfl
  have lo := inc 1 3 (show vs 1<vs 3 from db)
  have hi := inc 3 4 (show vs 3<vs 4 from bc)
  rw [hD] at lo
  rw [hT] at hi
  have r := (facts row (by simp)).1
  change Fact [(w 0).val,(w 2).val,(w 3).val] 2 at r
  rw [hA] at r
  exact ⟨(w 2).val,(w 3).val,lo,hi,r⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstTwoHeadInteraction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstTwoHeadInteraction.row_between_heads
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstTwoHeadInteraction.common_head_cofinal

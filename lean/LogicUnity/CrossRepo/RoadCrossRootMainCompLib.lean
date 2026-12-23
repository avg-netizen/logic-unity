import LogicUnity.CrossRepo.RoadCrossRootMainCompTac
import LogicUnity.CrossRepo.BOPathPrimitiveLists
/-!
# Rules for `rc`: numbers, Booleans, options, lists
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
variable {α β γ δ σ τ ρ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable σ] [Primcodable τ] [Primcodable ρ]
variable {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

/-! ## Known functions -/
@[rcomp] theorem c_succ : Computable fun n : ℕ => n.succ := Computable.succ
@[rcomp] theorem c_pred : Computable fun n : ℕ => n.pred := Computable.pred
@[rcomp] theorem c_add : Computable fun p : ℕ × ℕ => p.1+p.2 := Primrec.nat_add.to_comp
@[rcomp] theorem c_sub : Computable fun p : ℕ × ℕ => p.1-p.2 := Primrec.nat_sub.to_comp
@[rcomp] theorem c_mul : Computable fun p : ℕ × ℕ => p.1*p.2 := Primrec.nat_mul.to_comp
@[rcomp] theorem c_div : Computable fun p : ℕ × ℕ => p.1/p.2 := Primrec.nat_div.to_comp
@[rcomp] theorem c_mod : Computable fun p : ℕ × ℕ => p.1%p.2 := Primrec.nat_mod.to_comp
@[rcomp] theorem c_min : Computable fun p : ℕ × ℕ => min p.1 p.2 := Primrec.nat_min.to_comp
@[rcomp] theorem c_max : Computable fun p : ℕ × ℕ => max p.1 p.2 := Primrec.nat_max.to_comp
@[rcomp] theorem c_some : Computable fun a : α => some a := Computable.option_some
@[rcomp] theorem c_inl : Computable fun a : α => (Sum.inl a : α ⊕ β) := Computable.sumInl
@[rcomp] theorem c_inr : Computable fun a : β => (Sum.inr a : α ⊕ β) := Computable.sumInr
@[rcomp] theorem c_isSome : Computable fun a : Option α => a.isSome := Primrec.option_isSome.to_comp
@[rcomp] theorem c_isNone : Computable fun a : Option α => a.isNone :=
  ((Primrec.not.comp Primrec.option_isSome).to_comp).of_eq fun a => by cases a <;> rfl
@[rcomp] theorem c_getD : Computable fun p : Option α × α => p.1.getD p.2 := Primrec.option_getD.to_comp
@[rcomp] theorem c_not : Computable fun a : Bool => !a := Primrec.not.to_comp
@[rcomp] theorem c_and : Computable fun a : Bool × Bool => a.1 && a.2 := Primrec.and.to_comp
@[rcomp] theorem c_or : Computable fun a : Bool × Bool => a.1 || a.2 := Primrec.or.to_comp
@[rcomp] theorem c_cons : Computable fun p : α × List α => p.1::p.2 := Primrec.list_cons.to_comp
@[rcomp] theorem c_append : Computable fun p : List α × List α => p.1++p.2 := Primrec.list_append.to_comp
@[rcomp] theorem c_append' : Computable fun p : List α × List α => List.append p.1 p.2 := Primrec.list_append.to_comp
@[rcomp] theorem c_length : Computable fun p : List α => p.length := Primrec.list_length.to_comp
@[rcomp] theorem c_reverse : Computable fun p : List α => p.reverse := Primrec.list_reverse.to_comp
@[rcomp] theorem c_tail : Computable fun p : List α => p.tail := Primrec.list_tail.to_comp
@[rcomp] theorem c_head? : Computable fun p : List α => p.head? := Primrec.list_head?.to_comp
@[rcomp] theorem c_last? : Computable fun p : List α => p.getLast? := BOPath.Primitive.last.to_comp
@[rcomp] theorem c_init : Computable fun p : List α => p.dropLast := BOPath.Primitive.init.to_comp
@[rcomp] theorem c_range : Computable fun n : ℕ => List.range n := Primrec.list_range.to_comp
@[rcomp] theorem c_flatten : Computable fun p : List (List α) => p.flatten := Primrec.list_flatten.to_comp
@[rcomp] theorem c_drop : Computable fun p : ℕ × List α => p.2.drop p.1 := Primrec.list_drop.to_comp
@[rcomp] theorem c_take : Computable fun p : ℕ × List α => p.2.take p.1 := Primrec.list_take.to_comp
@[rcomp] theorem c_getElem? : Computable fun p : List α × ℕ => p.1[p.2]? := Primrec.list_getElem?.to_comp
@[rcomp] theorem c_join : Computable fun p : Option (Option α) => p.join :=
  (Computable.option_bind (g:=fun _ x => x) .id Computable.snd.to₂).of_eq fun a => by cases a <;> rfl
@[rcomp] theorem c_toList : Computable fun p : Option α => p.toList :=
  (Computable.option_casesOn (f:=fun _ => []) (g:=fun _ a => [a]) .id (.const _) ((c_cons.comp (.pair .snd (.const [])))).to₂).of_eq fun a => by cases a <;> rfl

/-! ## Case distinctions -/
attribute [rcomb] RC.cond RC.natCases RC.optCases RC.sumCases RC.listCases RC.foldl

theorem RC.dec_congr {p : γ → Prop} {i j : ∀ c, Decidable (p c)} (h : RC F I R fun c => @decide (p c) (i c)) : RC F I R fun c => @decide (p c) (j c) :=
  h.congr fun c _ => by congr
@[rcomb] theorem RC.ite {p : γ → Prop} {i : ∀ c, Decidable (p c)} {f g : γ → σ} (h : RC F I R fun c => @decide (p c) (i c)) (hf : RC F (fun c => I c ∧ p c) R f) (hg : RC F (fun c => I c ∧ ¬ p c) R g) :
    RC F I R fun c => @ite σ (p c) (i c) (f c) (g c) :=
  (h.cond (hf.mono fun _ h => ⟨h.1,of_decide_eq_true h.2⟩) (hg.mono fun _ h => ⟨h.1,of_decide_eq_false h.2⟩)).congr fun c _ => by
    cases i c <;> rfl
@[rcomb] theorem RC.dite {p : γ → Prop} {i : ∀ c, Decidable (p c)} {f g : γ → σ} (h : RC F I R fun c => @decide (p c) (i c)) (hf : RC F (fun c => I c ∧ p c) R f) (hg : RC F (fun c => I c ∧ ¬ p c) R g) :
    RC F I R fun c => @dite σ (p c) (i c) (fun _ => f c) (fun _ => g c) := (h.ite hf hg).congr fun c _ => by cases i c <;> rfl
@[rcomb] theorem RC.boolCases {t : γ → Bool} {f g : γ → σ} (h : RC F I R t) (hf : RC F (fun c => I c ∧ t c = false) R f) (hg : RC F (fun c => I c ∧ t c = true) R g) :
    RC F I R fun c => Bool.casesOn (motive:=fun _ => σ) (t c) (f c) (g c) := (h.cond hg hf).congr fun c _ => by cases t c <;> rfl
@[rcomb] theorem RC.prodCases {t : γ → ρ × δ} {f : γ → ρ → δ → σ} (h : RC F I R t) (hf : RC F (fun p : γ × ρ × δ => I p.1 ∧ t p.1 = p.2) (fun p => R p.1) fun p => f p.1 p.2.1 p.2.2) :
    RC F I R fun c => Prod.casesOn (motive:=fun _ => σ) (t c) (f c) := (RC.letv h (hf.mono fun _ h => ⟨h.1,h.2.symm⟩)).congr fun _ _ => rfl
@[rcomb] theorem RC.decCases {p : γ → Prop} {i : ∀ c, Decidable (p c)} {f g : γ → σ} (h : RC F I R fun c => @decide (p c) (i c)) (hf : RC F (fun c => I c ∧ ¬ p c) R f) (hg : RC F (fun c => I c ∧ p c) R g) :
    RC F I R fun c => Decidable.casesOn (motive:=fun _ => σ) (i c) (fun _ => f c) (fun _ => g c) := (h.ite hg hf).congr fun c _ => by cases i c <;> rfl

/-! ## Decisions -/
theorem RC.of_iff {p : γ → Prop} {i : ∀ c, Decidable (p c)} {b : γ → Bool} (h : RC F I R b) (k : ∀ c, I c → (b c = true ↔ p c)) : RC F I R fun c => @decide (p c) (i c) :=
  h.congr fun c hc => by
    rw [Bool.eq_iff_iff,k c hc]; exact decide_eq_true_iff
@[rcomb] theorem RC.dec_eq {a b : γ → σ} {i : ∀ c, Decidable (a c = b c)} (h : RC F I R a) (k : RC F I R b) : RC F I R fun c => @decide (a c = b c) (i c) := by
  classical
  have e : Computable fun p : σ × σ => decide (p.1 = p.2) := (Primrec.eq (α:=σ)).decide.to_comp
  exact ((h.pair k).app e).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_ne {a b : γ → σ} {i : ∀ c, Decidable (a c ≠ b c)} (h : RC F I R a) (k : RC F I R b) : RC F I R fun c => @decide (a c ≠ b c) (i c) := by
  classical
  exact ((RC.dec_eq (i:=fun c => Classical.propDecidable _) h k).app c_not).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_and {p q : γ → Prop} {i : ∀ c, Decidable (p c ∧ q c)} (h : RC F I R fun c => @decide (p c) (Classical.propDecidable _)) (k : RC F I R fun c => @decide (q c) (Classical.propDecidable _)) :
    RC F I R fun c => @decide (p c ∧ q c) (i c) := ((h.pair k).app c_and).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_or {p q : γ → Prop} {i : ∀ c, Decidable (p c ∨ q c)} (h : RC F I R fun c => @decide (p c) (Classical.propDecidable _)) (k : RC F I R fun c => @decide (q c) (Classical.propDecidable _)) :
    RC F I R fun c => @decide (p c ∨ q c) (i c) := ((h.pair k).app c_or).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_not {p : γ → Prop} {i : ∀ c, Decidable (¬ p c)} (h : RC F I R fun c => @decide (p c) (Classical.propDecidable _)) :
    RC F I R fun c => @decide (¬ p c) (i c) := (h.app c_not).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_iff {p q : γ → Prop} {i : ∀ c, Decidable (p c ↔ q c)} (h : RC F I R fun c => @decide (p c) (Classical.propDecidable _)) (k : RC F I R fun c => @decide (q c) (Classical.propDecidable _)) :
    RC F I R fun c => @decide (p c ↔ q c) (i c) := (RC.dec_eq (i:=fun _ => inferInstance) h k).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_imp {p q : γ → Prop} {i : ∀ c, Decidable (p c → q c)} (h : RC F I R fun c => @decide (p c) (Classical.propDecidable _)) (k : RC F I R fun c => @decide (q c) (Classical.propDecidable _)) :
    RC F I R fun c => @decide (p c → q c) (i c) := (((h.app c_not).pair k).app c_or).of_iff fun c _ => by by_cases p c <;> simp [*]
@[rcomb] theorem RC.dec_lt {a b : γ → ℕ} {i : ∀ c, Decidable (a c < b c)} (h : RC F I R a) (k : RC F I R b) : RC F I R fun c => @decide (a c < b c) (i c) :=
  ((h.pair k).app (h:=fun p : ℕ × ℕ => decide (p.1 < p.2)) Primrec.nat_lt.decide.to_comp).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_le {a b : γ → ℕ} {i : ∀ c, Decidable (a c ≤ b c)} (h : RC F I R a) (k : RC F I R b) : RC F I R fun c => @decide (a c ≤ b c) (i c) :=
  ((h.pair k).app (h:=fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) Primrec.nat_le.decide.to_comp).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_gt {a b : γ → ℕ} {i : ∀ c, Decidable (a c > b c)} (h : RC F I R a) (k : RC F I R b) : RC F I R fun c => @decide (a c > b c) (i c) := RC.dec_lt (i:=i) k h
@[rcomb] theorem RC.dec_ge {a b : γ → ℕ} {i : ∀ c, Decidable (a c ≥ b c)} (h : RC F I R a) (k : RC F I R b) : RC F I R fun c => @decide (a c ≥ b c) (i c) := RC.dec_le (i:=i) k h
@[rcomb] theorem RC.beq {a b : γ → σ} {i : BEq σ} [l : @LawfulBEq σ i] (h : RC F I R a) (k : RC F I R b) : RC F I R fun c => a c == b c := by
  classical
  exact (RC.dec_eq (i:=fun c => Classical.propDecidable _) h k).congr fun c _ => by rw [Bool.eq_iff_iff]; simp
@[rcomb] theorem RC.bne {a b : γ → σ} {i : BEq σ} [l : @LawfulBEq σ i] (h : RC F I R a) (k : RC F I R b) : RC F I R fun c => a c != b c := (RC.beq h k).app c_not

/-! ## Folds and searches in lists -/
@[rcomb] theorem RC.foldr {l : γ → List ρ} {b : γ → σ} {g : γ → ρ → σ → σ} (hl : RC F I R l) (hb : RC F I R b)
    (hg : RC F (fun p : γ × ρ × σ => I p.1 ∧ p.2.1 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2.1 p.2.2) : RC F I R fun c => (l c).foldr (g c) (b c) := by
  obtain ⟨Φ,c,h⟩ := hg
  have k : RC F (fun p : γ × σ × ρ => I p.1 ∧ p.2.2 ∈ (l p.1).reverse) (fun p => R p.1) fun p => g p.1 p.2.2 p.2.1 :=
    ⟨fun p => Φ (p.1,(p.2.1,(p.2.2.2,p.2.2.1))),c.comp (Computable.fst.pair ((Computable.fst.comp .snd).pair ((Computable.snd.comp (.comp .snd .snd)).pair (Computable.fst.comp (.comp .snd .snd))))),
      fun x i => h (x.1,(x.2.2,x.2.1)) ⟨i.1,by simpa using i.2⟩⟩
  exact (RC.foldl (g:=fun c s a => g c a s) (hl.app c_reverse) hb k).congr fun c _ => by rw [List.foldl_reverse]
@[rcomb] theorem RC.map {l : γ → List ρ} {g : γ → ρ → σ} (hl : RC F I R l) (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).map (g c) := by
  obtain ⟨Φ,c,h⟩ := hg
  have k : RC F (fun p : γ × ρ × List σ => I p.1 ∧ p.2.1 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2.1 :=
    ⟨fun p => Φ (p.1,(p.2.1,p.2.2.1)),c.comp (Computable.fst.pair ((Computable.fst.comp .snd).pair (Computable.fst.comp (.comp .snd .snd)))),fun x i => h (x.1,x.2.1) i⟩
  exact (RC.foldr (g:=fun c a s => g c a::s) hl (.const []) ((k.pair (.of_computable (Computable.snd.comp .snd))).app c_cons)).congr fun c _ => by
    induction l c <;> simp_all
/-- The value of a list expression, element by element. -/
theorem RC.elem {g : γ → ρ → σ} {l : γ → List ρ} (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F (fun p : γ × ρ × δ => I p.1 ∧ p.2.1 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2.1 := by
  obtain ⟨Φ,c,h⟩ := hg
  exact ⟨fun p => Φ (p.1,(p.2.1,p.2.2.1)),c.comp (Computable.fst.pair ((Computable.fst.comp .snd).pair (Computable.fst.comp (.comp .snd .snd)))),fun x i => h (x.1,x.2.1) i⟩
@[rcomb] theorem RC.flatMap {l : γ → List ρ} {g : γ → ρ → List σ} (hl : RC F I R l) (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).flatMap (g c) := (RC.map hl hg).app c_flatten
@[rcomb] theorem RC.filterMap {l : γ → List ρ} {g : γ → ρ → Option σ} (hl : RC F I R l) (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).filterMap (g c) :=
  (RC.flatMap (g:=fun c a => (g c a).toList) hl (hg.app c_toList)).congr fun c _ => by
    induction l c with
    | nil => rfl
    | cons a l ih => rw [List.filterMap_cons,List.flatMap_cons,ih]; cases g c a <;> rfl
@[rcomb] theorem RC.filter {l : γ → List σ} {g : γ → σ → Bool} (hl : RC F I R l) (hg : RC F (fun p : γ × σ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).filter (g c) :=
  (RC.foldr (g:=fun c a s => bif g c a then a::s else s) hl (.const []) ((RC.elem hg).cond (.of_computable (c_cons.comp .snd)) (.of_computable (Computable.snd.comp .snd)))).congr fun c _ => by
    induction l c with
    | nil => rfl
    | cons a l ih => rw [List.filter_cons,List.foldr_cons,ih]; cases g c a <;> rfl
@[rcomb] theorem RC.any {l : γ → List ρ} {g : γ → ρ → Bool} (hl : RC F I R l) (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).any (g c) :=
  (RC.foldr (g:=fun c a s => g c a || s) hl (.const false) (((RC.elem hg).pair (.of_computable (Computable.snd.comp .snd))).app c_or)).congr fun c _ => by
    induction l c <;> simp_all
@[rcomb] theorem RC.all {l : γ → List ρ} {g : γ → ρ → Bool} (hl : RC F I R l) (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).all (g c) :=
  (RC.foldr (g:=fun c a s => g c a && s) hl (.const true) (((RC.elem hg).pair (.of_computable (Computable.snd.comp .snd))).app c_and)).congr fun c _ => by
    induction l c <;> simp_all
@[rcomb] theorem RC.find? {l : γ → List σ} {g : γ → σ → Bool} (hl : RC F I R l) (hg : RC F (fun p : γ × σ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).find? (g c) := ((RC.filter hl hg).app c_head?).congr fun c _ => by rw [List.head?_filter]
@[rcomb] theorem RC.findSome? {l : γ → List ρ} {g : γ → ρ → Option σ} (hl : RC F I R l) (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).findSome? (g c) := ((RC.filterMap hl hg).app c_head?).congr fun c _ => by rw [List.head?_filterMap]
@[rcomb] theorem RC.dec_all {l : γ → List ρ} {p : γ → ρ → Prop} {i : ∀ c, Decidable (∀ x ∈ l c, p c x)} (hl : RC F I R l)
    (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun q => @decide (p q.1 q.2) (Classical.propDecidable _)) : RC F I R fun c => @decide (∀ x ∈ l c, p c x) (i c) :=
  (RC.all (g:=fun c a => @decide (p c a) (Classical.propDecidable _)) hl hg).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_ex {l : γ → List ρ} {p : γ → ρ → Prop} {i : ∀ c, Decidable (∃ x ∈ l c, p c x)} (hl : RC F I R l)
    (hg : RC F (fun p : γ × ρ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun q => @decide (p q.1 q.2) (Classical.propDecidable _)) : RC F I R fun c => @decide (∃ x ∈ l c, p c x) (i c) :=
  (RC.any (g:=fun c a => @decide (p c a) (Classical.propDecidable _)) hl hg).of_iff fun c _ => by simp
theorem RC.dec_mem' {a : γ → ρ} {l : γ → List ρ} (ha : RC F I R a) (hl : RC F I R l) : RC F I R fun c => @decide (a c ∈ l c) (Classical.propDecidable _) := by
  classical
  have h : Computable fun p : ρ × List ρ => decide (p.1 ∈ p.2) :=
    ((PrimrecRel.decide (BOPath.Primitive.contains (A:=ρ))).comp Primrec.snd Primrec.fst).to_comp
  exact ((ha.pair hl).app h).of_iff fun c _ => by simp
@[rcomb] theorem RC.dec_mem {a : γ → ρ} {l : γ → List ρ} {i : ∀ c, Decidable (a c ∈ l c)} (ha : RC F I R a) (hl : RC F I R l) : RC F I R fun c => @decide (a c ∈ l c) (i c) := (RC.dec_mem' ha hl).dec_congr

/-! ## Options -/
@[rcomb] theorem RC.optBind {o : γ → Option ρ} {f : γ → ρ → Option σ} (h : RC F I R o) (k : RC F (fun p : γ × ρ => I p.1 ∧ o p.1 = some p.2) (fun p => R p.1) fun p => f p.1 p.2) :
    RC F I R fun c => (o c).bind (f c) := (RC.optCases h (.const none) k).congr fun c _ => by cases o c <;> rfl
@[rcomb] theorem RC.optMap {o : γ → Option ρ} {f : γ → ρ → σ} (h : RC F I R o) (k : RC F (fun p : γ × ρ => I p.1 ∧ o p.1 = some p.2) (fun p => R p.1) fun p => f p.1 p.2) :
    RC F I R fun c => (o c).map (f c) := (RC.optCases h (.const none) (k.app c_some)).congr fun c _ => by cases o c <;> rfl
@[rcomb] theorem RC.optElim {o : γ → Option ρ} {b : γ → σ} {f : γ → ρ → σ} (h : RC F I R o) (hb : RC F (fun c => I c ∧ o c = none) R b) (k : RC F (fun p : γ × ρ => I p.1 ∧ o p.1 = some p.2) (fun p => R p.1) fun p => f p.1 p.2) :
    RC F I R fun c => (o c).elim (b c) (f c) := (RC.optCases h hb k).congr fun c _ => by cases o c <;> rfl
@[rcomb] theorem RC.optOr {o : γ → Option σ} {b : γ → Unit → Option σ} (h : RC F I R o) (k : RC F (fun c => I c ∧ o c = none) R fun c => b c ()) :
    RC F I R fun c => (o c).orElse (b c) :=
  (RC.optCases (g:=fun _ a => some a) h k (.of_computable (Computable.option_some.comp .snd))).congr fun c _ => by cases o c <;> rfl
@[rcomb] theorem RC.optAny {o : γ → Option ρ} {f : γ → ρ → Bool} (h : RC F I R o) (k : RC F (fun p : γ × ρ => I p.1 ∧ o p.1 = some p.2) (fun p => R p.1) fun p => f p.1 p.2) :
    RC F I R fun c => (o c).any (f c) := (RC.optCases h (.const false) k).congr fun c _ => by cases o c <;> rfl
@[rcomb] theorem RC.optAll {o : γ → Option ρ} {f : γ → ρ → Bool} (h : RC F I R o) (k : RC F (fun p : γ × ρ => I p.1 ∧ o p.1 = some p.2) (fun p => R p.1) fun p => f p.1 p.2) :
    RC F I R fun c => (o c).all (f c) := (RC.optCases h (.const true) k).congr fun c _ => by cases o c <;> rfl

theorem sorted_comp : Computable fun l : List ℕ => decide (l.Pairwise (· < ·)) := by
  have h : Computable fun l : List ℕ => l.foldr (fun a (s : Bool × Option ℕ) => (s.1 && s.2.all fun b => decide (a < b),some a)) (true,none) := by
    refine RC.plain ?_; rc
  refine (Computable.fst.comp h).of_eq fun l => ?_
  have : l.foldr (fun a (s : Bool × Option ℕ) => (s.1 && s.2.all fun b => decide (a < b),some a)) (true,none) = (decide (l.Pairwise (· < ·)),l.head?) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons,ih]
      refine Prod.ext ?_ rfl
      show (decide _ && _) = _
      cases l with
      | nil => simp
      | cons b l =>
        rw [Bool.eq_iff_iff]
        simp only [List.head?_cons,Option.all_some,Bool.and_eq_true,decide_eq_true_eq,List.pairwise_cons,List.mem_cons]
        exact ⟨fun ⟨h,k⟩ => ⟨fun x m => m.elim (fun e => e ▸ k) fun m => k.trans (h.1 x m),h⟩,fun ⟨h,k⟩ => ⟨k,h b (.inl rfl)⟩⟩
  rw [this]
@[rcomb] theorem RC.dec_sorted {l : γ → List ℕ} {i : ∀ c, Decidable ((l c).Pairwise (· < ·))} (h : RC F I R l) : RC F I R fun c => @decide ((l c).Pairwise (· < ·)) (i c) :=
  (h.app sorted_comp).of_iff fun c _ => by simp

@[rcomb] theorem RC.dec_pw {l : γ → List σ} {r : γ → σ → σ → Prop} {i : ∀ c, Decidable ((l c).Pairwise (r c))} (h : RC F I R l)
    (hr : RC F (fun p : γ × σ × σ => I p.1) (fun p => R p.1) fun p => @decide (r p.1 p.2.1 p.2.2) (Classical.propDecidable _)) : RC F I R fun c => @decide ((l c).Pairwise (r c)) (i c) := by
  have k : RC F I R fun c => ((l c).foldr (fun a s => (s.1 && s.2.all fun b => @decide (r c a b) (Classical.propDecidable _),a::s.2)) ((true,[]) : Bool × List σ)).1 := by
    refine RC.fst (RC.foldr h (.const _) (((RC.of_computable (Computable.fst.comp (.comp .snd .snd))).pair (RC.all (.of_computable (Computable.snd.comp (.comp .snd .snd))) ?_)).app c_and |>.pair (.of_computable (c_cons.comp ((Computable.fst.comp .snd).pair (Computable.snd.comp (.comp .snd .snd)))))))
    exact hr.sub (.of_computable ((Computable.fst.comp .fst).pair ((Computable.fst.comp (.comp .snd .fst)).pair .snd))) (fun _ h => h.1.1) fun _ _ _ h => h
  refine k.of_iff fun c _ => ?_
  have : (l c).foldr (fun a s => (s.1 && s.2.all fun b => @decide (r c a b) (Classical.propDecidable _),a::s.2)) ((true,[]) : Bool × List σ) = (@decide ((l c).Pairwise (r c)) (Classical.propDecidable _),l c) := by
    induction l c with
    | nil => simp
    | cons a l ih => rw [List.foldr_cons,ih]; refine Prod.ext ?_ rfl; rw [Bool.eq_iff_iff]; simp [and_comm]
  rw [this]; simp

/-- A value that is some known option. -/
theorem RC.of_some {e : γ → σ} {o : γ → Option σ} (h : RC F I R o) (k : ∀ c, I c → o c = some (e c)) : RC F I R e := by
  obtain ⟨Φ,c,g⟩ := h
  refine ⟨fun p => (Φ p).join,c_join.comp c,fun x i => ?_⟩
  have := (g x i).bind (ψ:=fun _ v => v) (w:=e x) (by rw [k x i]; exact Good.pure _)
  refine (congrArg (fun f => Good F (R x) f _) (funext fun T => ?_)).mp this
  show _ = (Φ (T,x)).join
  cases Φ (T,x) <;> rfl
@[rcomb] theorem RC.getElem {l : γ → List σ} {n : γ → ℕ} {h : ∀ c, n c < (l c).length} (hl : RC F I R l) (hn : RC F I R n) : RC F I R fun c => (l c)[n c]'(h c) :=
  RC.of_some ((hl.pair hn).app c_getElem?) fun c _ => List.getElem?_eq_getElem (h c)
@[rcomb] theorem RC.getLast {l : γ → List σ} {h : ∀ c, l c ≠ []} (hl : RC F I R l) : RC F I R fun c => (l c).getLast (h c) :=
  RC.of_some (hl.app c_last?) fun c _ => List.getLast?_eq_getLast_of_ne_nil (h c)
end LogicUnity.CrossRepo.RoadCrossRoot.Comp

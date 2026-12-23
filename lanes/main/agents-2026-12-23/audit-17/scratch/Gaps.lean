import LogicUnity.CrossRepo.RoadCrossRootWqoGapMap
import LogicUnity.CrossRepo.RoadCrossRootWqoGapBranch
/-! Audit 17: how large the class `Good` is, that the claims are not empty, and what the rules `Gs` mean for maps of rows. Not a library module. -/
set_option autoImplicit false
namespace Audit17
open LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

/-! ## 1. The class `Good` -/
/-- All constants of the code are well-quasi-ordered. -/
def CW : Code → Prop
  | .const _ r P => WqOn r P
  | .hole => True
  | .sum a b => CW a ∧ CW b
  | .prod a b => CW a ∧ CW b
  | .list a => CW a
  | .top => True
/-- Every code with well-quasi-ordered constants is good. -/
theorem good_of_cw : ∀ e, CW e → Good e
  | .const _ _ _,h => good_const h
  | .hole,_ => good_hole
  | .sum a b,h => good_sum (good_of_cw a h.1) (good_of_cw b h.2)
  | .prod a b,h => good_prod (good_of_cw a h.1) (good_of_cw b h.2)
  | .list a,h => good_list (good_of_cw a h)
  | .top,_ => good_top'
/-- For a constant it is exact. -/
theorem good_const_iff {Q : Type} {r : Q → Q → Prop} {P : Set Q} : Good (.const Q r P) ↔ WqOn r P := by
  refine ⟨fun h f hf => ?_,good_const⟩
  have : Wq (fun _ _ : Unit => True) := fun _ => ⟨0,1,by omega,trivial⟩
  exact good_wq h this fun n => ⟨f n,hf n⟩
theorem not_good : ¬ Good (.const ℕ Eq Set.univ) := fun h => by
  obtain ⟨i,j,ij,q⟩ := good_const_iff.mp h id fun _ => trivial
  exact absurd q ij.ne
/-- The claim `Nst` is false for a code that is not good. -/
theorem not_nst : ¬ Nst (.const ℕ Eq Set.univ) (fun _ _ : Empty => True) Set.univ := fun h => by
  obtain ⟨i,j,ij,q⟩ := h ℕ (fun n => ⟨n,trivial⟩) (fun _ => 0) Eq ⟨fun _ _ _ m => (List.not_mem_nil m).elim,fun _ r => r.elim,fun _ _ q => q⟩ id
  exact absurd q ij.ne

/-- `der e K` is a cover, not exact: with code `top` it holds elements that lie above `K`. Here `K` is two rows side by side; the word of `K` forgets the depths. -/
theorem der_not_exact : ∃ (K : Fo Unit) (a : Ob (der (X:=Unit) Unit (fun _ _ => True) .top K) Unit), rel (fun _ _ => True) .top K (bk (fun y : Unit => y) .top K a) :=
  ⟨.br .nil (.br .nil .nil),([.inr ([] : List _),.inr ([] : List _)] : List (Unit ⊕ List (Unit ⊕ {q : Empty // q ∈ Set.univ}))),
    show FoR (fun _ _ => True) (.br .nil (.br .nil .nil)) (.br .nil (.br .nil .nil)) from .br' (.nil _) (.br' (.nil _) (.nil _))⟩

/-! ## 2. Maps of rows -/
def Pos : Tn → Type
  | .nil => Empty
  | .cons _ t r => Option (Pos t) ⊕ Pos r
/-- `p` is `q` or on the way from `q` to the root. -/
def An : (F : Tn) → Pos F → Pos F → Prop
  | .nil,p,_ => p.elim
  | .cons _ _ _,.inl none,.inl _ => True
  | .cons _ _ _,.inl (some _),.inl none => False
  | .cons _ t _,.inl (some p),.inl (some q) => An t p q
  | .cons _ _ r,.inr p,.inr q => An r p q
  | .cons _ _ _,.inl _,.inr _ => False
  | .cons _ _ _,.inr _,.inl _ => False
/-- `p` comes before `q` in the list of rows. -/
def Bf : (F : Tn) → Pos F → Pos F → Prop
  | .nil,p,_ => p.elim
  | .cons _ _ _,.inl _,.inl none => False
  | .cons _ _ _,.inl none,.inl (some _) => True
  | .cons _ t _,.inl (some p),.inl (some q) => Bf t p q
  | .cons _ _ r,.inr p,.inr q => Bf r p q
  | .cons _ _ _,.inl _,.inr _ => True
  | .cons _ _ _,.inr _,.inl _ => False
def lab : (F : Tn) → Pos F → ℕ
  | .nil,p => p.elim
  | .cons l _ _,.inl none => l
  | .cons _ t _,.inl (some p) => lab t p
  | .cons _ _ r,.inr p => lab r p
/-- An embedding that keeps branches apart: the order of the rows, ancestors both ways, meets go to meets (`mt`, also for the common root below the forest), labels by `ρ`,
and all labels from the image of the parent up to the image of a row are at least its label (from the start for a row at the root). -/
structure GE (ρ : ℕ → ℕ → Prop) (F G : Tn) (f : Pos F → Pos G) : Prop where
  bf : ∀ p q, Bf F p q → Bf G (f p) (f q)
  an : ∀ p q, An F p q ↔ An G (f p) (f q)
  mt : ∀ p q x, An G x (f p) → An G x (f q) → ∃ c, An F c p ∧ An F c q ∧ An G x (f c)
  lb : ∀ p, ρ (lab F p) (lab G (f p))
  gp : ∀ p x, An G x (f p) → (∀ c, An F c p → c ≠ p → ¬ An G x (f c)) → lab F p ≤ lab G x
/-- The rules, with a relation `ρ` for the labels of a row and its image. -/
inductive Em (ρ : ℕ → ℕ → Prop) : Tn → Tn → Prop
  | nil (G : Tn) : Em ρ .nil G
  | skip {F r : Tn} (l : ℕ) (t : Tn) : Em ρ F r → Em ρ F (.cons l t r)
  | mat {l l' : ℕ} {t t' r r' : Tn} : ρ l l' → Em ρ t t' → Em ρ r r' → Em ρ (.cons l t r) (.cons l' t' r')
  | deep {l l' : ℕ} {t t' r r' : Tn} : l ≤ l' → Em ρ (.cons l t .nil) t' → Em ρ r r' → Em ρ (.cons l t r) (.cons l' t' r')
theorem em_of_gs {F G : Tn} (h : Gs F G) : Em (· ≤ ·) F G := by
  induction h with
  | nil G => exact .nil G
  | skip l t _ ih => exact .skip l t ih
  | mat a _ _ ih ih' => exact .mat a ih ih'
  | deep a _ _ ih ih' => exact .deep a ih ih'
theorem em_map {ρ : ℕ → ℕ → Prop} (hρ : ∀ a b, ρ a b → a ≤ b) {F G : Tn} (h : Em ρ F G) : ∃ f, GE ρ F G f := by
  induction h with
  | nil G => exact ⟨fun p => p.elim,⟨fun p => p.elim,fun p => p.elim,fun p => p.elim,fun p => p.elim,fun p => p.elim⟩⟩
  | skip l t _ ih =>
    obtain ⟨f,M⟩ := ih
    refine ⟨fun p => .inr (f p),⟨M.bf,M.an,?_,M.lb,?_⟩⟩
    · rintro p q ((_|x)|x) a b
      · exact (show False from a).elim
      · exact (show False from a).elim
      · exact M.mt p q x a b
    · rintro p ((_|x)|x) a b
      · exact (show False from a).elim
      · exact (show False from a).elim
      · exact M.gp p x a b
  | @mat l l' t t' r r' a _ _ ih ih' =>
    obtain ⟨g,M⟩ := ih; obtain ⟨h,M'⟩ := ih'
    refine ⟨fun p => match p with | .inl none => .inl none | .inl (some p) => .inl (some (g p)) | .inr p => .inr (h p),⟨?_,?_,?_,?_,?_⟩⟩
    · rintro ((_|p)|p) ((_|q)|q) k <;> first | exact k.elim | trivial | exact M.bf p q k | exact M'.bf p q k
    · rintro ((_|p)|p) ((_|q)|q) <;> first | exact Iff.rfl | exact M.an p q | exact M'.an p q
    · rintro ((_|p)|p) ((_|q)|q) ((_|x)|x) k k' <;> first
        | exact k.elim
        | exact k'.elim
        | exact ⟨.inl none,trivial,trivial,trivial⟩
        | (obtain ⟨c,h1,h2,h3⟩ := M.mt p q x k k'; exact ⟨.inl (some c),h1,h2,h3⟩)
        | (obtain ⟨c,h1,h2,h3⟩ := M'.mt p q x k k'; exact ⟨.inr c,h1,h2,h3⟩)
    · rintro ((_|p)|p)
      · exact a
      · exact M.lb p
      · exact M'.lb p
    · rintro ((_|p)|p) ((_|x)|x) k H
      · exact hρ _ _ a
      · exact k.elim
      · exact k.elim
      · exact (H (.inl none) trivial (fun h => by cases h) trivial).elim
      · exact M.gp p x k fun c h1 h2 => H (.inl (some c)) h1 fun h => h2 (by cases h; rfl)
      · exact k.elim
      · exact k.elim
      · exact k.elim
      · exact M'.gp p x k fun c h1 h2 => H (.inr c) h1 fun h => h2 (by cases h; rfl)
  | @deep l l' t t' r r' a _ _ ih ih' =>
    obtain ⟨g,M⟩ := ih; obtain ⟨h,M'⟩ := ih'
    refine ⟨fun p => match p with | .inl p => .inl (some (g (.inl p))) | .inr p => .inr (h p),⟨?_,?_,?_,?_,?_⟩⟩
    · rintro (p|p) (q|q) k
      · exact M.bf (.inl p) (.inl q) (by rcases p with _|p <;> rcases q with _|q <;> exact k)
      · trivial
      · exact k.elim
      · exact M'.bf p q k
    · rintro (p|p) (q|q)
      · refine Iff.trans ?_ (M.an (.inl p) (.inl q))
        rcases p with _|p <;> rcases q with _|q <;> exact Iff.rfl
      · rcases p with _|p <;> exact Iff.rfl
      · exact Iff.rfl
      · exact M'.an p q
    · rintro (p|p) (q|q) ((_|x)|x) k k'
      · exact ⟨.inl none,trivial,trivial,trivial⟩
      · obtain ⟨c|c,h1,h2,h3⟩ := M.mt (.inl p) (.inl q) x k k'
        · refine ⟨.inl c,?_,?_,h3⟩
          · rcases c with _|c <;> rcases p with _|p <;> exact h1
          · rcases c with _|c <;> rcases q with _|q <;> exact h2
        · exact c.elim
      all_goals first
        | exact k.elim
        | exact k'.elim
        | (obtain ⟨c,h1,h2,h3⟩ := M'.mt p q x k k'; exact ⟨.inr c,h1,h2,h3⟩)
    · rintro ((_|p)|p)
      · exact M.lb (.inl none)
      · exact M.lb (.inl (some p))
      · exact M'.lb p
    · rintro (p|p) ((_|x)|x) k H
      · rcases p with _|p
        · exact a
        · exact (H (.inl none) trivial (fun h => by cases h) trivial).elim
      · have := M.gp (.inl p) x k fun c h1 h2 => by
          rcases c with c|c
          · exact H (.inl c) (by rcases c with _|c <;> rcases p with _|p <;> exact h1) fun h => h2 (by cases h; rfl)
          · exact c.elim
        rcases p with _|p <;> exact this
      · exact k.elim
      · exact k.elim
      · exact k.elim
      · exact M'.gp p x k fun c h1 h2 => H (.inr c) h1 fun h => h2 (by cases h; rfl)
/-- **`gs_wq` for maps.** -/
theorem gs_maps (F : ℕ → Tn) : ∃ i j f, i < j ∧ GE (· ≤ ·) (F i) (F j) f := by
  obtain ⟨i,j,ij,h⟩ := gs_wq F
  obtain ⟨f,M⟩ := em_map (fun _ _ h => h) (em_of_gs h)
  exact ⟨i,j,f,ij,M⟩

/-! ## 3. Finitely many labels that are kept: vertex labels, root to root -/
/-- Smaller than `n`: equal; from `n` on: at least. -/
def Kp (n a b : ℕ) : Prop := a ≤ b ∧ min a n = min b n
theorem kp_wq (n : ℕ) : Wq fun a b : ℕ => min a n = min b n := fun f => by
  obtain ⟨i,j,ij,h⟩ := Finite.exists_ne_map_eq_of_infinite fun k => (⟨min (f k) n,by omega⟩ : Fin (n+1))
  have h := congrArg Fin.val h
  rcases Nat.lt_or_gt_of_ne ij with q|q
  · exact ⟨i,j,q,h⟩
  · exact ⟨j,i,q,h.symm⟩
def tL : Tn → List (Item (ℕ × Tn) Empty)
  | .nil => []
  | .cons l t r => .inr (l,(l,t)) :: tL r
abbrev cd (n : ℕ) : Code := .prod (.const ℕ (fun a b => min a n = min b n) Set.univ) (.list .hole)
def nd (n : ℕ) (a : ℕ × Tn) : Ob (cd n) (Item (ℕ × Tn) Empty) := (⟨a.1,trivial⟩,tL a.2)
def lv (n : ℕ) (a b : ℕ × Tn) : Prop := min a.1 n = min b.1 n ∧ Em (Kp n) a.2 b.2
theorem tl_mem {n l l' : ℕ} {a b : Tn} (h : l ≤ l') (q : lv n (l,a) (l',b) ∨ Em (Kp n) (.cons l a .nil) b) : ∀ F, .inr (l',(l',b)) ∈ tL F → Em (Kp n) (.cons l a .nil) F
  | .cons k t r,m => by
    rcases List.mem_cons.mp m with e|m
    · cases e; exact q.elim (fun q => .mat ⟨h,q.1⟩ q.2 (.nil _)) fun q => .deep h q (.nil _)
    · exact .skip _ _ (tl_mem h q r m)
theorem tl_lab : ∀ (F : Tn) (l : ℕ) (b : ℕ × Tn), .inr (l,b) ∈ tL F → b.1 = l ∧ tnSz b.2 < tnSz F
  | .cons k t r,l,b,m => by
    rcases List.mem_cons.mp m with e|m
    · cases e; exact ⟨rfl,by simp only [tnSz]; omega⟩
    · have := tl_lab r l b m; exact ⟨this.1,by simp only [tnSz]; omega⟩
theorem lv_wq (n : ℕ) : Wq (lv n) := by
  have hm : ∀ a, its (cd n) (nd n a) = tL a.2 := fun a => (List.nil_append _).trans (list_hole _)
  refine nest (R:=Empty) (rR:=fun _ _ => True) (P:=Set.univ) (good_prod (good_all (kp_wq n)) (good_list good_hole)) (fun f _ => (f 0).elim) (ℕ × Tn) (nd n) (fun a => tnSz a.2) (lv n)
    ⟨fun a l b m => by rw [hm] at m; exact (tl_lab _ _ _ m).2,fun _ _ _ => trivial,?_⟩
  intro a b q
  have one : ∀ x y, IR (cd n) (fun _ _ => True) (nd n) (lv n) x y → ∀ l a l' b, x = .inr (l,(l,a)) → y = .inr (l',(l',b)) → l ≤ l' ∧ (lv n (l,a) (l',b) ∨ Em (Kp n) (.cons l a .nil) b) := by
    intro x y h
    induction h with
    | leaf => intro _ _ _ _ h; cases h
    | edge p q => intro _ _ _ _ h h'; cases h; cases h'; exact ⟨p,.inl q⟩
    | @deep x z l' b m o _ ih =>
      intro l a k c h h'
      cases h; cases h'
      rw [hm] at m
      rcases z with z|⟨k,k',c⟩
      · exact z.elim
      · obtain rfl : k' = k := (tl_lab _ _ _ m).1
        have := ih _ _ _ _ rfl rfl
        exact ⟨o,.inr (tl_mem this.1 this.2 _ m)⟩
  refine ⟨q.1,?_⟩
  replace q : List.SublistForall₂ (IR (cd n) (fun _ _ => True) (nd n) (lv n)) (tL a.2) (tL b.2) := q.2
  generalize a.2 = F, b.2 = G at q
  generalize hx : tL F = x, hy : tL G = y at q
  induction q generalizing F G with
  | nil => cases F with
    | nil => exact .nil _
    | cons => cases hx
  | cons q _ ih =>
    cases F with
    | nil => cases hx
    | cons l t r =>
    cases G with
    | nil => cases hy
    | cons l' t' r' =>
    cases hx; cases hy
    obtain ⟨h,q|q⟩ := one _ _ q _ _ _ _ rfl rfl
    · exact .mat ⟨h,q.1⟩ q.2 (ih _ _ rfl rfl)
    · exact .deep h q (ih _ _ rfl rfl)
  | cons_right _ ih =>
    cases G with
    | nil => cases hy
    | cons l' t' r' => cases hy; exact .skip _ _ (ih _ _ hx rfl)
/-- **Labels up to `n` that are kept.** A tree with labels at the vertices is a label `k i` at the root and a forest `F i`; the label of an edge is the label of the vertex above it.
The root goes to the root, all labels are kept, branches stay apart, and the vertices strictly between the images of `u` and its child `v` have at least the label of `v`. -/
theorem kept (n : ℕ) (k : ℕ → ℕ) (F : ℕ → Tn) (hk : ∀ i, k i ≤ n) (hF : ∀ i p, lab (F i) p ≤ n) : ∃ i j f, i < j ∧ k i = k j ∧ GE Eq (F i) (F j) f := by
  obtain ⟨i,j,ij,h,e⟩ := lv_wq n fun i => (k i,F i)
  obtain ⟨f,M⟩ := em_map (fun _ _ h => h.1) e
  refine ⟨i,j,f,ij,?_,⟨M.bf,M.an,M.mt,fun p => ?_,M.gp⟩⟩
  · have := hk i; have := hk j; change min (k i) n = min (k j) n at h; omega
  · have h1 : min (lab (F i) p) n = min (lab (F j) (f p)) n := (M.lb p).2
    have h2 := hF i p; have h3 := hF j (f p)
    show lab (F i) p = lab (F j) (f p)
    omega

/-! ## 4. The condition on the gap is not empty -/
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest (Gr Par Up UMap)
/-- One edge with label 1, and a path with labels 0, 1: no map, because of the gap only. -/
theorem gap_bites : ¬ ∃ f, UMap (fun r => r) (fun _ => (1:ℕ∞)) 3 (fun r => r) (fun r => if r = 3 then (0:ℕ∞) else 1) 4 f := by
  rintro ⟨f,M⟩
  have h2 := M.two; have h3 := M.mono 2 3 le_rfl (by omega) le_rfl; have h4 := M.le 3 (by omega) le_rfl
  have P : Par (fun r => r) 2 3 := ⟨by omega,rfl,fun r a _ => a⟩
  obtain h|h : f 3 = 3 ∨ f 3 = 4 := by omega
  · have := M.num 3 le_rfl le_rfl; rw [h] at this; simp at this
  · have := M.gap 2 3 le_rfl le_rfl P 3 (by omega) ⟨by omega,fun r a _ => a⟩; simp at this
/-- Two children of the root go to a row and the row above it: allowed in `GapThm`. -/
theorem two_on_path : ∃ f, UMap (fun r => if r = 2 then 0 else 1) (fun _ => (0:ℕ∞)) 4 (fun r => r-2) (fun _ => (0:ℕ∞)) 4 f :=
  ⟨id,rfl,fun _ _ _ h _ => h,fun _ _ h => h,fun _ _ _ => le_rfl,fun z i a b P => ⟨P.1,fun r p _ => by simp only [id] at p ⊢; omega⟩,fun _ _ _ _ _ _ _ _ => le_rfl⟩
end Audit17
#print axioms Audit17.good_of_cw
#print axioms Audit17.good_const_iff
#print axioms Audit17.not_nst
#print axioms Audit17.gs_maps
#print axioms Audit17.kept
#print axioms Audit17.gap_bites
#print axioms Audit17.two_on_path
#print axioms Audit17.der_not_exact

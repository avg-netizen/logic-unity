import Mathlib

/-!
# Buchholz's hydra with labels from any well-order, leaves stop where they like

Forests `G ι` with labels from `ι`. One call takes the last leaf, of label `κ`, away (`off`), or copies the
part of its parent that is left beside the parent (`side`), or gives the leaf a smaller label `i`, and
copies with it any part `A` of the path on which all labels are greater than `i`, nested (`go`).

* `hydra_wf`: **all runs end**, for every well-order `ι` with a least element.
* `code`, `lb_wf`: a system in which each point carries a kind (a number) and a label. A leaf of kind
  `k + 1` becomes a point of kind `k` with any label below `N`, and passes only points with greater
  labels. **All runs end.** So a rule about kinds ends as soon as labels can be read off when points are
  made, such that leaves pass only points with greater labels than the new one.

The proof is that of `FoothillKinds` (inductive classes, one for each label), with a shorter list of
clauses, because leaves may stop where they like.
-/

namespace LogicUnity.FoothillLabels
open Relation

inductive G (ι : Type*) | nil | pt (S : G ι) (k : ι) (X : G ι)
open G
variable {ι : Type*}
/-- A path, the innermost point first. -/
abbrev Cx (ι : Type*) := List (G ι × ι)
def plug : Cx ι → G ι → G ι | [], X => X | (P, k) :: C, X => plug C (pt P k X)
def it (S : G ι) (i : ι) (A : Cx ι) : ℕ → G ι | 0 => S | n + 1 => pt S i (plug A (it S i A n))
def rep (P : G ι) (j : ι) (S : G ι) : ℕ → G ι | 0 => pt P j S | n + 1 => pt (rep P j S n) j S
/-- `z` behind `S`. -/
def app (S : G ι) : G ι → G ι | nil => S | pt T k X => pt (app S T) k X

theorem plug_app : ∀ (A B : Cx ι) (X), plug (A ++ B) X = plug B (plug A X)
  | [], _, _ => rfl
  | (P, k) :: A, B, X => plug_app A B (pt P k X)
theorem plug_ne : ∀ (C : Cx ι) {X}, X ≠ nil → plug C X ≠ nil
  | [], _, h => h
  | (P, k) :: C, _, _ => plug_ne C (by simp)
theorem snoc (C : Cx ι) (P) (v : ι) (Y) : pt P v (plug C Y) = plug (C ++ [(P, v)]) Y := by
  rw [plug_app]; rfl

/-- The last leaf and the way to it. -/
def lf : G ι → Cx ι → Option (Cx ι × G ι × ι)
  | nil, _ => none
  | pt S k nil, C => some (C, S, k)
  | pt S k (pt T l X), C => lf (pt T l X) ((S, k) :: C)
theorem lf_pt (S : G ι) (k) {X} (h : X ≠ nil) (C) : lf (pt S k X) C = lf X ((S, k) :: C) := by
  cases X with
  | nil => exact absurd rfl h
  | pt => rfl
theorem lf_plug : ∀ (C D : Cx ι) {X}, X ≠ nil → lf (plug C X) D = lf X (C ++ D)
  | [], _, _, _ => rfl
  | (P, k) :: C, D, X, h => by
    show lf (plug C (pt P k X)) D = _
    rw [lf_plug C D (by simp), lf_pt _ _ h]; rfl
theorem plug_inj {C C' : Cx ι} {S S' i i'} (h : plug C (pt S i nil) = plug C' (pt S' i' nil)) :
    C = C' ∧ S = S' ∧ i = i' := by
  have := congrArg (lf · []) h
  simp only [lf_plug _ _ (show pt S i nil ≠ nil by simp), lf_plug _ _ (show pt S' i' nil ≠ nil by simp),
    lf, List.append_nil, Option.some.injEq, Prod.mk.injEq] at this
  exact this
theorem leaf_ex : ∀ X : G ι, X ≠ nil → ∃ C S κ, X = plug C (pt S κ nil)
  | nil, h => absurd rfl h
  | pt S κ nil, _ => ⟨[], S, κ, rfl⟩
  | pt S κ (pt T l Y), _ => by
    obtain ⟨C, S', κ', e⟩ := leaf_ex (pt T l Y) (by simp)
    exact ⟨C ++ [(S, κ)], S', κ', by rw [plug_app, ← e]; rfl⟩

/-! ### Forests side by side -/

theorem nil_app (z : G ι) : app nil z = z := by
  induction z with
  | nil => rfl
  | pt T k X ih _ => simp [app, ih]
theorem app_assoc (S T z : G ι) : app S (app T z) = app (app S T) z := by
  induction z with
  | nil => rfl
  | pt U k X ih _ => simp [app, ih]
theorem app_rep (T P : G ι) (j S) (k : ℕ) : app T (rep P j S k) = rep (app T P) j S k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep, app, ih]
/-- `T` put before the outermost point. -/
def al (T : G ι) : Cx ι → Cx ι
  | [] => []
  | [(P, k)] => [(app T P, k)]
  | f :: g :: C => f :: al T (g :: C)
theorem al_plug (T : G ι) : ∀ (C : Cx ι) (Y), C ≠ [] → app T (plug C Y) = plug (al T C) Y
  | [], _, h => absurd rfl h
  | [(P, k)], Y, _ => rfl
  | (P, k) :: g :: C, Y, _ => al_plug T (g :: C) (pt P k Y) (by simp)
theorem al_snoc (T P : G ι) (k) : ∀ C : Cx ι, al T (C ++ [(P, k)]) = C ++ [(app T P, k)]
  | [] => rfl
  | [g] => rfl
  | g :: g' :: C => by
    show g :: al T (g' :: C ++ [(P, k)]) = _
    rw [al_snoc T P k (g' :: C)]; rfl

section rule
variable [LinearOrder ι]
/-- One call. -/
inductive St : G ι → G ι → Prop
  | off (C S κ) : St (plug C (pt S κ nil)) (plug C S)
  | side (P j B S κ k) : St (plug ((P, j) :: B) (pt S κ nil)) (plug B (rep P j S k))
  | go (A B S κ i n) : i < κ → (∀ f ∈ A, i < f.2) → St (plug (A ++ B) (pt S κ nil)) (plug (A ++ B) (it S i A n))

/-- The classes, relative to classes `U i` for the labels in `V`. -/
inductive Cl (U : ι → G ι → Prop) (V : ι → Prop) : G ι → Prop
  | mk (X)
    (h1 : ∀ C S κ, X = plug C (pt S κ nil) → Cl U V (plug C S))
    (h2 : ∀ P j B S κ k, X = plug ((P, j) :: B) (pt S κ nil) → Cl U V (plug B (rep P j S k)))
    (h3 : ∀ A B S κ i n, X = plug (A ++ B) (pt S κ nil) → B ≠ [] → i < κ → (∀ f ∈ A, i < f.2) →
      Cl U V (plug (A ++ B) (it S i A n)))
    (h4 : ∀ C S κ i, X = plug C (pt S κ nil) → i < κ → (∀ f ∈ C, i < f.2) → V i)
    (h5 : ∀ C S κ i z, X = plug C (pt S κ nil) → i < κ → (∀ f ∈ C, i < f.2) → U i z →
      Cl U V (plug C (app S z))) : Cl U V X

theorem Cl.nil {U : ι → G ι → Prop} {V} : Cl U V nil :=
  .mk _ (fun C _ _ e => absurd e.symm (plug_ne C (by simp)))
    (fun _ _ _ _ _ _ e => absurd e.symm (plug_ne _ (by simp)))
    (fun _ _ _ _ _ _ e => absurd e.symm (plug_ne _ (by simp)))
    (fun C _ _ _ e => absurd e.symm (plug_ne C (by simp)))
    (fun C _ _ _ _ e => absurd e.symm (plug_ne C (by simp)))

theorem Cl.mono {U U' : ι → G ι → Prop} {V V' : ι → Prop} (hV : ∀ i, V i → V' i)
    (h : ∀ i, V i → ∀ z, U' i z → U i z) {X} (H : Cl U V X) : Cl U' V' X := by
  induction H with
  | mk X _ _ _ h4 _ i1 i2 i3 i5 =>
    exact .mk X i1 i2 i3 (fun C S κ i e a b => hV i (h4 C S κ i e a b))
      fun C S κ i z e a b q => i5 C S κ i z e a b (h i (h4 C S κ i e a b) z q)

/-- The class of the label `v`. -/
def W [WellFoundedLT ι] (v : ι) : G ι → Prop := Cl (fun i X => ∃ _ : i < v, W i X) (· < v)
termination_by (wellFounded_lt (α := ι)).wrap v
decreasing_by rename_i h; exact h

theorem W_iff [WellFoundedLT ι] {v : ι} {X} : W v X ↔ Cl W (· < v) X := by
  rw [W]
  exact ⟨Cl.mono (fun _ h => h) fun i hi z hz => ⟨hi, hz⟩, Cl.mono (fun _ h => h) fun i _ z hz => hz.2⟩

theorem add {U : ι → G ι → Prop} {V T X} (hT : Cl U V T) (hX : Cl U V X) : Cl U V (app T X) := by
  induction hX with
  | mk X _ _ _ h4 _ i1 i2 i3 i5 =>
    by_cases e : X = G.nil
    · rw [e]; exact hT
    obtain ⟨C, S, κ, rfl⟩ := leaf_ex X e
    rcases List.eq_nil_or_concat C with rfl | ⟨C, ⟨P, j⟩, rfl⟩
    · refine .mk _ (fun C' S' κ' e => ?_) (fun P j B S' κ' k e => ?_) (fun A B S' κ' i n e nB => ?_)
        (fun C' S' κ' i e a b => ?_) (fun C' S' κ' i z e a b q => ?_)
      all_goals
        change plug [] (pt (app T S) κ G.nil) = _ at e
        obtain ⟨e1, e2, e3⟩ := plug_inj e
      · subst e1 e2; exact i1 [] S κ rfl
      · cases e1
      · exact absurd (List.append_eq_nil_iff.1 e1.symm).2 nB
      · subst e1 e3; exact h4 [] S κ i rfl a (by simp)
      · subst e1 e2 e3
        have := i5 [] S κ i z rfl a (by simp) q
        rwa [show plug [] (app S z) = app S z from rfl, app_assoc] at this
    · rw [List.concat_eq_append] at *
      have key : ∀ Y, app T (plug (C ++ [(P, j)]) Y) = plug (C ++ [(app T P, j)]) Y := fun Y => by
        rw [al_plug T _ _ (by simp), al_snoc]
      rw [key]
      have fk : ∀ i, (∀ f ∈ C ++ [(app T P, j)], i < f.2) → ∀ f ∈ C ++ [(P, j)], i < f.2 := by
        intro i h f hf
        rcases List.mem_append.1 hf with q | q
        · exact h f (by simp [q])
        · rw [List.mem_singleton.1 q]; exact h (app T P, j) (by simp)
      refine .mk _ (fun C' S' κ' e => ?_) (fun P' j' B S' κ' k e => ?_) (fun A B S' κ' i n e nB a b => ?_)
        (fun C' S' κ' i e a b => ?_) (fun C' S' κ' i z e a b q => ?_)
      all_goals obtain ⟨e1, e2, e3⟩ := plug_inj e
      · subst e1 e2; rw [← key]; exact i1 _ S κ rfl
      · subst e2
        cases C with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at e1
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e1
          have := i2 P j [] S κ k rfl
          rwa [show plug [] (rep P j S k) = rep P j S k from rfl, app_rep] at this
        | cons g C =>
          simp only [List.cons_append, List.cons.injEq] at e1
          obtain ⟨rfl, rfl⟩ := e1
          rw [← al_snoc, ← al_plug _ _ _ (by simp)]
          exact i2 P' j' (C ++ [(P, j)]) S κ k rfl
      · subst e2 e3
        obtain ⟨B, f, rfl⟩ := (List.eq_nil_or_concat B).resolve_left nB
        rw [List.concat_eq_append, ← List.append_assoc] at e1 ⊢
        obtain ⟨rfl, e4⟩ := List.append_inj' e1 rfl
        obtain rfl := List.singleton_inj.1 e4
        rw [← key, List.append_assoc]
        exact i3 A (B ++ [(P, j)]) S κ i n (by rw [List.append_assoc]) (by simp) a b
      · subst e1 e3; exact h4 _ S κ i rfl a (fk i b)
      · subst e1 e2 e3; rw [← key]; exact i5 _ S κ i z rfl a (fk i b) q

/-! ### Every forest is in the classes -/

variable [WellFoundedLT ι]

/-- What a new point is filled with, round after round. -/
def zz (S : G ι) (i : ι) (A : Cx ι) : ℕ → G ι | 0 => nil | n + 1 => pt nil i (plug A (it S i A n))
omit [LinearOrder ι] [WellFoundedLT ι] in
theorem it_zz (S : G ι) (i A) (n : ℕ) : it S i A n = app S (zz S i A n) := by cases n <;> rfl

theorem point {X : G ι} (h : Cl W (fun _ => True) X) : ∀ v : ι, Cl W (· < v) (pt nil v X) := by
  induction h with
  | mk X _ _ _ _ _ i1 i2 i3 i5 =>
    intro v
    by_cases e : X = G.nil
    · subst e
      refine .mk _ (fun C' S' κ' e => ?_) (fun P j B S' κ' k e => ?_) (fun A B S' κ' i n e nB => ?_)
        (fun C' S' κ' i e a b => ?_) (fun C' S' κ' i z e a b q => ?_)
      all_goals
        change plug [] (pt G.nil v G.nil) = _ at e
        obtain ⟨e1, e2, e3⟩ := plug_inj e
      · subst e1 e2; exact .nil
      · cases e1
      · exact absurd (List.append_eq_nil_iff.1 e1.symm).2 nB
      · subst e3; exact a
      · subst e1 e2 e3
        show Cl W _ (app G.nil z)
        rw [nil_app]
        exact (W_iff.1 q).mono (fun _ h => h.trans a) fun _ _ _ h => h
    obtain ⟨C, S, κ, rfl⟩ := leaf_ex X e
    have io := i1 C S κ rfl v
    rw [snoc] at io ⊢
    refine .mk _ (fun C' S' κ' e => ?_) (fun P j B S' κ' k e => ?_) (fun A B S' κ' i n e nB a b => ?_)
      (fun C' S' κ' i e a b => ?_) (fun C' S' κ' i z e a b q => ?_)
    all_goals obtain ⟨e1, e2, e3⟩ := plug_inj e
    · subst e1 e2; exact io
    · subst e2
      cases C with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at e1
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e1
        show Cl W _ (rep G.nil v S k)
        induction k with
        | zero => exact io
        | succ k ihk => exact add ihk io
      | cons g C =>
        simp only [List.cons_append, List.cons.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        rw [← snoc]; exact i2 P j C S κ k rfl v
    · subst e2 e3
      obtain ⟨B, f, rfl⟩ := (List.eq_nil_or_concat B).resolve_left nB
      rw [List.concat_eq_append, ← List.append_assoc] at e1 ⊢
      obtain ⟨rfl, e4⟩ := List.append_inj' e1 rfl
      obtain rfl := List.singleton_inj.1 e4
      rw [← snoc]
      by_cases nB : B = []
      · subst nB
        rw [List.append_nil] at i5 ⊢
        have : ∀ n, W i (zz S i A n) := by
          intro n
          induction n with
          | zero => exact W_iff.2 .nil
          | succ n ihn =>
            show W i (pt G.nil i (plug A (it S i A n)))
            rw [it_zz]; exact W_iff.2 (i5 _ S κ i _ rfl a b ihn i)
        rw [it_zz]; exact i5 _ S κ i _ rfl a b (this n) v
      · exact i3 A B S κ i n rfl nB a b v
    · subst e1; exact b (G.nil, v) (by simp)
    · subst e1 e2 e3
      rw [← snoc]; exact i5 C S κ i z rfl a (fun f hf => b f (by simp [hf])) q v

/-- **Every forest is in the class.** -/
theorem all_W (X : G ι) : Cl W (fun _ => True) X := by
  induction X with
  | nil => exact .nil
  | pt S k X i1 i2 => exact add i1 ((point i2 k).mono (fun _ _ => trivial) fun _ _ _ h => h)

theorem acc_of_W {X : G ι} (h : Cl W (fun _ => False) X) : Acc (fun v w => St w v) X := by
  induction h with
  | mk X _ _ _ h4 _ i1 i2 i3 _ =>
    refine ⟨_, fun v s => ?_⟩
    cases s with
    | off C S κ => exact i1 C S κ rfl
    | side P j B S κ k => exact i2 P j B S κ k rfl
    | go A B S κ i n a b =>
      by_cases nB : B = []
      · subst nB; exact (h4 A S κ i (by rw [List.append_nil]) a b).elim
      · exact i3 A B S κ i n rfl nB a b

/-- **All runs end**, for labels from any well-order. -/
theorem hydra_wf [OrderBot ι] : WellFounded fun v w : G ι => St w v := ⟨fun X => by
  have h1 := acc_of_W ((point (all_W X) ⊥).mono (V' := fun _ => False) (fun i h => not_lt_bot h) fun _ _ _ h => h)
  refine Subrelation.accessible (r := InvImage (fun v w : G ι => St w v) (pt nil ⊥)) ?_ (InvImage.accessible (pt nil ⊥) h1)
  intro Y X s
  show St (pt nil ⊥ X) (pt nil ⊥ Y)
  cases s with
  | off C S κ => rw [snoc, snoc]; exact .off _ S κ
  | side P j B S κ k => rw [snoc, snoc]; exact .side P j (B ++ [(nil, ⊥)]) S κ k
  | go A B S κ i n a b => rw [snoc, snoc, List.append_assoc]; exact .go A (B ++ [(nil, ⊥)]) S κ i n a b⟩

/-! ### Points with a kind and a label -/

/-- Points carry a kind and a label. A leaf of kind `k + 1` becomes a point of kind `k`; it passes points
with greater labels only. -/
inductive Lb (N : ι) : G (ℕ × ι) → G (ℕ × ι) → Prop
  | off (C S κ) : Lb N (plug C (pt S κ nil)) (plug C S)
  | side (P j B S κ k) : Lb N (plug ((P, j) :: B) (pt S κ nil)) (plug B (rep P j S k))
  | go (A B S κ κ' n) : κ.1 = κ'.1 + 1 → κ'.2 < N → (∀ f ∈ A, κ'.2 < f.2.2) →
      Lb N (plug (A ++ B) (pt S κ nil)) (plug (A ++ B) (it S κ' A n))

omit [LinearOrder ι] [WellFoundedLT ι] in
def dot (a : G ι) (μ : ι) : G ι → G ι | nil => a | pt T l Y => pt a μ (pt T l Y)
def rs (N : ι) : ℕ → G ι | 0 => nil | i + 1 => pt (rs N i) N nil
/-- The code: `N ( reserve, label ( contents ) )`. -/
def co (N : ι) : G (ℕ × ι) → G ι
  | nil => nil
  | pt S κ X => pt (co N S) N (dot (rs N κ.1) κ.2 (co N X))
def cc (N : ι) : Cx (ℕ × ι) → Cx ι
  | [] => []
  | (P, κ) :: C => (rs N κ.1, κ.2) :: (co N P, N) :: cc N C

section code
variable (N : ι)
local notation:50 a " ⟶* " b => ReflTransGen St a b

omit [WellFoundedLT ι] in
theorem wipe : ∀ (X : G ι) (C : Cx ι), plug C X ⟶* plug C nil
  | nil, _ => .refl
  | pt S k X, C => ((wipe X ((S, k) :: C)).tail (.off C S k)).trans (wipe S C)
omit [WellFoundedLT ι] in
theorem drop (C : Cx ι) (S k X) : plug C (pt S k X) ⟶* plug C S :=
  (wipe X ((S, k) :: C)).tail (.off C S k)
omit [WellFoundedLT ι] in
theorem dot_le (C : Cx ι) (a μ Y) : plug C (pt a μ Y) ⟶* plug C (dot a μ Y) := by
  cases Y with
  | nil => exact .single (.off C a μ)
  | pt => exact .refl
omit [LinearOrder ι] [WellFoundedLT ι] in
theorem dot_ne (a : G ι) (μ) {Y} (h : Y ≠ nil) : dot a μ Y = pt a μ Y := by
  cases Y with
  | nil => exact absurd rfl h
  | pt => rfl
omit [LinearOrder ι] [WellFoundedLT ι] in
theorem co_ne {X : G (ℕ × ι)} (h : X ≠ nil) : co N X ≠ nil := by
  cases X with
  | nil => exact absurd rfl h
  | pt => simp [co]
omit [LinearOrder ι] [WellFoundedLT ι] in
theorem cc_app (A B : Cx (ℕ × ι)) : cc N (A ++ B) = cc N A ++ cc N B := by
  induction A with
  | nil => rfl
  | cons f A ih => simp [cc, ih]
omit [LinearOrder ι] [WellFoundedLT ι] in
theorem co_plug : ∀ (C : Cx (ℕ × ι)) {X}, X ≠ nil → co N (plug C X) = plug (cc N C) (co N X)
  | [], _, _ => rfl
  | (P, κ) :: C, X, h => by
    show co N (plug C (pt P κ X)) = _
    rw [co_plug C (by simp), co, dot_ne _ _ (co_ne N h)]; rfl
omit [WellFoundedLT ι] in
theorem co_le (C : Cx (ℕ × ι)) (X) (D : Cx ι) : plug D (plug (cc N C) (co N X)) ⟶* plug D (co N (plug C X)) := by
  by_cases h : X = nil
  · subst h
    cases C with
    | nil => exact .refl
    | cons f C =>
      obtain ⟨P, κ⟩ := f
      show plug D (plug (cc N C) (pt (co N P) N (pt (rs N κ.1) κ.2 nil))) ⟶* plug D (co N (plug C (pt P κ nil)))
      rw [co_plug N C (by simp), show co N (pt P κ nil) = pt (co N P) N (dot (rs N κ.1) κ.2 nil) from rfl]
      have := dot_le ((co N P, N) :: (cc N C ++ D)) (rs N κ.1) κ.2 nil
      simpa only [plug, plug_app] using this
  · rw [co_plug N C h]
omit [WellFoundedLT ι] in
theorem it_le (S κ) (A : Cx (ℕ × ι)) : ∀ n (C : Cx ι),
    plug C (pt (co N S) N (it (rs N κ.1) κ.2 ((co N S, N) :: cc N A) n)) ⟶* plug C (co N (it S κ A n))
  | 0, C => drop C _ _ _
  | n + 1, C => by
    have h1 := it_le S κ A n (cc N A ++ (rs N κ.1, κ.2) :: (co N S, N) :: C)
    rw [plug_app, plug_app] at h1
    have h2 := co_le N A (it S κ A n) ((rs N κ.1, κ.2) :: (co N S, N) :: C)
    exact (h1.trans h2).trans (dot_le ((co N S, N) :: C) _ _ _)
omit [LinearOrder ι] [WellFoundedLT ι] in
theorem co_rep (P j S) : ∀ k, co N (rep P j S k) = rep (co N P) N (dot (rs N j.1) j.2 (co N S)) k
  | 0 => rfl
  | k + 1 => by show pt (co N (rep P j S k)) N _ = _; rw [co_rep P j S k]; rfl
omit [LinearOrder ι] [WellFoundedLT ι] in
theorem rep_ne (P : G ι) (j S k) : rep P j S k ≠ nil := by cases k <;> simp [rep]

omit [WellFoundedLT ι] in
theorem code {w v} (s : Lb N w v) : TransGen St (co N w) (co N v) := by
  cases s with
  | off C S κ =>
    rw [co_plug N C (by simp)]
    have h1 : plug (cc N C) (co N (pt S κ nil)) ⟶* plug (cc N C) (pt (co N S) N nil) :=
      wipe _ ((co N S, N) :: cc N C)
    exact (TransGen.tail' h1 (.off _ _ _)).trans_left (co_le N C S [])
  | side P j B S κ k =>
    rw [show plug ((P, j) :: B) (pt S κ nil) = plug B (pt P j (pt S κ nil)) from rfl, co_plug N B (by simp),
      co_plug N B (rep_ne P j S k), co_rep]
    set C := cc N B
    show TransGen St (plug C (pt (co N P) N (pt (rs N j.1) j.2 (pt (co N S) N (rs N κ.1))))) _
    by_cases e : co N S = nil
    · rw [e]
      exact TransGen.tail' (wipe _ ((rs N j.1, j.2) :: (co N P, N) :: C)) (.side (co N P) N C (rs N j.1) j.2 k)
    · rw [dot_ne _ _ e]
      have h1 : plug C (pt (co N P) N (pt (rs N j.1) j.2 (pt (co N S) N (rs N κ.1)))) ⟶*
          plug C (pt (co N P) N (pt (rs N j.1) j.2 (pt (co N S) N nil))) :=
        wipe _ ((co N S, N) :: (rs N j.1, j.2) :: (co N P, N) :: C)
      have h2 : St (plug C (pt (co N P) N (pt (rs N j.1) j.2 (pt (co N S) N nil))))
          (plug C (pt (co N P) N (pt (pt (rs N j.1) j.2 (co N S)) j.2 (co N S)))) :=
        .side (rs N j.1) j.2 ((co N P, N) :: C) (co N S) N 1
      have h3 := wipe (co N S) ((pt (rs N j.1) j.2 (co N S), j.2) :: (co N P, N) :: C)
      exact TransGen.tail ((TransGen.tail' h1 h2).trans_left h3) (.side (co N P) N C _ j.2 k)
  | go A B S κ κ' n hk hN hA =>
    rw [co_plug N _ (by simp), cc_app]
    show TransGen St (plug (cc N A ++ cc N B) (pt (co N S) N (rs N κ.1))) _
    rw [hk]
    have pass : ∀ A : Cx (ℕ × ι), (∀ f ∈ A, κ'.2 < f.2.2) → ∀ f ∈ cc N A, κ'.2 < f.2 := by
      intro A
      induction A with
      | nil => simp [cc]
      | cons g A ih =>
        intro q f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact q g (by simp)
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact hN
          · exact ih (fun f hf => q f (by simp [hf])) f hf
    have a := St.go ((co N S, N) :: cc N A) (cc N B) (rs N κ'.1) N κ'.2 n hN (by
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hN
      · exact pass A hA f hf)
    refine (TransGen.single a).trans_left ((it_le N S κ' A n (cc N A ++ cc N B)).trans ?_)
    rw [← cc_app]
    exact co_le N (A ++ B) _ []

/-- **Labels that are read off when a point is made are enough.** -/
theorem lb_wf [OrderBot ι] : WellFounded fun v w => Lb N w v :=
  Subrelation.wf (fun {_ _} s => transGen_swap.1 (code N s)) (InvImage.wf (co N) hydra_wf.transGen)
end code
end rule
end LogicUnity.FoothillLabels

#print axioms LogicUnity.FoothillLabels.hydra_wf
#print axioms LogicUnity.FoothillLabels.lb_wf

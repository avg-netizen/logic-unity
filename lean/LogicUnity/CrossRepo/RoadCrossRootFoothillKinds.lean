import LogicUnity.CrossRepo.RoadFootReachMono

/-!
# Raised copies with any reach end: one class of forests for each kind

The systems of `RoadFootReachMono` (one row, last leaf changed, raised copies). There the ending of the
runs with greatest reach is a hypothesis. Here it is proved, for all finite kinds, by the method of
Buchholz (1987) for his hydra: a control, not a new fact.

For each kind `v` let `W v` be the least class of forests that contains a forest

* as soon as it contains all that the forest calls, if the last leaf stops inside the forest;
* as soon as it contains all forests made by putting a member of `W i` in place of the last leaf, if
  this leaf has kind `i + 1 ≤ v` and passes everything.

So `W v` is defined from the classes `W i`, `i < v`. This number `v` is the only quantity that falls.

* `all_W`: every forest is in the class without a bound on `v`.
* `max_wf`: all runs with greatest reach end.
* `free_wf`, `bd_wf`: so do all runs if the leaves may stop where they like, and for every bound on
  the reach, whatever it is for each kind.
* `endless`: the limit of this. If for one `i` the leaves of kind `i + 1` may also pass the points of
  kind `i` (the points which they become), there is a run without end:
  `i(o i(… i(o)))` with `j` empty points `i` calls the same with `j + 1`, for the leaf `o` of kind `i + 1`.
-/

namespace LogicUnity.FoothillKinds
open LogicUnity.CrossRepo.RoadFootReachMono LogicUnity.CrossRepo.RoadFootReachMono.F

/-- `z` put behind `S`. -/
def app (S : F) : F → F | nil => S | pt T k X => pt (app S T) k X

theorem nil_app (z : F) : app nil z = z := by
  induction z with
  | nil => rfl
  | pt T k X ih _ => simp [app, ih]
theorem app_assoc (S T z : F) : app S (app T z) = app (app S T) z := by
  induction z with
  | nil => rfl
  | pt U k X ih _ => simp [app, ih]

/-- The classes, relative to classes `U i` for smaller kinds. -/
inductive Cl (U : ℕ → F → Prop) (v : ℕ∞) : F → Prop
  | nil : Cl U v nil
  | top (S) : Cl U v S → Cl U v (pt S 0 nil)
  | zero (P j B S) : (∀ k, Cl U v (plug B (rep P j S k))) → Cl U v (plug ((P, j) :: B) (pt S 0 nil))
  | go (A : Ctx) (P j) (B : Ctx) (S i) : (∀ f ∈ A, i + 1 ≤ f.2) → j < i + 1 →
      (∀ n, Cl U v (plug (A ++ (P, j) :: B) (it S i A n))) → Cl U v (plug (A ++ (P, j) :: B) (pt S (i + 1) nil))
  | typ (A : Ctx) (S) (i : ℕ) : (i : ℕ∞) < v → (∀ f ∈ A, i + 1 ≤ f.2) →
      (∀ z, U i z → Cl U v (plug A (app S z))) → Cl U v (plug A (pt S (i + 1) nil))

theorem Cl.mono {U U' : ℕ → F → Prop} {v v' : ℕ∞} (hv : v ≤ v')
    (h : ∀ i : ℕ, (i : ℕ∞) < v → ∀ z, U' i z → U i z) {X} (H : Cl U v X) : Cl U' v' X := by
  induction H with
  | nil => exact .nil
  | top S _ ih => exact .top S ih
  | zero P j B S _ ih => exact .zero P j B S ih
  | go A P j B S i a b _ ih => exact .go A P j B S i a b ih
  | typ A S i a b _ ih => exact .typ A S i (a.trans_le hv) b fun z hz => ih z (h i a z hz)

/-- The class of kind `v`. -/
def W (v : ℕ) : F → Prop := Cl (fun i X => ∃ _ : i < v, W i X) v
termination_by v

theorem W_iff {v : ℕ} {X} : W v X ↔ Cl W v X := by
  rw [W]
  exact ⟨Cl.mono le_rfl fun i hi z hz => ⟨by exact_mod_cast hi, hz⟩,
    Cl.mono le_rfl fun i _ z hz => hz.2⟩

/-! ### Forests side by side -/

/-- `T` put before the outermost point. -/
def al (T : F) : Ctx → Ctx
  | [] => []
  | [(P, k)] => [(app T P, k)]
  | f :: g :: C => f :: al T (g :: C)

theorem al_plug (T : F) : ∀ (C : Ctx) (Y : F), C ≠ [] → app T (plug C Y) = plug (al T C) Y
  | [], _, h => absurd rfl h
  | [(P, k)], Y, _ => rfl
  | (P, k) :: g :: C, Y, _ => al_plug T (g :: C) (pt P k Y) (by simp)
theorem al_cons (T : F) (P k) (C : Ctx) : ∃ P' C', al T ((P, k) :: C) = (P', k) :: C' := by
  cases C with
  | nil => exact ⟨_, _, rfl⟩
  | cons g C => exact ⟨_, _, rfl⟩
theorem al_app (T : F) (f) (B : Ctx) : ∀ A : Ctx, al T (A ++ f :: B) = A ++ al T (f :: B)
  | [] => rfl
  | [g] => rfl
  | g :: g' :: A => by
    show g :: al T (g' :: A ++ f :: B) = _
    rw [al_app T f B (g' :: A)]; rfl
theorem al_kind (T : F) (n : ℕ) : ∀ C : Ctx, (∀ f ∈ C, n ≤ f.2) → ∀ f ∈ al T C, n ≤ f.2
  | [], _ => by simp [al]
  | [(P, k)], h => by simpa [al] using h
  | f :: g :: C, h => by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact h _ (by simp)
    · exact al_kind T n (g :: C) (fun f hf => h f (List.mem_cons_of_mem _ hf)) e he
theorem app_rep (T P : F) (j S) (k : ℕ) : app T (rep P j S k) = rep (app T P) j S k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep, app, ih]

theorem add {U v T X} (hT : Cl U v T) (hX : Cl U v X) : Cl U v (app T X) := by
  induction hX with
  | nil => exact hT
  | top S _ ih => exact .top _ ih
  | zero P j B S _ ih =>
    cases B with
    | nil =>
      refine .zero (app T P) j [] S fun k => ?_
      have := ih k
      rwa [show plug [] (rep P j S k) = rep P j S k from rfl, app_rep] at this
    | cons g B =>
      rw [al_plug _ _ _ (by simp)]
      refine .zero P j (al T (g :: B)) S fun k => ?_
      rw [← al_plug _ _ _ (by simp)]; exact ih k
  | go A P j B S i a b _ ih =>
    obtain ⟨P', B', e⟩ := al_cons T P j B
    rw [al_plug _ _ _ (by simp), al_app, e]
    refine .go A P' j B' S i a b fun n => ?_
    rw [← e, ← al_app, ← al_plug _ _ _ (by simp)]; exact ih n
  | typ A S i a b _ ih =>
    cases A with
    | nil =>
      refine .typ [] (app T S) i a (by simp) fun z hz => ?_
      have := ih z hz
      rwa [show plug [] (app S z) = app S z from rfl, app_assoc] at this
    | cons g A =>
      rw [al_plug _ _ _ (by simp)]
      refine .typ _ S i a (al_kind T _ _ b) fun z hz => ?_
      rw [← al_plug _ _ _ (by simp)]; exact ih z hz

/-! ### Every forest is in the classes -/

theorem snoc (C : Ctx) (v : ℕ) (Y : F) : pt nil v (plug C Y) = plug (C ++ [(nil, v)]) Y := by
  rw [plug_app]; rfl

/-- What a new point of kind `i` is filled with, round after round. -/
def zz (S : F) (i : ℕ) (A : Ctx) : ℕ → F | 0 => nil | n + 1 => pt nil i (plug A (it S i A n))
theorem it_zz (S i A) (n : ℕ) : it S i A n = app S (zz S i A n) := by
  cases n <;> rfl

theorem point {X} (h : Cl W ⊤ X) : ∀ v : ℕ, Cl W v (pt nil v X) := by
  induction h with
  | nil =>
    intro v
    cases v with
    | zero => exact .top _ .nil
    | succ i =>
      refine .typ [] nil i (by exact_mod_cast i.lt_succ_self) (by simp) fun z hz => ?_
      show Cl W _ (app nil z)
      rw [nil_app]
      exact (W_iff.1 hz).mono (by exact_mod_cast i.le_succ) fun _ _ _ h => h
  | top S _ ih =>
    intro v
    refine .zero nil v [] S fun k => ?_
    show Cl W v (rep nil v S k)
    induction k with
    | zero => exact ih v
    | succ k ihk => exact add ihk (ih v)
  | zero P j B S _ ih =>
    intro v
    rw [snoc]
    refine .zero P j (B ++ [(nil, v)]) S fun k => ?_
    rw [← snoc]; exact ih k v
  | go A P j B S i a b _ ih =>
    intro v
    rw [snoc, List.append_assoc]
    refine .go A P j (B ++ [(nil, v)]) S i a b fun n => ?_
    have := ih n v
    rwa [snoc, List.append_assoc] at this
  | typ A S i _ b _ ih =>
    intro v
    rw [snoc]
    by_cases c : i < v
    · refine .typ _ S i (by exact_mod_cast c) (fun f hf => ?_) fun z hz => ?_
      · rcases List.mem_append.1 hf with hf | hf
        · exact b f hf
        · rw [List.mem_singleton.1 hf]; exact c
      · rw [← snoc]; exact ih z hz v
    · refine .go A nil v [] S i b (by omega) fun n => ?_
      have : ∀ n, W i (zz S i A n) := by
        intro n
        induction n with
        | zero => exact W_iff.2 .nil
        | succ n ihn =>
          show W i (pt nil i (plug A (it S i A n)))
          rw [it_zz]; exact W_iff.2 (ih _ ihn i)
      rw [← snoc, it_zz]; exact ih _ (this n) v

/-- **Every forest is in the class.** -/
theorem all_W (X : F) : Cl W ⊤ X := by
  induction X with
  | nil => exact .nil
  | pt S k X i1 i2 =>
    exact add i1 ((point i2 k).mono le_top fun _ _ _ h => h)

/-! ### From the classes to runs -/

/-- The last leaf and the way to it. -/
def lf : F → Ctx → Option (Ctx × F × ℕ)
  | nil, _ => none
  | pt S k nil, C => some (C, S, k)
  | pt S k (pt T l X), C => lf (pt T l X) ((S, k) :: C)
theorem lf_pt (S k) {X : F} (h : X ≠ nil) (C) : lf (pt S k X) C = lf X ((S, k) :: C) := by
  cases X with
  | nil => exact absurd rfl h
  | pt => rfl
theorem plug_ne : ∀ (C : Ctx) {X : F}, X ≠ nil → plug C X ≠ nil
  | [], _, h => h
  | (P, k) :: C, _, _ => plug_ne C (by simp)
theorem lf_plug : ∀ (C D : Ctx) {X : F}, X ≠ nil → lf (plug C X) D = lf X (C ++ D)
  | [], _, _, _ => rfl
  | (P, k) :: C, D, X, h => by
    show lf (plug C (pt P k X)) D = _
    rw [lf_plug C D (by simp), lf_pt _ _ h]; rfl
theorem plug_inj {C C' S S' i i'} (h : plug C (pt S i nil) = plug C' (pt S' i' nil)) :
    C = C' ∧ S = S' ∧ i = i' := by
  have := congrArg (lf · []) h
  simp only [lf_plug _ _ (show pt S i nil ≠ nil by simp), lf_plug _ _ (show pt S' i' nil ≠ nil by simp),
    lf, List.append_nil, Option.some.injEq, Prod.mk.injEq] at this
  exact this

theorem cut_inj {n : ℕ} {P j} {B' : Ctx} (hj : j < n) : ∀ {A A' B : Ctx}, (∀ f ∈ A, n ≤ f.2) →
    (∀ f B₁, B = f :: B₁ → f.2 < n) → (∀ f ∈ A', n ≤ f.2) → A ++ B = A' ++ (P, j) :: B' →
    A = A' ∧ B = (P, j) :: B'
  | [], [], B, _, _, _, e => ⟨rfl, e⟩
  | [], g :: A', B, _, h2, h3, e => by
    have := h2 g _ e; have := h3 g (by simp); omega
  | g :: A, [], B, h1, _, _, e => by
    have := h1 g (by simp)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    rw [e.1] at this; simp at this; omega
  | g :: A, g' :: A', B, h1, h2, h3, e => by
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨q1, q2⟩ := cut_inj hj (fun f hf => h1 f (by simp [hf])) h2 (fun f hf => h3 f (by simp [hf])) e.2
    exact ⟨by rw [e.1, q1], q2⟩

/-- The rule with greatest reach for all kinds. -/
abbrev Top := Dn (Max Set.univ)

theorem acc_of_W {X} (h : Cl W 0 X) : Acc Top X := by
  induction h with
  | nil =>
    refine ⟨_, fun v s => ?_⟩
    generalize e : (nil : F) = w at s
    cases s with
    | top => cases e
    | zero P j B S k => exact absurd e.symm (plug_ne _ (by simp))
    | go A B S i k h => exact absurd e.symm (plug_ne _ (by simp))
  | top S _ ih =>
    refine ⟨_, fun v s => ?_⟩
    generalize e : pt S 0 nil = w at s
    cases s with
    | top => cases e; exact ih
    | zero P j B S' k => have := (plug_inj (C := []) e).1; cases this
    | go A B S' i k h => have := (plug_inj (C := []) e).2.2; omega
  | zero P j B S _ ih =>
    refine ⟨_, fun v s => ?_⟩
    generalize e : plug ((P, j) :: B) (pt S 0 nil) = w at s
    cases s with
    | top => have := (plug_inj (C' := []) e).1; cases this
    | zero P' j' B' S' k =>
      obtain ⟨q, rfl, -⟩ := plug_inj e
      cases q; exact ih k
    | go A B S' i k h => have := (plug_inj e).2.2; omega
  | go A P j B S i a b _ ih =>
    refine ⟨_, fun v s => ?_⟩
    generalize e : plug (A ++ (P, j) :: B) (pt S (i + 1) nil) = w at s
    cases s with
    | top => have := (plug_inj (C' := []) e).2.2; omega
    | zero P' j' B' S' k => have := (plug_inj e).2.2; omega
    | go A' B' S' i' k h =>
      obtain ⟨q1, rfl, q2⟩ := plug_inj e
      obtain rfl : i = i' := by omega
      obtain ⟨h1, h2⟩ := h.2 (Set.mem_univ _)
      obtain ⟨rfl, rfl⟩ := cut_inj b h1 h2 a q1.symm
      exact ih k
  | typ A S i a => simp at a

/-- A point of kind 0 below everything changes nothing. -/
theorem under {X Y : F} (h : Top Y X) : Top (pt nil 0 Y) (pt nil 0 X) := by
  cases h with
  | top S => exact Step.zero nil 0 [] _ 0
  | zero P j B S k =>
    rw [snoc, snoc]; exact Step.zero P j (B ++ [(nil, 0)]) S k
  | go A B S i k h =>
    rw [snoc, snoc, List.append_assoc]
    refine Step.go A (B ++ [(nil, 0)]) S i k ⟨fun q => absurd (Set.mem_univ _) q, fun q => ⟨(h.2 q).1, ?_⟩⟩
    intro f B' e
    cases B with
    | nil => cases e; exact Nat.succ_pos _
    | cons g B => cases e; exact (h.2 q).2 _ _ rfl

/-- **All runs with greatest reach end**, for all finite kinds. -/
theorem max_wf : WellFounded Top := ⟨fun X =>
  Subrelation.accessible (r := InvImage Top (pt nil 0)) under
    (InvImage.accessible (pt nil 0) (acc_of_W (point (all_W X) 0)))⟩

/-- A rule under which leaves stop somewhere, over points of at least their own kind. -/
theorem rule_wf {Ok : ℕ → Ctx → Ctx → Prop} (h : ∀ i A B, Ok i A B → ∀ f ∈ A, i ≤ f.2) :
    WellFounded (Dn Ok) :=
  ⟨fun w => (rank_reach (I := Set.univ) (fun i A B q => .inr ⟨Set.mem_univ _, h i A B q⟩) (max_wf.apply w)).1⟩

/-- **Leaves may stop where they like.** -/
theorem free_wf (I : Set ℕ) : WellFounded (Dn (Free I)) := rule_wf fun i A B q => by
  rcases q with rfl | q
  · simp
  · exact q.2

/-- **Every bound on the reach**, of any size for each kind. -/
theorem bd_wf (m : ℕ → ℕ∞) : WellFounded (Dn (Bd m)) := rule_wf fun _ _ _ q => q.1

/-! ### One kind less -/

/-- The path of `st`: a point with the leaf `o` before its contents, then `j` points without. -/
def pa (i j : ℕ) : Ctx := List.replicate j (nil, i) ++ [(pt nil (i + 1) nil, i)]
def st (i j : ℕ) : F := plug (pa i j) (pt nil (i + 1) nil)

theorem st_call {Ok : ℕ → Ctx → Ctx → Prop} (ex : ∀ i C, ∃ A B, C = A ++ B ∧ Ok i A B) {i : ℕ}
    (h : ∀ A : Ctx, (∀ f ∈ A, f.2 = i) → Ok (i + 1) A []) (j : ℕ) :
    Relation.TransGen (Step Ok) (st i j) (st i (j + 1)) := by
  have k : ∀ f ∈ pa i j, f.2 = i := by
    intro f hf
    rcases List.mem_append.1 hf with q | q
    · rw [List.eq_of_mem_replicate q]
    · rw [List.mem_singleton.1 q]
  have a := Step.go (Ok := Ok) (pa i j) [] nil i 1 (h _ k)
  rw [List.append_nil] at a
  refine Relation.TransGen.head' a ?_
  have e : plug (pa i j) (it nil i (pa i j) 1) =
      plug ((nil, i) :: pa i j) (pt (pt nil (i + 1) nil) i (plug (List.replicate j (nil, i)) nil)) := by
    show plug (pa i j) (pt nil i (plug (pa i j) nil)) = _
    conv_lhs => rw [show plug (pa i j) nil = pt (pt nil (i + 1) nil) i (plug (List.replicate j (nil, i)) nil) by
      rw [pa, plug_app]; rfl]
    rfl
  rw [e]
  exact (erase' ex _ _ i _).tail (rem' ex _ _ i)

/-- **If leaves may pass the points which they become, there is a run without end.** `ex` says only
that each leaf can go somewhere, `h` that leaves of kind `i + 1` may go to the bottom over points of
kind `i`. -/
theorem endless {Ok : ℕ → Ctx → Ctx → Prop} (ex : ∀ i C, ∃ A B, C = A ++ B ∧ Ok i A B) {i : ℕ}
    (h : ∀ A : Ctx, (∀ f ∈ A, f.2 = i) → Ok (i + 1) A []) : ¬ WellFounded (Dn Ok) := by
  intro w
  have w' : WellFounded (Relation.TransGen (Dn Ok)) := w.transGen
  refine (wellFounded_iff_isEmpty_descending_chain.1 w').false ⟨st i, fun j => ?_⟩
  exact Relation.transGen_swap.2 (st_call ex h j)

end LogicUnity.FoothillKinds

#print axioms LogicUnity.FoothillKinds.max_wf
#print axioms LogicUnity.FoothillKinds.free_wf
#print axioms LogicUnity.FoothillKinds.bd_wf
#print axioms LogicUnity.FoothillKinds.endless

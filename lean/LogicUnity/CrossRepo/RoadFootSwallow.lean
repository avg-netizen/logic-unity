import LogicUnity.CrossRepo.RoadFootOne

/-!
# Kinds with bound 0 or 1 below a kind with a bound from 2 on do not count

Kinds 1, …, t. A last leaf of a kind below `t` passes over at most one point; the bound of kind `t` is arbitrary. Theorem `swallow_all`:
if the bound of kind `t` is at least 2, or none, then the word 0 (t + 2) has the rank of 0 3 without any bound.

*The estimate from above.* Rows (contents of a point, or the word) are compared with forests of the unlimited system with kinds 0 and 1.
This is a relation, not a code; so nothing has to be chosen in advance.
* `Do W Y`: the row `W`, read as contents of the ground, is dominated by `Y`. For `W = P j(X)` this says that `Y` is at least
  `M 1(E)`, where **the same `M` dominates `P` and `X`**, and `Ex j X E`.
* `Ex k X E`: the row `X`, read as contents of a point of kind `k`, is dominated by the exponent `E`. A child of kind `j` counts there
  as `1(1 … 1 0(V))` with min(j, k) leaves before `0(V)`, where `V` dominates the row up to and with this child. A child of kind `t` in a
  point of kind `t` counts by its exponent.
"At least" means: no smaller rank in every place where such a part can stand. In a call `M` may grow by finitely many points `1(E)`.
-/

namespace LogicUnity.CrossRepo.RoadFootSwallow
open Relation RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds
open RoadFootReachCount (cong wrapAll Kd)
open RoadFootOne (congN dup1 through)
local notation "T" => Step (Max Set.univ)
local notation:50 a " ⟶* " b => ReflTransGen (Step (Max Set.univ)) a b

/-! ## Ranks in the unlimited system -/
noncomputable def rk (w : F) : Ordinal := (ends w).rank
theorem rk_lt {w v} (h : TransGen T w v) : rk v < rk w := (rank_trans (ends w) h).2
theorem rk_le {w v} (h : w ⟶* v) : rk v ≤ rk w := by
  rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact le_rfl
  · exact (rk_lt h).le
theorem rk_emb {v w} (e : Emb (some 0) v w) : rk v ≤ rk w := (rank_mono (I := Set.univ) (fun _ _ _ => max_free) (ends w) e).2
/-- `Y` is at least `Z` as contents of a point of kind 0. -/
def Gw (Y Z : F) : Prop := ∀ P D, rk (plug ((P, 0) :: D) Z) ≤ rk (plug ((P, 0) :: D) Y)
/-- `Y` is at least `Z` as contents of a point of kind 1. -/
def Ge (Y Z : F) : Prop := ∀ P D, rk (plug ((P, 1) :: D) Z) ≤ rk (plug ((P, 1) :: D) Y)
theorem Gw.refl (Y) : Gw Y Y := fun _ _ => le_rfl
theorem Ge.refl (Y) : Ge Y Y := fun _ _ => le_rfl
theorem Gw.trans {X Y Z} (h : Gw X Y) (h' : Gw Y Z) : Gw X Z := fun P D => (h' P D).trans (h P D)
theorem Ge.trans {X Y Z} (h : Ge X Y) (h' : Ge Y Z) : Ge X Z := fun P D => (h' P D).trans (h P D)
theorem gw_emb {Y Z} (e : Emb none Z Y) : Gw Y Z := fun _ _ => rk_emb (cong _ 0 e)
theorem ge_emb {Y Z} (e : Emb (some 1) Z Y) : Ge Y Z := fun P D => rk_emb (cong D 0 (.pt (.refl P) le_rfl e))
theorem ge_emb' {Y Z} (e : Emb none Z Y) : Ge Y Z := ge_emb (.of _ e)
theorem Ge.cons {Y Z} (h : Ge Y Z) (E) : Ge (pt E 1 Y) (pt E 1 Z) := fun P D => h E ((P, 1) :: D)
theorem Ge.plug {Y Z} (h : Ge Y Z) (Q : Ctx) (hQ : ∀ f ∈ Q, f.2 = 1) : Ge (plug Q Y) (plug Q Z) := by
  induction Q generalizing Y Z with
  | nil => exact h
  | cons f Q ih =>
    obtain ⟨E, k⟩ := f
    obtain rfl : k = 1 := hQ (E, k) (by simp)
    exact ih (h.cons E) fun f hf => hQ f (by simp [hf])
theorem rl (X) : Emb none X X := .refl X
theorem emb_left (M E) : Emb none M (pt M 1 E) := .ins _ _ (rl M)
/-- `n` points of kind 1 with contents `E` behind `M`. -/
def ro (M E : F) : ℕ → F | 0 => M | n + 1 => pt (ro M E n) 1 E
theorem ro_emb {M M' E E'} (h : Emb none M M') (e : Emb (some 1) E E') : ∀ {n n'}, n ≤ n' → Emb none (ro M E n) (ro M' E' n') := by
  intro n n' hn
  induction n' generalizing n with
  | zero => rw [Nat.le_zero.1 hn]; exact h
  | succ n' ih =>
    rcases Nat.lt_or_ge n' n with q | q
    · obtain rfl : n = n' + 1 := by omega
      exact .pt (ih le_rfl) le_rfl e
    · exact .ins _ _ (ih q)
theorem ro_ro (M E a) : ∀ b, ro (ro M E a) E b = ro M E (a + b)
  | 0 => rfl
  | b + 1 => by rw [ro, ro_ro M E a b]; rfl
theorem rep_ro (M E) : ∀ n, rep M 1 E n = ro M E (n + 1)
  | 0 => rfl
  | n + 1 => by rw [rep, rep_ro M E n]; rfl
theorem dupn (P C X n) : TransGen T (plug ((P, 1) :: C) (pt X 0 nil)) (plug C (pt (ro P X (n + 1)) 0 nil)) := by
  refine TransGen.head' (.zero P 1 C X (n + 1)) ?_
  rw [rep_ro]; exact (era' _ _ _ _).trans (low _ _ (Nat.zero_le _))
def ones : ℕ → F | 0 => nil | a + 1 => pt (ones a) 1 nil
/-- Contents of a point that stands for a child: the grade `a`, and the row `V`. -/
def gc (a : ℕ) (V : F) : F := pt (ones a) 0 V
theorem ones_emb {a b} (h : a ≤ b) : Emb none (ones a) (ones b) := by
  induction b generalizing a with
  | zero => rw [Nat.le_zero.1 h]; exact .nil
  | succ b ih =>
    rcases Nat.lt_or_ge b a with q | q
    · rw [show a = b + 1 by omega]; exact rl _
    · exact .ins _ _ (ih q)
theorem gc_emb {a b V V'} (h : a ≤ b) (e : Emb none V V') : Emb none (gc a V) (gc b V') := .pt (ones_emb h) le_rfl (.of _ e)

/-! ## Domination -/
variable (t : ℕ)
def DE : F → (F → Prop) × (ℕ → F → Prop)
  | nil => (fun _ => True, fun k E => Ge E (pt nil 1 (ones k)))
  | pt S j X =>
    (fun Y => ∃ M E, (DE S).1 M ∧ (DE X).1 M ∧ (DE X).2 j E ∧ Gw Y (pt M 1 E),
     fun k E => ∃ E0, (DE S).2 k E0 ∧ ((j = t ∧ k = t ∧ ∃ G, (DE X).2 t G ∧ Ge E (pt E0 1 G)) ∨
      (¬ (j = t ∧ k = t) ∧ ∃ V, (∃ M E, (DE S).1 M ∧ (DE X).1 M ∧ (DE X).2 j E ∧ Gw V (pt M 1 E)) ∧
        Ge E (pt E0 1 (gc (min j k) V)))))
def Do (W Y : F) : Prop := (DE t W).1 Y
def Ex (k : ℕ) (X E : F) : Prop := (DE t X).2 k E
variable {t}
theorem do_pt {S j X Y} : Do t (pt S j X) Y ↔ ∃ M E, Do t S M ∧ Do t X M ∧ Ex t j X E ∧ Gw Y (pt M 1 E) := Iff.rfl
theorem ex_nil {k E} : Ex t k nil E ↔ Ge E (pt nil 1 (ones k)) := Iff.rfl
theorem ex_pt {S j X k E} : Ex t k (pt S j X) E ↔ ∃ E0, Ex t k S E0 ∧ ((j = t ∧ k = t ∧ ∃ G, Ex t t X G ∧ Ge E (pt E0 1 G)) ∨
    (¬ (j = t ∧ k = t) ∧ ∃ V, Do t (pt S j X) V ∧ Ge E (pt E0 1 (gc (min j k) V)))) := Iff.rfl
theorem Do.up {W Y Y'} (h : Do t W Y) (g : Gw Y' Y) : Do t W Y' := by
  cases W with
  | nil => trivial
  | pt S j X => obtain ⟨M, E, a, b, c, d⟩ := do_pt.1 h; exact do_pt.2 ⟨M, E, a, b, c, g.trans d⟩
theorem Ex.up {k X E E'} (h : Ex t k X E) (g : Ge E' E) : Ex t k X E' := by
  cases X with
  | nil => exact g.trans h
  | pt S j X =>
    obtain ⟨E0, a, ⟨b, c, G, d, e⟩ | ⟨b, V, d, e⟩⟩ := ex_pt.1 h
    · exact ex_pt.2 ⟨E0, a, .inl ⟨b, c, G, d, g.trans e⟩⟩
    · exact ex_pt.2 ⟨E0, a, .inr ⟨b, V, d, g.trans e⟩⟩
theorem Do.left {S j X Y} (h : Do t (pt S j X) Y) : Do t S Y := by
  obtain ⟨M, E, a, _, _, d⟩ := do_pt.1 h; exact a.up (d.trans (gw_emb (emb_left _ _)))
theorem Do.inn {S j X Y} (h : Do t (pt S j X) Y) : Do t X Y := by
  obtain ⟨M, E, _, a, _, d⟩ := do_pt.1 h; exact a.up (d.trans (gw_emb (emb_left _ _)))
theorem Do.plug {A : Ctx} : ∀ {X Y}, Do t (plug A X) Y → Do t X Y ∧ ∀ f ∈ A, Do t f.1 Y := by
  induction A with
  | nil => exact fun h => ⟨h, by simp⟩
  | cons f A ih =>
    intro X Y h
    obtain ⟨a, b⟩ := ih h
    refine ⟨a.inn, fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact a.left
    · exact b g hg

/-! ## What a call has to give -/
/-- `Y` leads to `Z` and one spare leaf. -/
def Sw (Y Z : F) : Prop := ∀ P D, rk (plug ((P, 0) :: D) (pt Z 0 nil)) < rk (plug ((P, 0) :: D) Y)
/-- The same for exponents, in the points `C` above `M`. -/
def Se (C : Ctx) (M E E' : F) : Prop :=
  ∀ P D, rk (plug (C ++ (M, 1) :: (P, 0) :: D) (pt E' 0 nil)) < rk (plug (C ++ (M, 1) :: (P, 0) :: D) E)
theorem Sw.gw {Y Z} (h : Sw Y Z) : Gw Y Z := fun P D => (rk_le (.single (rem _ _ _))).trans (h P D).le
theorem geC {C : Ctx} (hC : ∀ f ∈ C, f.2 = 1) {M E Z} (h : Ge E Z) (D) : rk (plug (C ++ (M, 1) :: D) Z) ≤ rk (plug (C ++ (M, 1) :: D) E) := by
  cases C with
  | nil => exact h M D
  | cons f C =>
    obtain ⟨E0, k⟩ := f
    obtain rfl : k = 1 := hC (E0, k) (by simp)
    exact h E0 _
variable (t) in
def Imp (R R' : F) : Prop := (∀ Y, Do t R Y → ∃ Y', Do t R' Y' ∧ Sw Y Y') ∧
  ∀ k E C M, (∀ f ∈ C, f.2 = 1) → Ex t k R E → Do t R M → ∃ E', Ex t k R' E' ∧ Se C M E E'
/-- One level up, with copies: from the row `V` to the exponent. -/
theorem lift {C : Ctx} (hC : ∀ f ∈ C, f.2 = 1) {E E0 a V V' M} (g : Ge E (pt E0 1 (gc a V))) (s : Sw V V') (n) :
    Se C M E (ro E0 (gc a V') (n + 1)) := by
  intro P D
  refine lt_of_lt_of_le ?_ (geC hC g _)
  refine lt_of_le_of_lt ?_ (s (ones a) ((E0, 1) :: (C ++ (M, 1) :: (P, 0) :: D)))
  exact rk_le ((dup1 _ _ _ _).trans (dupn _ _ _ n).to_reflTransGen)

theorem Imp.up {R R'} (h : Imp t R R') (P j) : Imp t (pt P j R) (pt P j R') := by
  have ha : ∀ Y, Do t (pt P j R) Y → ∃ Y', Do t (pt P j R') Y' ∧ Sw Y Y' := by
    intro Y hY
    obtain ⟨M, E, a, b, c, d⟩ := do_pt.1 hY
    obtain ⟨E', e, s⟩ := h.2 j E [] M (by simp) c b
    obtain ⟨M', b', s'⟩ := h.1 M b
    refine ⟨pt M 1 E', do_pt.2 ⟨M, E', a, b'.up s'.gw, e, .refl _⟩, fun P D => ?_⟩
    exact ((rk_le (dup1 M 1 ((P, 0) :: D) E')).trans_lt (s P D)).trans_le (d P D)
  refine ⟨ha, fun k E C M hC hE hM => ?_⟩
  obtain ⟨E0, a, ⟨rfl, rfl, G, d, e⟩ | ⟨b, V, d, e⟩⟩ := ex_pt.1 hE
  · obtain ⟨G', d', s⟩ := h.2 _ G ((E0, 1) :: C) M (by simpa using hC) d hM.inn
    refine ⟨pt E0 1 G', ex_pt.2 ⟨E0, a, .inl ⟨rfl, rfl, G', d', .refl _⟩⟩, fun P D => ?_⟩
    exact ((rk_le (dup1 E0 1 (C ++ (M, 1) :: (P, 0) :: D) G')).trans_lt (s P D)).trans_le (geC hC e _)
  · obtain ⟨V', d', s⟩ := ha V d
    exact ⟨pt E0 1 (gc (min j k) V'), ex_pt.2 ⟨E0, a, .inr ⟨b, V', d', .refl _⟩⟩, lift hC e s 0⟩
theorem Imp.plug {R R'} (h : Imp t R R') (B : Ctx) : Imp t (plug B R) (plug B R') := by
  induction B generalizing R R' with
  | nil => exact h
  | cons f B ih => exact ih (h.up f.1 f.2)

/-! ## A leaf of kind 0 -/
theorem gw_ro (M E n) : Gw (ro M E n) M := gw_emb (ro_emb (n := 0) (rl M) (.of _ (rl E)) (Nat.zero_le n))
theorem ge_ro (M E n) : Ge (ro M E n) M := ge_emb' (ro_emb (n := 0) (rl M) (.of _ (rl E)) (Nat.zero_le n))
theorem zero_imp (ht : 0 < t) (P j S n) : Imp t (pt P j (pt S 0 nil)) (rep P j S n) := by
  have ha : ∀ Y, Do t (pt P j (pt S 0 nil)) Y → ∃ Y', Do t (rep P j S n) Y' ∧ Sw Y Y' := by
    intro Y hY
    obtain ⟨M, E, a, b, c, d⟩ := do_pt.1 hY
    obtain ⟨E0, a', ⟨h, _⟩ | ⟨_, V, _, e⟩⟩ := ex_pt.1 c
    · omega
    refine ⟨ro M E0 (n + 1), ?_, fun P D => ?_⟩
    · clear hY d
      induction n with
      | zero => exact do_pt.2 ⟨M, E0, a, b.left, a', .refl _⟩
      | succ n ih => exact do_pt.2 ⟨ro M E0 (n + 1), E0, ih, b.left.up (gw_ro _ _ _), a', .refl _⟩
    · refine lt_of_lt_of_le ?_ ((e M ((P, 0) :: D)).trans (d P D))
      exact rk_lt (TransGen.trans_right ((era' _ _ _ _).trans (low _ _ (Nat.zero_le _))) (dupn M _ E0 n))
  refine ⟨ha, fun k E C M hC hE hM => ?_⟩
  obtain ⟨E0, a, ⟨rfl, rfl, G, d, e⟩ | ⟨b, V, d, e⟩⟩ := ex_pt.1 hE
  · obtain ⟨G0, a', ⟨h, _⟩ | ⟨_, V, _, e'⟩⟩ := ex_pt.1 d
    · omega
    refine ⟨ro E0 G0 (n + 1), ?_, fun P D => ?_⟩
    · clear hE ha hM
      induction n with
      | zero => exact ex_pt.2 ⟨E0, a, .inl ⟨rfl, rfl, G0, a', .refl _⟩⟩
      | succ n ih => exact ex_pt.2 ⟨_, ih, .inl ⟨rfl, rfl, G0, a', .refl _⟩⟩
    · refine lt_of_lt_of_le ?_ ((e' E0 _).trans (geC hC e _))
      exact rk_lt (TransGen.trans_right ((era' _ _ _ _).trans (low _ _ (Nat.zero_le _))) (dupn E0 _ G0 n))
  · obtain ⟨V', d', s⟩ := ha V d
    refine ⟨ro E0 (gc (min j k) V') (n + 1), ?_, lift hC e s n⟩
    clear hE ha hM d e s
    induction n with
    | zero => exact ex_pt.2 ⟨E0, a, .inr ⟨b, V', d', .refl _⟩⟩
    | succ n ih => exact ex_pt.2 ⟨_, ih d'.left, .inr ⟨b, V', d', .refl _⟩⟩

/-! ## A leaf of kind at least 1: the rows it brings -/
section core
variable (M E0 : F) (Q : Ctx) (i N : ℕ)
def U : ℕ → F | 0 => M | m + 1 => ro M (plug Q (ro E0 (gc i (U m)) (N + 1))) (N + 1)
def Ho (m : ℕ) : F := plug Q (ro E0 (gc i (U M E0 Q i N m)) (N + 1))
theorem U_succ (m) : U M E0 Q i N (m + 1) = ro M (Ho M E0 Q i N m) (N + 1) := rfl
variable {M E0 Q i N}
theorem U_emb (m) : Emb none (U M E0 Q i N m) (U M E0 Q i N (m + 1)) := by
  induction m with
  | zero => exact ro_emb (n := 0) (rl M) (.of _ (rl _)) (Nat.zero_le _)
  | succ m ih => exact ro_emb (rl M) (.of _ (congN Q (ro_emb (rl E0) (.of _ (gc_emb le_rfl ih)) le_rfl))) le_rfl
theorem Ho_emb (m) : Emb none (Ho M E0 Q i N m) (Ho M E0 Q i N (m + 1)) := congN Q (ro_emb (rl E0) (.of _ (gc_emb le_rfl (U_emb m))) le_rfl)
theorem ge_Ho {E m} (hQ : ∀ f ∈ Q, f.2 = 1) (h : Ge E (Ho M E0 Q i N m)) : Ge E (plug Q (pt E0 1 (gc i (U M E0 Q i N m)))) :=
  h.trans ((ge_emb' (ro_emb (n := 1) (rl E0) (.of _ (rl _)) (Nat.succ_le_succ (Nat.zero_le N)))).plug Q hQ)

def len : F → ℕ | nil => 0 | pt S _ _ => len S + 1
theorem emb0 (a V) : Emb none (ones a) (gc a V) := .ins _ _ (rl _)
theorem exI (hi : i ≠ t) {V} (R) (h : Do t R V) : Ex t i R (ro nil (gc i V) (len R + 1)) := by
  induction R with
  | nil => exact ex_nil.2 (ge_emb' (.pt .nil le_rfl (.of _ (emb0 _ _))))
  | pt S j X ih _ =>
    exact ex_pt.2 ⟨_, ih h.left, .inr ⟨fun h => hi h.2, V, h, ge_emb' (.pt (rl _) le_rfl (.of _ (gc_emb (min_le_right _ _) (rl V))))⟩⟩
theorem exI' (hi : i ≠ t) (hQ : ∀ f ∈ Q, f.2 = 1) {R m E} (h : Do t R (U M E0 Q i N m)) (l : len R ≤ N) (g : Ge E (Ho M E0 Q i N m)) :
    Ex t i R E := by
  refine (exI hi R h).up (g.trans (ge_emb ?_))
  exact wrapAll Q (fun f hf => (hQ f hf).ge) (.of _ (ro_emb (.bot _) (.of _ (rl _)) (Nat.succ_le_succ l)))

/-- What the frames `A` of the way need: exponents for the contents, as soon as the innermost row `Z` is dominated by `V`. -/
def HX (t : ℕ) (S E0 : F) (Q A : Ctx) (i : ℕ) : Prop := ∀ A1 P e A2, A = A1 ++ (P, e) :: A2 → ∀ Z V, (Z = S ∨ ∃ X, Z = pt S i X) → Do t Z V →
  Ex t e (plug A1 Z) (plug Q (pt E0 1 (gc i V)))
theorem way {S A} (hP : ∀ f ∈ A, Do t f.1 M) (hx : HX t S E0 Q A i) {Z V Y ε} (hz : Z = S ∨ ∃ X, Z = pt S i X) (hV : Do t Z V)
    (hY : Do t Z Y) (hM : Gw Y M) (g : Ge ε (plug Q (pt E0 1 (gc i V)))) :
    ∀ A1 A2, A = A1 ++ A2 → Do t (plug A1 Z) (ro Y ε A1.length) := by
  intro A1
  induction A1 using List.reverseRecOn with
  | nil => exact fun _ _ => hY
  | append_singleton B f ih =>
    intro A2 e
    obtain ⟨P, j⟩ := f
    rw [List.append_assoc] at e
    rw [plug_app, List.length_append]
    refine do_pt.2 ⟨ro Y ε B.length, ε, ?_, ih _ e, (hx B P j A2 e Z V hz hV).up g, .refl _⟩
    exact (hP (P, j) (by rw [e]; simp)).up ((gw_ro _ _ _).trans hM)
theorem rows {S A} (hi : i ≠ t) (hQ : ∀ f ∈ Q, f.2 = 1) (hS : Do t S M) (hP : ∀ f ∈ A, Do t f.1 M) (hx : HX t S E0 Q A i) (n) :
    ∃ r N0, ∀ N ≥ N0, (∀ ε, Ge ε (Ho M E0 Q i N (2 * n)) → Do t (plug A (it S i A n)) (ro M ε r)) := by
  induction n with
  | zero => exact ⟨A.length, 0, fun N _ ε g => way hP hx (.inl rfl) hS hS (.refl _) (ge_Ho (m := 0) hQ g) A [] (by simp)⟩
  | succ n ih =>
    obtain ⟨r, N0, h⟩ := ih
    refine ⟨r + 1 + A.length, max N0 (max r (len (plug A (it S i A n)))), fun N hN ε g => ?_⟩
    have hN0 : N0 ≤ N := (le_max_left _ _).trans hN
    have hr : r ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hl : len (plug A (it S i A n)) ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have R1 : Do t (plug A (it S i A n)) (U M E0 Q i N (2 * n + 1)) :=
      (h N hN0 _ (.refl _)).up (gw_emb (ro_emb (rl M) (.of _ (rl _)) (hr.trans (Nat.le_succ N))))
    have K : ∀ ε, Ge ε (Ho M E0 Q i N (2 * n + 1)) → Do t (it S i A (n + 1)) (ro M ε (r + 1)) := fun ε g =>
      do_pt.2 ⟨ro M ε r, ε, hS.up (gw_ro _ _ _), h N hN0 ε (g.trans (ge_emb' (Ho_emb _))), exI' hi hQ R1 hl g, .refl _⟩
    have hV : Do t (it S i A (n + 1)) (U M E0 Q i N (2 * n + 1 + 1)) :=
      (K _ (.refl _)).up (gw_emb (ro_emb (rl M) (.of _ (rl _)) (Nat.succ_le_succ hr)))
    have := way hP hx (.inr ⟨_, rfl⟩) hV (K ε (g.trans (ge_emb' (Ho_emb _)))) (gw_ro _ _ _) (ge_Ho hQ g) A [] (by simp)
    rwa [ro_ro] at this
/-- Each of these rows is dominated by some `U`. -/
theorem rows' {S A} (hi : i ≠ t) (hQ : ∀ f ∈ Q, f.2 = 1) (hS : Do t S M) (hP : ∀ f ∈ A, Do t f.1 M) (hx : HX t S E0 Q A i) (n) :
    ∃ N m, Do t (plug A (it S i A n)) (U M E0 Q i N m) := by
  obtain ⟨r, N0, h⟩ := rows hi hQ hS hP hx n
  exact ⟨max N0 r, 2 * n + 1, (h _ (le_max_left _ _) _ (.refl _)).up
    (gw_emb (ro_emb (rl M) (.of _ (rl _)) ((le_max_right N0 r).trans (Nat.le_succ _))))⟩

theorem open_it (B : Ctx) (M S D) {X} : plug (B ++ (M, 1) :: D) (pt S 0 (plug (B ++ [(M, 1)]) X)) =
    plug (B ++ (M, 1) :: (S, 0) :: (B ++ (M, 1) :: D)) X := by
  have := plug_app (B ++ [(M, 1)]) ((S, 0) :: (B ++ (M, 1) :: D)) X
  rw [List.append_assoc] at this
  exact this.symm
theorem climb (N m) : ∀ D, plug ((E0, 1) :: Q ++ (M, 1) :: D) (it (ones i) 0 ((E0, 1) :: Q ++ [(M, 1)]) (m + 1)) ⟶*
    plug D (pt (U M E0 Q i N m) 0 nil) := by
  induction m with
  | zero =>
    intro D
    have : plug ((E0, 1) :: Q ++ (M, 1) :: D) (it (ones i) 0 ((E0, 1) :: Q ++ [(M, 1)]) 1) =
        plug D (pt M 1 (plug ((E0, 1) :: Q) (it (ones i) 0 ((E0, 1) :: Q ++ [(M, 1)]) 1))) := by rw [plug_app]; rfl
    rw [this]; exact (era' _ _ _ _).trans (low _ _ (Nat.zero_le 1))
  | succ m ih =>
    intro D
    have a := ih ((ones i, 0) :: ((E0, 1) :: Q ++ (M, 1) :: D))
    have e : plug ((E0, 1) :: Q ++ (M, 1) :: D) (it (ones i) 0 ((E0, 1) :: Q ++ [(M, 1)]) (m + 1 + 1)) =
        plug ((E0, 1) :: Q ++ (M, 1) :: (ones i, 0) :: ((E0, 1) :: Q ++ (M, 1) :: D))
          (it (ones i) 0 ((E0, 1) :: Q ++ [(M, 1)]) (m + 1)) := by
      exact open_it _ _ _ _
    rw [e]
    have b := dup1 (ones i) 0 ((E0, 1) :: Q ++ (M, 1) :: D) (U M E0 Q i N m)
    have c := (dupn E0 (Q ++ (M, 1) :: D) (gc i (U M E0 Q i N m)) N).to_reflTransGen
    have d := through Q ((M, 1) :: D) (ro E0 (gc i (U M E0 Q i N m)) (N + 1))
    have f := (dupn M D (Ho M E0 Q i N m) N).to_reflTransGen
    exact (((a.trans b).trans c).trans d).trans f
/-- The first leaf of kind 1 in the place of the leaf that is called. -/
theorem fire (hQ : ∀ f ∈ Q, f.2 = 1) (P D k) : TransGen T (plug ((E0, 1) :: Q ++ (M, 1) :: (P, 0) :: D) (ones (i + 1)))
    (plug ((E0, 1) :: Q ++ (M, 1) :: (P, 0) :: D) (it (ones i) 0 ((E0, 1) :: Q ++ [(M, 1)]) k)) := by
  have e : (E0, 1) :: Q ++ (M, 1) :: (P, 0) :: D = ((E0, 1) :: Q ++ [(M, 1)]) ++ (P, 0) :: D := by simp
  rw [e]
  refine .single (.go _ _ (ones i) 0 k ⟨fun h => absurd trivial h, fun _ => ⟨fun f hf => ?_, fun f B' e => by cases e; exact Nat.one_pos⟩⟩)
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | hf | rfl
  · exact le_rfl
  · exact (hQ f hf).ge
  · exact le_rfl
theorem fire_out (hQ : ∀ f ∈ Q, f.2 = 1) (N m) : Sw (pt M 1 (plug Q (pt E0 1 (ones (i + 1))))) (U M E0 Q i N m) := by
  intro P D
  have := (fire (M := M) (E0 := E0) (i := i) hQ P D (m + 1)).trans_left (climb N m _)
  have e : plug ((E0, 1) :: Q ++ (M, 1) :: (P, 0) :: D) (ones (i + 1)) = plug ((P, 0) :: D) (pt M 1 (plug Q (pt E0 1 (ones (i + 1))))) := by
    rw [plug_app]; rfl
  rw [e] at this; exact rk_lt this
theorem fire_in {Q1 C : Ctx} (hQ : ∀ f ∈ Q1 ++ C, f.2 = 1) (N m) :
    Se C M (plug Q1 (pt E0 1 (ones (i + 1)))) (plug Q1 (pt E0 1 (gc i (U M E0 (Q1 ++ C) i N m)))) := by
  intro P D
  have a := fire (M := M) (E0 := E0) (i := i) hQ P D (m + 2)
  have b := climb (M := M) (E0 := E0) (Q := Q1 ++ C) (i := i) N m ((ones i, 0) :: ((E0, 1) :: (Q1 ++ C) ++ (M, 1) :: (P, 0) :: D))
  have e : plug ((E0, 1) :: (Q1 ++ C) ++ (M, 1) :: (P, 0) :: D) (it (ones i) 0 ((E0, 1) :: (Q1 ++ C) ++ [(M, 1)]) (m + 2)) =
      plug ((E0, 1) :: (Q1 ++ C) ++ (M, 1) :: (ones i, 0) :: ((E0, 1) :: (Q1 ++ C) ++ (M, 1) :: (P, 0) :: D))
        (it (ones i) 0 ((E0, 1) :: (Q1 ++ C) ++ [(M, 1)]) (m + 1)) := by
    exact open_it _ _ _ _
  rw [e] at a
  have c := dup1 (ones i) 0 ((E0, 1) :: (Q1 ++ C) ++ (M, 1) :: (P, 0) :: D) (U M E0 (Q1 ++ C) i N m)
  have e2 : ∀ X, plug ((E0, 1) :: (Q1 ++ C) ++ (M, 1) :: (P, 0) :: D) X =
      plug (((E0, 1) :: Q1) ++ (C ++ (M, 1) :: (P, 0) :: D)) X := fun X => by simp
  have d := through ((E0, 1) :: Q1) (C ++ (M, 1) :: (P, 0) :: D) (gc i (U M E0 (Q1 ++ C) i N m))
  rw [← e2] at d
  have := rk_lt (a.trans_left ((b.trans c).trans d))
  have e3 : plug (((E0, 1) :: Q1) ++ (C ++ (M, 1) :: (P, 0) :: D)) (ones (i + 1)) =
      plug (C ++ (M, 1) :: (P, 0) :: D) (plug Q1 (pt E0 1 (ones (i + 1)))) := plug_app _ _ _
  rw [e2, e3] at this
  exact this
end core

/-! ## A leaf of kind at least 1: where it stands in the exponent -/
theorem dec {S i} (hi : i < t) : ∀ (A : Ctx) (e E), (∀ f ∈ A, f.2 = t) → (A ≠ [] → e = t) → i + 1 ≤ e → Ex t e (plug A (pt S (i + 1) nil)) E →
    ∃ E0 Q, (∀ f ∈ Q, f.2 = 1) ∧ Ge E (plug Q (pt E0 1 (ones (i + 1)))) ∧ HX t S E0 Q A i ∧
      ∀ Z V, (Z = S ∨ ∃ X, Z = pt S i X) → Do t Z V → Ex t e (plug A Z) (plug Q (pt E0 1 (gc i V))) := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro e E _ _ he hE
    obtain ⟨E1, a, ⟨h1, rfl, G, d, g⟩ | ⟨b, V0, d, g⟩⟩ := ex_pt.1 hE
    · refine ⟨nil, [(E1, 1)], by simp, ?_, ?_, ?_⟩
      · subst h1; exact g.trans ((ex_nil.1 d).cons E1)
      · intro A1 P e A2 h; simp at h
      · rintro Z V (rfl | ⟨X, rfl⟩) hV
        · exact a.up (ge_emb' (emb_left _ _))
        · refine ex_pt.2 ⟨E1, a, .inr ⟨by omega, V, hV, ge_emb' (.pt (rl _) le_rfl (.wrap _ le_rfl (.of _ ?_)))⟩⟩
          exact gc_emb (min_le_left _ _) (rl V)
    · refine ⟨E1, [], by simp, ?_, ?_, ?_⟩
      · refine g.trans (ge_emb' (.pt (rl _) le_rfl (.of _ ?_)))
        rw [min_eq_left he]; exact .ins _ _ (rl _)
      · intro A1 P e A2 h; simp at h
      · rintro Z V (rfl | ⟨X, rfl⟩) hV
        · exact a.up (ge_emb' (emb_left _ _))
        · exact ex_pt.2 ⟨E1, a, .inr ⟨by omega, V, hV, ge_emb' (.pt (rl _) le_rfl (.of _ (gc_emb (min_le_left _ _) (rl V))))⟩⟩
  | append_singleton B f ih =>
    intro e E hA he hi' hE
    obtain ⟨P, j⟩ := f
    obtain rfl : j = t := hA (P, j) (by simp)
    obtain rfl := he (by simp)
    rw [plug_app] at hE
    obtain ⟨E1, a, ⟨_, _, G, d, g⟩ | ⟨b, _⟩⟩ := ex_pt.1 hE
    · obtain ⟨E0, Q, hQ, g', hx, h⟩ := ih _ G (fun f hf => hA f (by simp [hf])) (fun _ => rfl) hi' d
      have up : ∀ V, Ge (plug (Q ++ [(E1, 1)]) (pt E0 1 (gc i V))) (plug Q (pt E0 1 (gc i V))) := fun V => by
        rw [plug_app]; exact ge_emb (.wrap _ le_rfl (.of _ (rl _)))
      refine ⟨E0, Q ++ [(E1, 1)], ?_, ?_, ?_, ?_⟩
      · intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact hQ f hf
        · rw [List.mem_singleton.1 hf]
      · rw [plug_app]; exact g.trans (g'.cons E1)
      · intro A1 P1 e1 A2 q Z V hz hV
        rcases List.eq_nil_or_concat A2 with rfl | ⟨A3, x, rfl⟩
        · obtain ⟨q1, q2⟩ := List.append_inj' q rfl
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at q2
          obtain ⟨rfl, rfl⟩ := q2
          subst q1
          exact (h Z V hz hV).up (up V)
        · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at q
          obtain ⟨q, _⟩ := List.append_inj' q rfl
          exact (hx A1 P1 e1 A3 q Z V hz hV).up (up V)
      · intro Z V hz hV
        rw [plug_app, plug_app]
        exact ex_pt.2 ⟨E1, a, .inl ⟨rfl, rfl, _, h Z V hz hV, .refl _⟩⟩
    · exact absurd ⟨rfl, rfl⟩ b

/-- **A call of kind `i + 1 ≤ t`.** The leaf stops at its parent, or passes one point, or has kind `t`. -/
theorem go_imp {S i} (hi : i < t) {A : Ctx} (h1 : ∀ f ∈ A, i + 1 ≤ f.2 ∧ f.2 ≤ t) (h2 : A.length ≤ 1 ∨ i + 1 = t) (n) :
    Imp t (plug A (pt S (i + 1) nil)) (plug A (it S i A n)) := by
  have hit : it S i A n = S ∨ ∃ X, it S i A n = pt S i X := by
    cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr ⟨_, rfl⟩
  -- the frames but the last are of kind t
  have all : ∀ B P e, A = B ++ [(P, e)] → (∀ f ∈ B, f.2 = t) ∧ (B ≠ [] → e = t) ∧ i + 1 ≤ e := by
    rintro B P e rfl
    refine ⟨fun f hf => ?_, fun hB => ?_, (h1 (P, e) (by simp)).1⟩
    · rcases h2 with h2 | h2
      · obtain rfl : B = [] := by simpa using h2
        cases hf
      · have := h1 f (by simp [hf]); omega
    · rcases h2 with h2 | h2
      · exact absurd (by simpa using h2) hB
      · have := h1 (P, e) (by simp); simp only at this; omega
  have ha : ∀ Y, Do t (plug A (pt S (i + 1) nil)) Y → ∃ Y', Do t (plug A (it S i A n)) Y' ∧ Sw Y Y' := by
    intro Y hY
    rcases List.eq_nil_or_concat A with rfl | ⟨B, ⟨P, e⟩, rfl⟩
    · obtain ⟨M, E, a, _, c, d⟩ := do_pt.1 hY
      have hx : HX t S nil [] [] i := by intro A1 P e A2 h; simp at h
      obtain ⟨N, m, h⟩ := rows' (Q := []) (by omega) (by simp) a (by simp) hx n
      refine ⟨_, h, fun P D => (fire_out (Q := []) (by simp) N m P D).trans_le ?_⟩
      exact ((ex_nil.1 c) M ((P, 0) :: D)).trans (d P D)
    · rw [List.concat_eq_append] at *
      obtain ⟨b1, b2, b3⟩ := all B P e rfl
      rw [plug_app] at hY
      obtain ⟨M, E, a, b, c, d⟩ := do_pt.1 hY
      obtain ⟨E0, Q, hQ, g, hx, h⟩ := dec hi B e E b1 b2 b3 c
      obtain ⟨b, hP⟩ := b.plug
      have hx' : HX t S E0 Q (B ++ [(P, e)]) i := by
        intro A1 P1 e1 A2 q Z V hz hV
        rcases List.eq_nil_or_concat A2 with rfl | ⟨A3, x, rfl⟩
        · obtain ⟨q1, q2⟩ := List.append_inj' q rfl
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at q2
          obtain ⟨rfl, rfl⟩ := q2
          subst q1
          exact h Z V hz hV
        · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at q
          obtain ⟨q, _⟩ := List.append_inj' q rfl
          exact hx A1 P1 e1 A3 q Z V hz hV
      have hP' : ∀ f ∈ B ++ [(P, e)], Do t f.1 M := by
        intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact hP f hf
        · rw [List.mem_singleton.1 hf]; exact a
      obtain ⟨N, m, h⟩ := rows' (by omega) hQ b.left hP' hx' n
      refine ⟨_, h, fun P D => (fire_out hQ N m P D).trans_le ?_⟩
      exact (g M ((P, 0) :: D)).trans (d P D)
  refine ⟨ha, fun k E C M hC hE hM => ?_⟩
  -- through the row, if it counts by its value
  have thr : ∀ P j X X', plug A (pt S (i + 1) nil) = pt P j X → plug A (it S i A n) = pt P j X' → ¬ (j = t ∧ k = t) →
      ∃ E', Ex t k (plug A (it S i A n)) E' ∧ Se C M E E' := by
    intro P j X X' e e' q
    rw [e] at hE ha
    rw [e'] at ha ⊢
    obtain ⟨E0, a, ⟨h, h', _⟩ | ⟨_, V, d, g⟩⟩ := ex_pt.1 hE
    · exact absurd ⟨h, h'⟩ q
    · obtain ⟨V', d', s⟩ := ha V d
      exact ⟨_, ex_pt.2 ⟨E0, a, .inr ⟨q, V', d', .refl _⟩⟩, lift hC g s 0⟩
  -- through the way, if it counts by its exponent
  have wayt : k = t → (∀ f ∈ A, f.2 = t) → ∃ E', Ex t k (plug A (it S i A n)) E' ∧ Se C M E E' := by
    rintro rfl hA
    obtain ⟨E0, Q, hQ, g, hx, h⟩ := dec hi A _ E hA (fun _ => rfl) (by omega) hE
    have hQC : ∀ f ∈ Q ++ C, f.2 = 1 := fun f hf => (List.mem_append.1 hf).elim (hQ f) (hC f)
    obtain ⟨b, hP⟩ := hM.plug
    have hx' : HX _ S E0 (Q ++ C) A i := fun A1 P e A2 q Z V hz hV => (hx A1 P e A2 q Z V hz hV).up (by
      rw [plug_app]; exact ge_emb (wrapAll C (fun f hf => (hC f hf).ge) (.of _ (rl _))))
    obtain ⟨N, m, h'⟩ := rows' (by omega) hQC b.left hP hx' n
    refine ⟨_, h _ _ hit h'.plug.1, fun P D => (fire_in hQC N m P D).trans_le (geC hC g _)⟩
  rcases List.eq_nil_or_concat A with rfl | ⟨B, ⟨P, e⟩, rfl⟩
  · by_cases q : i + 1 = t ∧ k = t
    · exact wayt q.2 (by simp)
    · obtain ⟨E0, a, ⟨h, h', _⟩ | ⟨_, V, d, g⟩⟩ := ex_pt.1 hE
      · exact absurd ⟨h, h'⟩ q
      · obtain ⟨V', d', s⟩ := ha V d
        refine ⟨_, ?_, lift hC g s 0⟩
        cases n with
        | zero => exact a.up (ge_emb' (emb_left _ _))
        | succ n =>
          exact ex_pt.2 ⟨E0, a, .inr ⟨by omega, V', d', ge_emb' (.pt (rl _) le_rfl (.of _
            (gc_emb (min_le_min_right k (Nat.le_succ i)) (rl V'))))⟩⟩
  · rw [List.concat_eq_append] at *
    by_cases q : e = t ∧ k = t
    · refine wayt q.2 fun f hf => ?_
      obtain ⟨b1, _, _⟩ := all B P e rfl
      rcases List.mem_append.1 hf with hf | hf
      · exact b1 f hf
      · rw [List.mem_singleton.1 hf]; exact q.1
    · exact thr P e _ _ (by rw [plug_app]; rfl) (by rw [plug_app]; rfl) q

/-! ## The ranks -/
section ranks
variable {m : ℕ → ℕ∞}
theorem kd_plug {b C X} : Kd b (plug C X) ↔ (∀ f ∈ C, Kd b f.1 ∧ f.2 ≤ b) ∧ Kd b X := by
  induction C generalizing X with
  | nil => simp [plug]
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    simp only [plug, ih, Kd, List.mem_cons, forall_eq_or_imp]
    tauto
theorem kd_step {b w v} (hs : Kd b w) (h : Step (Bd m) w v) : Kd b v := by
  cases h with
  | top => exact hs.1
  | zero P j B S k =>
    obtain ⟨c, h⟩ := kd_plug.1 hs
    refine kd_plug.2 ⟨fun f hf => c f (by simp [hf]), ?_⟩
    have cP := c (P, j) (by simp)
    induction k with
    | zero => exact ⟨cP.1, cP.2, h.1⟩
    | succ k ih => exact ⟨ih, cP.2, h.1⟩
  | go A B S i k _ =>
    obtain ⟨c, h⟩ := kd_plug.1 hs
    refine kd_plug.2 ⟨c, ?_⟩
    have := h.2.1
    induction k with
    | zero => exact h.1
    | succ k ih => exact ⟨h.1, by omega, kd_plug.2 ⟨fun f hf => c f (by simp [hf]), ih⟩⟩
/-- A dominated row has no greater rank. -/
theorem rank_do (ht : 0 < t) (hm : ∀ i, 0 < i → i < t → m i ≤ 1) {w Y} (hw : Kd t w) (h : Do t w Y) :
    (ends_bd m w).rank ≤ rk (pt nil 0 Y) := by
  induction o : rk (pt nil 0 Y) using WellFoundedLT.induction generalizing w Y with
  | _ o ih =>
    subst o
    refine RoadFootOne.rank_up _ fun v s => ?_
    have step : ∃ Y', Do t v Y' ∧ rk (pt nil 0 Y') < rk (pt nil 0 Y) := by
      have use : ∀ {R R'} B, Imp t R R' → w = plug B R → v = plug B R' → ∃ Y', Do t v Y' ∧ rk (pt nil 0 Y') < rk (pt nil 0 Y) := by
        rintro R R' B I rfl rfl
        obtain ⟨Y', a, s⟩ := (I.plug B).1 Y h
        exact ⟨Y', a, (rk_le (.single (rem [(nil, 0)] Y' 0))).trans_lt (s nil [])⟩
      cases s with
      | top =>
        obtain ⟨M, E, a, _, _, d⟩ := do_pt.1 h
        exact ⟨M, a, (rk_lt (TransGen.trans_right (era' [(nil, 0)] M 1 E) (.single (rem [(nil, 0)] M 1)))).trans_le (d nil [])⟩
      | zero P j B S n => exact use B (zero_imp ht P j S n) rfl rfl
      | go A B S i n g =>
        obtain ⟨c, k⟩ := kd_plug.1 hw
        have hi : i + 1 ≤ t := k.2.1
        refine use B (go_imp hi (fun f hf => ⟨g.1 f hf, (c f (by simp [hf])).2⟩) ?_ n) (plug_app _ _ _) (plug_app _ _ _)
        rcases Nat.lt_or_ge (i + 1) t with q | q
        · left; exact_mod_cast g.2.1.trans (hm _ (Nat.succ_pos i) q)
        · right; omega
    obtain ⟨Y', a, l⟩ := step
    exact (ih _ l (kd_step hw s) a rfl).trans_lt l

/-! ### Each word is dominated by a word that 0 3 reaches -/
def Gr (L : ℕ) : ℕ → F | 0 => nil | d + 1 => ro nil (Gr L d) (L + 1)
theorem ro_gw {M E n n'} (h : n ≤ n') : Gw (ro M E n') (ro M E n) := gw_emb (ro_emb (rl M) (.of _ (rl E)) h)
theorem ones_ro (E) {a b} (h : a ≤ b) : Emb none (ones a) (ro nil E b) := by
  induction b generalizing a with
  | zero => rw [Nat.le_zero.1 h]; exact .nil
  | succ b ih =>
    cases a with
    | zero => exact .bot _
    | succ a => exact .pt (ih (by omega)) le_rfl (.of _ (.bot _))
theorem dominated (W) (hW : Kd t W) : ∃ N, ∀ L ≥ N, ∀ d ≥ N, ∀ l ≥ N, l ≤ L + 1 →
    Do t W (ro nil (Gr L d) l) ∧ ∀ k ≤ t, Ex t k W (ro nil (Gr L d) l) := by
  induction W with
  | nil =>
    refine ⟨t + 2, fun L hL d hd l hl _ => ⟨trivial, fun k hk => ex_nil.2 (ge_emb' ?_)⟩⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact ro_emb (n := 1) .nil (.of _ (ones_ro _ (by omega))) (by omega)
  | pt S j X i1 i2 =>
    obtain ⟨N1, h1⟩ := i1 hW.1
    obtain ⟨N2, h2⟩ := i2 hW.2.2
    have hD : ∀ L ≥ N1 + N2 + t + 3, ∀ d ≥ N1 + N2 + 1, ∀ l ≥ N1 + N2 + 1, l ≤ L + 1 → Do t (pt S j X) (ro nil (Gr L d) l) := by
      intro L hL d hd l hl hl'
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      exact do_pt.2 ⟨ro nil (Gr L (d + 1)) l, Gr L (d + 1), (h1 L (by omega) _ (by omega) l (by omega) (by omega)).1,
        (h2 L (by omega) _ (by omega) l (by omega) (by omega)).1,
        (h2 L (by omega) d (by omega) (L + 1) (by omega) le_rfl).2 j hW.2.1, .refl _⟩
    refine ⟨N1 + N2 + t + 3, fun L hL d hd l hl hl' => ⟨hD L hL d (by omega) l (by omega) hl', fun k hk => ?_⟩⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 + 1 := ⟨d - 2, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    refine ex_pt.2 ⟨ro nil (Gr L (d + 1 + 1)) l, (h1 L (by omega) _ (by omega) l (by omega) (by omega)).2 k hk, ?_⟩
    by_cases q : j = t ∧ k = t
    · exact .inl ⟨q.1, q.2, Gr L (d + 1 + 1), (h2 L (by omega) (d + 1) (by omega) (L + 1) (by omega) le_rfl).2 t le_rfl, .refl _⟩
    · refine .inr ⟨q, Gr L (d + 1), hD L hL d (by omega) (L + 1) (by omega) le_rfl, ge_emb' (.pt (rl _) le_rfl (.of _ ?_))⟩
      exact .pt (ones_ro _ (by have := min_le_right j k; omega)) (Nat.zero_le 1) (.of _ (rl _))
theorem tower (L d) : ∀ C, plug C (it nil 1 [] (d + 1)) ⟶* plug C (pt (Gr L d) 0 nil) := by
  induction d with
  | zero => exact fun C => low C nil (Nat.zero_le 1)
  | succ d ih => exact fun C => (ih ((nil, 1) :: C)).trans (dupn nil C (Gr L d) L).to_reflTransGen
theorem kd_it (k) : Kd t (it nil t [] k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨trivial, le_rfl, ih⟩

open RoadFootTwoAll RoadFootReachCount
theorem upper (ht : 0 < t) (hm : ∀ i, 0 < i → i < t → m i ≤ 1) : (ends_bd m (start t)).rank ≤ (ends (start 1)).rank := by
  refine RoadFootOne.rank_up _ fun v s => ?_
  obtain ⟨k, rfl⟩ := RoadFootOne.first s rfl
  have hk : Kd t (pt nil 0 (it nil t [] k)) := ⟨trivial, Nat.zero_le _, kd_it k⟩
  obtain ⟨N, h⟩ := dominated _ hk
  refine (rank_do ht hm hk (h N le_rfl N le_rfl N le_rfl (Nat.le_succ N)).1).trans_lt ?_
  have a : rk (pt nil 0 (ro nil (Gr N N) N)) ≤ rk (pt nil 0 (Gr N (N + 1))) :=
    ro_gw (M := nil) (E := Gr N N) (Nat.le_succ N) nil []
  refine a.trans_lt (rk_lt ?_)
  have g : Max Set.univ (1 + 1) [] [(nil, 0)] :=
    ⟨fun h => absurd trivial h, fun _ => ⟨by simp, by intro f B' e; cases e; simp⟩⟩
  have t0 : Step (Max Set.univ) (start 1) (plug [(nil, 0)] (it nil 1 [] (N + 1 + 1))) := .go [] [(nil, 0)] nil 1 (N + 1 + 1) g
  exact TransGen.head' t0 ((tower N (N + 1) [(nil, 0)]).tail (rem [(nil, 0)] _ 0))
theorem lv_one (ht : 0 < t) : lv {t} t = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have : ∀ k ≤ s, lv {s + 1} k = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro h; rw [lv_out _ (by simp; omega), ih (by omega)]
  rw [lv_in _ (by simp), this s le_rfl]
theorem lower (ht : 0 < t) (h2 : m t = ⊤) : (ends (start 1)).rank ≤ (ends_bd m (start t)).rank := by
  refine RoadFootOne.rank_up _ fun v s => ?_
  obtain ⟨k, rfl⟩ := start_step s rfl
  have b0 : Bd m (t + 1) [] [(nil, 0)] := ⟨by simp, by simp, fun f B' e k => by cases e; simp at k⟩
  have s0 : Step (Bd m) (start t) (pt nil 0 (it nil t [] k)) := .go [] [(nil, 0)] nil t k b0
  obtain ⟨y, l⟩ := rank_trans (ends_bd m (start t)) (.single s0)
  obtain ⟨x, l'⟩ := lm_rank (I := {t}) (ex_bd m) (fun i hi A B h => by
    obtain rfl : i = t := hi
    refine ⟨fun q => absurd (Set.mem_singleton _) q, fun _ => ⟨h.1, fun f B' e => ?_⟩⟩
    by_contra q
    have := h.2.2 f B' e (by omega)
    rw [h2] at this
    exact absurd this (ENat.coe_ne_top _)) y
  have e : lm {t} (pt nil 0 (it nil t [] k)) = pt nil 0 (it nil 1 [] k) := by
    have : ∀ k, lm {t} (it nil t [] k) = it nil 1 [] k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [it, it, lm, RoadFootReachMono.plug, ih, lv_one ht]; rfl
    rw [lm, this]; rfl
  revert x
  rw [e]
  exact fun x l' => l'.trans_lt l
/-- **Bounds 0 and 1 below a bound from 2 on do not count.** If all kinds below `t` have a bound 0 or 1, in any order, and kind `t` one
of at least 2, or none, then 0 (t + 2) has the rank of 0 3 without any bound. -/
theorem swallow_all (ht : 0 < t) (hm : ∀ i, 0 < i → i < t → m i ≤ 1) (h2 : 2 ≤ m t) :
    (ends_bd m (start t)).rank = (ends (start 1)).rank := by
  classical
  refine le_antisymm (upper ht hm) ?_
  let u : ℕ → ℕ∞ := fun i => if i ∈ ({t} : Set ℕ) then ⊤ else 0
  have e : Bd u = RoadFootReachMono.Max ({t} : Set ℕ) := by
    ext i A B
    exact bd_max (fun i q => if_neg q) (fun i q => if_pos q) i A B
  have H := start_ge (I := {t}) (m := m) (fun i hi => by obtain rfl : i = t := hi; exact h2) t (ends_bd m (start t))
  rw [← e] at H
  obtain ⟨_, l⟩ := H
  exact (lower (m := u) ht (by simp [u])).trans l
/-- **For words**, with the definitions of `RoadFootWords`: limits 0 or 1 for the jumps 2, …, t, in any order, and at least 2 or none
for the jump t + 1. Then 0 (t + 2) has the rank that 0 3 has without any limit. -/
theorem swallow_words {m : ℕ → Option ℕ} (ht : 0 < t) (hm : ∀ j, 2 ≤ j → j ≤ t → ∃ b ≤ 1, m j = some b)
    (h2 : ∀ b, m (t + 1) = some b → 2 ≤ b) :
    (RoadFootWords.ends m (N := t + 2) (by omega)).rank = (RoadFootWords.ends (fun _ => none) (N := 3) (by omega)).rank := by
  rw [RoadFootWords.rank_start m t, RoadFootWords.rank_start _ 1, RoadFootOne.no_bound (m := RoadFootWords.bound fun _ => none) (fun i => rfl)]
  refine swallow_all ht (fun i h0 hi => ?_) ?_
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, hb, e⟩ := hm (i + 2) (by omega) (by omega)
    change (m (i + 2)).elim ⊤ _ ≤ 1
    rw [e]; exact (show (b : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) from Nat.cast_le.2 hb)
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    change 2 ≤ (m (s + 2)).elim ⊤ _
    cases h : m (s + 2) with
    | none => exact le_top
    | some b => exact (show ((2 : ℕ) : ℕ∞) ≤ (b : ℕ∞) from Nat.cast_le.2 (h2 b h))
end ranks
end LogicUnity.CrossRepo.RoadFootSwallow

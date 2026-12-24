import LogicUnity.CrossRepo.RoadMixedRowsMap
import LogicUnity.CrossRepo.RoadMixedRecogForest

/-!
# Recognized Mixed tapes, part 6: maps of rows with exponent items are maps of forests

A list of rows with depth, label and mark. `IsMapS X Y f`: f keeps order, labels, sections and the parents of direct rows, as `IsMap` of `RoadMixedRowsDef`, and
(5) if the row j is an exponent item of the row i, then f j is an exponent item of f i or lies in the section of one.
`fs d F`: the rows of the forest F. **`maps_iff`**: such a map from `fs 0 F` to `fs 0 G` exists iff `Inc .top F G`, for forests with one root n without a mark.
The part without marks is taken from `RoadMixedRowsMap` (`LM`), by leaving out the marks (`er`).
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.MixedRows (Lab Frt Ls LM IsMap Sec Par fl dep dep_l dep_r dep_s sec_l sec_r sec_s sec_x sec_0 ge_app ge_one ge_fl hd_fl glue glue_l glue_r cut_at sh1 cut_trees par_of dep_of step_fl)
open FF

abbrev Ms := List (ℕ × Lab × Bool)
/-- Depth and label. -/
def pl (X : Ms) : Ls := X.map fun r => (r.1, r.2.1)
/-- The row i is an exponent item. -/
def mk (X : Ms) (i : ℕ) : Bool := (X.getD i (0, .n, false)).2.2
/-- **The maps of the relation ⊑\*.** -/
structure IsMapS (X Y : Ms) (f : ℕ → ℕ) : Prop where
  map : IsMap (pl X) (pl Y) f
  exp : ∀ i j, j < X.length → mk X j = true → Par (pl X) i j → ∃ t, t < Y.length ∧ mk Y t = true ∧ Par (pl Y) (f i) t ∧ (t = f j ∨ Sec (pl Y) t (f j))
@[simp] theorem pl_len (X : Ms) : (pl X).length = X.length := by simp [pl]
theorem IsMapS.refl (X : Ms) : IsMapS X X id :=
  ⟨⟨fun _ h => h, fun _ _ h _ => h, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩, fun _ j l h p => ⟨j, l, h, p, .inl rfl⟩⟩
theorem IsMapS.trans {X Y Z : Ms} {f g : ℕ → ℕ} (h : IsMapS X Y f) (k : IsMapS Y Z g) : IsMapS X Z (g ∘ f) := by
  refine ⟨⟨fun i a => k.map.bd _ (h.map.bd i a), fun i j a b => k.map.lt _ _ (h.map.lt i j a b) (h.map.bd j b), fun i a => (k.map.lb _ (h.map.bd i a)).trans (h.map.lb i a),
    fun i j a b => (h.map.sec i j a b).trans (k.map.sec _ _ (h.map.bd i a) (h.map.bd j b)),
    fun i j a b c d => k.map.par _ _ (h.map.bd i a) (h.map.bd j b) (by rw [h.map.lb j b]; exact c) (h.map.par i j a b c d)⟩, fun i j l m p => ?_⟩
  obtain ⟨t, a, b, c, d⟩ := h.exp i j l m p
  obtain ⟨u, a', b', c', d'⟩ := k.exp _ t a b c
  have hj : f j < (pl Y).length := h.map.bd j (by simpa using l)
  refine ⟨u, a', b', c', ?_⟩
  rcases d with rfl | d
  · exact d'
  · have d := (k.map.sec t (f j) (by simpa using a) hj).mp d
    exact .inr (d'.elim (fun e => by rw [e]; exact d) fun e => e.trans d)

/-- Without the marks. -/
def er : FF → Frt | .nil => .nil | .cons l _ k r => .cons l (er k) (er r)
/-- The marks of the rows. -/
def ms : FF → List Bool | .nil => [] | .cons _ x k r => (x :: ms k) ++ ms r
def fs (d : ℕ) : FF → Ms | .nil => [] | .cons l x k r => ((d, l, x) :: fs (d+1) k) ++ fs d r
theorem er_app : ∀ F G : FF, er (F ++ G) = er F ++ er G | .nil, _ => rfl | .cons l x k r, G => by rw [cons_app, er, er, er_app r G]; rfl
theorem ms_app : ∀ F G : FF, ms (F ++ G) = ms F ++ ms G | .nil, _ => rfl | .cons l x k r, G => by rw [cons_app, ms, ms, ms_app r G, List.append_assoc]
theorem ms_len : ∀ (F : FF) (d : ℕ), (ms F).length = (fl d (er F)).length
  | .nil, _ => rfl
  | .cons l x k r, d => by simp only [ms, er, fl, List.length_append, List.length_cons, ms_len k (d+1), ms_len r d]
theorem pl_fs : ∀ (F : FF) (d : ℕ), pl (fs d F) = fl d (er F)
  | .nil, _ => rfl
  | .cons l x k r, d => by rw [fs, er, fl, ← pl_fs k, ← pl_fs r]; simp [pl]
def mg (M : List Bool) (i : ℕ) : Bool := M.getD i false
theorem mk_fs (F : FF) (d i : ℕ) : mk (fs d F) i = mg (ms F) i := by
  have : ∀ (F : FF) (d : ℕ), (fs d F).map (fun r => r.2.2) = ms F := by
    intro F
    induction F with
    | nil => exact fun _ => rfl
    | cons l x k r i j => intro d; rw [fs, ms, ← i (d+1), ← j d]; simp
  rw [mg, ← this F d, mk]
  simp [List.getD]
  cases (fs d F)[i]? <;> rfl
theorem er_split : ∀ {F : FF} {P Q : Frt}, er F = P ++ Q → ∃ P' Q', F = P' ++ Q' ∧ er P' = P ∧ er Q' = Q
  | F, .nil, Q, h => ⟨.nil, F, rfl, rfl, h⟩
  | .nil, .cons _ _ _, _, h => by cases h
  | .cons l x k r, .cons l' k' r', Q, h => by
    simp only [er, MixedRows.Frt.cons_app, Frt.cons.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    obtain ⟨P', Q', rfl, rfl, rfl⟩ := er_split h
    exact ⟨.cons l x k P', Q', rfl, rfl, rfl⟩
theorem mg_l {M N : List Bool} {i : ℕ} (h : i < M.length) : mg (M ++ N) i = mg M i := by simp [mg, List.getD, List.getElem?_append_left h]
theorem mg_r {M N : List Bool} {i : ℕ} : mg (M ++ N) (M.length + i) = mg N i := by simp [mg, List.getD, List.getElem?_append_right]
theorem mg_lt {M : List Bool} {i : ℕ} (h : mg M i = true) : i < M.length := by
  by_contra c
  rw [mg, List.getD, List.getElem?_eq_none (by omega)] at h; cases h

/-! ### Marks in a part of the list -/

/-- The row j is a marked row of the depth c or lies below one. -/
def Bl (Y : Ls) (N : List Bool) (c j : ℕ) : Prop := ∃ t, mg N t = true ∧ dep Y t = c ∧ (t = j ∨ Sec Y t j)
section
variable {A B : Ls} {M N : List Bool} {c j : ℕ} (e : M.length = A.length)
include e
theorem bl_l (h : j < A.length) : Bl (A ++ B) (M ++ N) c j ↔ Bl A M c j := by
  refine exists_congr fun t => ?_
  constructor
  · rintro ⟨a, b, d⟩
    have : t < A.length := d.elim (fun d => by omega) fun d => by have := d.1; omega
    exact ⟨by rwa [mg_l (by omega)] at a, by rwa [dep_l this] at b, d.imp id (sec_l h).mp⟩
  · rintro ⟨a, b, d⟩
    have : t < A.length := d.elim (fun d => by omega) fun d => by have := d.1; omega
    exact ⟨by rwa [mg_l (by omega)], by rwa [dep_l this], d.imp id (sec_l h).mpr⟩
theorem bl_r (h : Bl B N c j) : Bl (A ++ B) (M ++ N) c (A.length + j) := by
  obtain ⟨t, a, b, d⟩ := h
  exact ⟨A.length + t, by rwa [← e, mg_r], by rwa [dep_r], d.imp (fun h => by rw [h]) sec_r.mpr⟩
theorem bl_r' {q : ℕ} (a : MixedRows.Ge q A) (b : dep B 0 ≤ q) (h : Bl (A ++ B) (M ++ N) c (A.length + j)) : Bl B N c j := by
  obtain ⟨t, u, v, w⟩ := h
  rcases cut_at A.length t with l | ⟨t, rfl⟩
  · rcases w with w | w
    · omega
    · exact (sec_x a l b w).elim
  · exact ⟨t, by rwa [← e, mg_r] at u, by rwa [dep_r] at v, w.imp (fun h => by omega) sec_r.mp⟩
end
theorem bl_s {x : ℕ × Lab} {Y : Ls} {y : Bool} {N : List Bool} {c j : ℕ} (h : Bl Y N c j) : Bl (x :: Y) (y :: N) c (j+1) := by
  have := bl_r (A := [x]) (M := [y]) rfl h
  simpa [Nat.add_comm 1] using this

/-- Clause (5) for a map of parts; m says where the roots go. -/
structure Mk (m : Md) (d e : ℕ) (X Y : Ls) (M N : List Bool) (f : ℕ → ℕ) : Prop where
  pr : ∀ i j, j < X.length → mg M j = true → Sec X i j → dep X j = dep X i + 1 → Bl Y N (dep Y (f i) + 1) (f j)
  rt : ∀ j, j < X.length → mg M j = true → dep X j = d → m = .exp ∨ m = .top ∧ Bl Y N e (f j)

theorem Mk.app {m : Md} {d e : ℕ} {A A' B B' : Ls} {M M' N N' : List Bool} {f g : ℕ → ℕ} (h : Mk m d e A A' M M' f) (k : Mk m d e B B' N N' g) (q : M.length = A.length) (q' : M'.length = A'.length)
    (bd : ∀ i, i < A.length → f i < A'.length) (a : MixedRows.Ge d A) (b : dep B 0 ≤ d) : Mk m d e (A ++ B) (A' ++ B') (M ++ N) (M' ++ N') (glue A.length A'.length f g) := by
  constructor
  · intro i j l
    rcases cut_at A.length i with c | ⟨t, rfl⟩ <;> rcases cut_at A.length j with c' | ⟨t', rfl⟩
    · rw [glue_l c, glue_l c', sec_l c', dep_l c, dep_l c', dep_l (bd i c), mg_l (by omega), bl_l q' (bd j c')]
      exact h.pr i j c'
    · exact fun _ x => (sec_x a c b x).elim
    · exact fun _ x => by have := x.1; omega
    · rw [glue_r, glue_r, sec_r, dep_r, dep_r, dep_r, ← q, mg_r]
      exact fun u v w => bl_r q' (k.pr t t' (by simp at l; omega) u v w)
  · intro j l
    rcases cut_at A.length j with c' | ⟨t', rfl⟩
    · rw [glue_l c', dep_l c', mg_l (by omega), bl_l q' (bd j c')]
      exact h.rt j c'
    · rw [glue_r, dep_r, ← q, mg_r]
      exact fun u v => (k.rt t' (by simp at l; omega) u v).imp id (And.imp id (bl_r q'))
theorem Mk.node {m : Md} {d e : ℕ} {l : Lab} {x y : Bool} {K K' : Ls} {M N : List Bool} {f : ℕ → ℕ} (h : Mk .top (d+1) (e+1) K K' M N f) (a : MixedRows.Ge (d+1) K) (b : x = true → m.sub y = .exp) :
    Mk m d e ((d, l) :: K) ((e, l) :: K') (x :: M) (y :: N) (sh1 f) := by
  constructor
  · rintro (_ | i) (_ | j) l
    · exact fun _ x => by have := x.1; omega
    · intro u _ w
      rcases h.rt j (by simpa using l) u w with q | ⟨_, q⟩
      · cases q
      · exact bl_s q
    · exact fun _ x => by have := x.1; omega
    · rw [sec_s]
      exact fun u v w => bl_s (h.pr i j (by simpa using l) u v w)
  · rintro (_ | j) l
    · intro u _
      have b := b u
      cases m with
      | exp => exact .inl rfl
      | oth => cases b
      | top =>
        cases y with
        | false => cases b
        | true => exact .inr ⟨rfl, 0, rfl, rfl, .inl rfl⟩
    · intro _ w
      have := a j (by simpa using l); rw [dep_s] at w; omega
theorem Mk.under {m : Md} {d e : ℕ} {l : Lab} {y : Bool} {X K' : Ls} {M N : List Bool} {f : ℕ → ℕ} (h : Mk (m.sub y) d (e+1) X K' M N f) (bd : ∀ i, i < X.length → f i < K'.length) (a : MixedRows.Ge (e+1) K') :
    Mk m d e X ((e, l) :: K') M (y :: N) (fun i => f i + 1) := by
  constructor
  · exact fun i j l u v w => bl_s (h.pr i j l u v w)
  · intro j l u w
    rcases h.rt j l u w with q | ⟨q, _⟩
    · cases m with
      | exp => exact .inl rfl
      | oth => cases q
      | top =>
        cases y with
        | false => cases q
        | true => exact .inr ⟨rfl, 0, rfl, rfl, .inr (sec_0 a (bd j l))⟩
    · exact (sub_top _ _ q).elim
theorem Mk.nil {m : Md} {d e : ℕ} {Y : Ls} {N : List Bool} : Mk m d e [] Y [] N id := by constructor <;> intro i <;> simp

theorem maps_of_inc {m : Md} {F G : FF} (h : Inc m F G) : ∀ d e : ℕ, ∃ f, LM (decide (m = .top)) d e (fl d (er F)) (fl e (er G)) f ∧ Mk m d e (fl d (er F)) (fl e (er G)) (ms F) (ms G) f := by
  induction h with
  | nil => exact fun _ _ => ⟨id, .nil, .nil⟩
  | @mat m l x y k r k' r' a b _ _ i i' =>
    intro d e
    have g₁ := ge_app (ge_one (d := d) (l := l)) ((ge_fl (d+1) (er k)).mono (by omega))
    obtain ⟨f, h, p⟩ := i (d+1) (e+1)
    obtain ⟨g, k, q⟩ := i' d e
    have n := h.node (s := decide (m = .top)) (l := l) (ge_fl _ _) (ge_fl _ _) fun q => by simp [a q]
    refine ⟨_, n.app k g₁ ?_ (hd_fl _ _) (hd_fl _ _), (p.node (ge_fl _ _) b).app q ?_ ?_ n.bd g₁ (hd_fl _ _)⟩
    · exact ge_app ge_one ((ge_fl _ _).mono (by omega))
    · simp [ms_len _ (d+1)]
    · simp [ms_len _ (e+1)]
  | @down m l y X Y Z k r z _ _ i i' =>
    intro d e
    obtain ⟨f, h, p⟩ := i d (e+1)
    obtain ⟨g, k, q⟩ := i' d e
    subst z
    rw [er_app, MixedRows.fl_app, ms_app]
    rw [show decide (m.sub y = .top) = false from decide_eq_false (sub_top _ _)] at h
    refine ⟨_, h.under.app k (ge_fl _ _) (ge_app ge_one ((ge_fl _ _).mono (by omega))) (hd_fl _ _) (hd_fl _ _), (p.under h.bd (ge_fl _ _)).app q (ms_len _ _) ?_ (h.under (s := false)).bd (ge_fl _ _) (hd_fl _ _)⟩
    simp [ms_len _ (e+1)]

/-- Clause (5) on a part of the rows. -/
theorem Mk.seg {s : Bool} {m m' : Md} {d e d' e' : ℕ} {A B C A' B' C' : Ls} {MA M MC MA' M' MC' : List Bool} {f : ℕ → ℕ} (h : Mk m d e (A ++ B ++ C) (A' ++ B' ++ C') (MA ++ M ++ MC) (MA' ++ M' ++ MC') f)
    (hl : LM s d e (A ++ B ++ C) (A' ++ B' ++ C') f)
    (qA : MA.length = A.length) (q : M.length = B.length) (qA' : MA'.length = A'.length) (q' : M'.length = B'.length)
    (im : ∀ i, i < B.length → A'.length ≤ f (A.length + i) ∧ f (A.length + i) < A'.length + B'.length)
    (rt : ∀ i, i < B.length → mg M i = true → dep B i = d' → m' = .exp ∨ m' = .top ∧ Bl B' M' e' (f (A.length + i) - A'.length)) :
    Mk m' d' e' B B' M M' (fun i => f (A.length + i) - A'.length) := by
  refine ⟨fun i j l u v w => ?_, rt⟩
  have li : i < B.length := v.1.trans l
  obtain ⟨a, a'⟩ := im i li
  obtain ⟨b, b'⟩ := im j l
  obtain ⟨t, ht⟩ : ∃ t, f (A.length + i) = A'.length + t := ⟨_, (Nat.add_sub_cancel' a).symm⟩
  obtain ⟨t', ht'⟩ : ∃ t, f (A.length + j) = A'.length + t := ⟨_, (Nat.add_sub_cancel' b).symm⟩
  have o := hl.lt (A.length + i) (A.length + j) (by have := v.1; omega) (by simp; omega)
  have h := h.pr (A.length + i) (A.length + j) (by simp; omega) (by rw [mg_l (by simp; omega), ← qA, mg_r]; exact u) (by rw [sec_l (by simp; omega), sec_r]; exact v)
    (by rw [dep_l (A := A ++ B) (by simp; omega), dep_l (A := A ++ B) (by simp; omega), dep_r, dep_r]; exact w)
  simp only [ht, ht', Nat.add_sub_cancel_left] at h ⊢
  rw [bl_l (by simp; omega) (by simp; omega), dep_l (by simp; omega), dep_r] at h
  obtain ⟨z, h₁, h₂, h₃⟩ := h
  have : A'.length + t < z := by
    by_contra c
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp c) with c | c
    · rcases h₃ with h₃ | h₃
      · omega
      · have := h₃.2 (A'.length + t) c (by omega)
        rw [dep_r] at this; omega
    · rw [c, dep_r] at h₂; omega
  obtain ⟨z, rfl⟩ : ∃ u, z = A'.length + u := ⟨z - A'.length, by omega⟩
  exact ⟨z, by rwa [← qA', mg_r] at h₁, by rwa [dep_r] at h₂, h₃.imp (fun h => by omega) sec_r.mp⟩

theorem fl_er (d : ℕ) (l : Lab) (x : Bool) (k r : FF) : fl d (er (.cons l x k r)) = ((d, l) :: fl (d+1) (er k)) ++ fl d (er r) := rfl
theorem inc_of_maps : ∀ {G F : FF} {m : Md} {d e : ℕ} {f : ℕ → ℕ}, LM (decide (m = .top)) d e (fl d (er F)) (fl e (er G)) f → Mk m d e (fl d (er F)) (fl e (er G)) (ms F) (ms G) f → Inc m F G
  | _, .nil, _, _, _, _, _, _ => .nil _ _
  | .nil, .cons l x k r, _, _, _, _, h, _ => by have := h.bd 0 (by simp [er, fl]); simp [er, fl] at this
  | .cons l' y k' r', .cons l x k r, m, d, e, f, h, p => by
    have g₀ : ∀ {d : ℕ} {l : Lab} {k : FF}, MixedRows.Ge d ((d, l) :: fl (d+1) (er k)) := ge_app ge_one ((ge_fl _ _).mono (by omega))
    by_cases z : f 0 = 0
    · -- the first row goes to the first row
      have h0 := h.lb 0 (by simp [er, fl])
      rw [z] at h0
      have hl : l' = l := h0
      subst hl
      have hd : l'.dir = true → m = .top := fun u => by simpa using (h.rt 0 (by simp [er, fl]) u rfl).1
      have hx : x = true → m.sub y = .exp := fun u => by
        rcases p.rt 0 (by simp [er, fl]) u rfl with rfl | ⟨rfl, t, a, _, b⟩
        · rfl
        · rw [z] at b
          have : t = 0 := b.elim id fun b => by have := b.1; omega
          subst this
          have a : y = true := a
          subst a; rfl
      have kin : ∀ i, i < (fl (d+1) (er k)).length → 1 ≤ f (1+i) ∧ f (1+i) < 1 + (fl (e+1) (er k')).length := by
        intro i l
        have a := (h.sec 0 (i+1) (by simp [er, fl]) (by simp [er, fl]; omega)).mp (by rw [fl_er, sec_l (by simpa using l)]; exact sec_0 (ge_fl _ _) l)
        rw [z] at a
        rw [Nat.add_comm 1 i]
        refine ⟨a.1, ?_⟩
        by_contra b
        obtain ⟨t, ht⟩ : ∃ t, f (i+1) = ((e, l') :: fl (e+1) (er k')).length + t := ⟨f (i+1) - ((e, l') :: fl (e+1) (er k')).length, by simp; omega⟩
        rw [ht, fl_er] at a
        exact sec_x (d := e) g₀ (by simp) (hd_fl _ _) a
      have rin : ∀ i, i < (fl d (er r)).length → 1 + (fl (e+1) (er k')).length ≤ f (1 + (fl (d+1) (er k)).length + i) := by
        intro i l
        by_contra b
        have c : 0 < f (1 + (fl (d+1) (er k)).length + i) := by have := h.lt 0 (1 + (fl (d+1) (er k)).length + i) (by omega) (by simp [er, fl]; omega); omega
        have a : Sec (fl e (er (.cons l' y k' r'))) (f 0) (f (1 + (fl (d+1) (er k)).length + i)) := by
          rw [z]
          obtain ⟨t, ht⟩ : ∃ t, f (1 + (fl (d+1) (er k)).length + i) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos c).symm⟩
          rw [ht] at b ⊢
          rw [fl_er, sec_l (by simp; omega)]
          exact sec_0 (ge_fl _ _) (by omega)
        have a := (h.sec 0 _ (by simp [er, fl]) (by simp [er, fl]; omega)).mpr a
        have : 1 + (fl (d+1) (er k)).length + i = ((d, l') :: fl (d+1) (er k)).length + i := by simp; omega
        rw [this, fl_er] at a
        exact sec_x (d := d) g₀ (by simp) (hd_fl _ _) a
      refine .mat hd hx ?_ ?_
      · have hh : LM (decide (m = .top)) d e ([(d, l')] ++ fl (d+1) (er k) ++ fl d (er r)) ([(e, l')] ++ fl (e+1) (er k') ++ fl e (er r')) f := h
        have pp : Mk m d e ([(d, l')] ++ fl (d+1) (er k) ++ fl d (er r)) ([(e, l')] ++ fl (e+1) (er k') ++ fl e (er r')) ([x] ++ ms k ++ ms r) ([y] ++ ms k' ++ ms r') f := p
        have T : ∀ i, i < (fl (d+1) (er k)).length → ∃ t, f (1+i) = 1 + t ∧ t < (fl (e+1) (er k')).length := fun i l => ⟨f (1+i) - 1, by have := kin i l; omega, by have := kin i l; omega⟩
        refine inc_of_maps (d := d+1) (e := e+1) (LM.seg hh kin ?_) (pp.seg hh rfl (ms_len _ _) rfl (ms_len _ _) kin ?_)
        · intro i l u w
          refine ⟨rfl, ?_⟩
          have a := h.par 0 (i+1) (by simp [er, fl]) (by simp [er, fl]; omega) (by rw [fl_er, MixedRows.lb_l (by simpa using l)]; exact u) (by rw [fl_er, sec_l (by simpa using l)]; exact sec_0 (ge_fl _ _) l)
            (by rw [fl_er, dep_l (by simpa using l), dep_l (by simp)]; exact w)
          obtain ⟨t, ht, lt⟩ := T i l
          rw [Nat.add_comm 1 i] at ht
          rw [z, ht, Nat.add_comm 1 t, fl_er, dep_l (by simp; omega), dep_l (by simp)] at a
          simp only [List.length_singleton, Nat.add_comm 1 i, ht, Nat.add_sub_cancel_left]
          exact a
        · intro i l u w
          refine .inr ⟨rfl, ?_⟩
          have a := pp.pr 0 (1+i) (by simp; omega) (by rw [mg_l (by simp [ms_len _ (d+1)]; omega)]; exact (mg_r (M := [x]) (N := ms k) (i := i)).trans u)
            (by rw [Nat.add_comm 1 i, sec_l (by simp; omega)]; exact sec_0 (ge_fl _ _) l) (by rw [dep_l (A := [(d, l')] ++ fl (d+1) (er k)) (by simp; omega), dep_l (A := [(d, l')] ++ fl (d+1) (er k)) (by simp)]; exact (dep_r (A := [(d, l')])).trans w)
          obtain ⟨t, ht, lt⟩ := T i l
          rw [z, ht, bl_l (by simp [ms_len _ (e+1)]) (by simp; omega), dep_l (by simp)] at a
          simp only [List.length_singleton, ht, Nat.add_sub_cancel_left]
          obtain ⟨v, a₁, a₂, a₃⟩ := a
          rcases v with _ | v
          · have a₂ : e = e + 1 := a₂
            omega
          · exact ⟨v, a₁, a₂, a₃.imp (fun h => by omega) fun h => sec_s.mp (by rwa [Nat.add_comm 1 t] at h)⟩
      · have hh : LM (decide (m = .top)) d e (((d, l') :: fl (d+1) (er k)) ++ fl d (er r) ++ []) (((e, l') :: fl (e+1) (er k')) ++ fl e (er r') ++ []) f := by simpa [er, fl] using h
        have pp : Mk m d e (((d, l') :: fl (d+1) (er k)) ++ fl d (er r) ++ []) (((e, l') :: fl (e+1) (er k')) ++ fl e (er r') ++ []) ((x :: ms k) ++ ms r ++ []) ((y :: ms k') ++ ms r' ++ []) f := by simpa [er, fl, ms] using p
        have T : ∀ i, i < (fl d (er r)).length → ∃ t, f (((d, l') :: fl (d+1) (er k)).length + i) = ((e, l') :: fl (e+1) (er k')).length + t ∧ t < (fl e (er r')).length := by
          intro i l
          have a := rin i l
          have b := hh.bd (((d, l') :: fl (d+1) (er k)).length + i) (by simp; omega)
          rw [show 1 + (fl (d+1) (er k)).length + i = ((d, l') :: fl (d+1) (er k)).length + i by simp; omega] at a
          refine ⟨f (((d, l') :: fl (d+1) (er k)).length + i) - ((e, l') :: fl (e+1) (er k')).length, ?_, ?_⟩ <;> simp at a b ⊢ <;> omega
        have im := fun i l => (T i l).elim fun t h => (⟨by omega, by omega⟩ : ((e, l') :: fl (e+1) (er k')).length ≤ f (((d, l') :: fl (d+1) (er k)).length + i) ∧ f (((d, l') :: fl (d+1) (er k)).length + i) < ((e, l') :: fl (e+1) (er k')).length + (fl e (er r')).length)
        refine inc_of_maps (d := d) (e := e) (LM.seg hh im ?_) (pp.seg hh (by simp [ms_len _ (d+1)]) (ms_len _ _) (by simp [ms_len _ (e+1)]) (ms_len _ _) im ?_)
        · intro i l u w
          have a := h.rt (((d, l') :: fl (d+1) (er k)).length + i) (by simp [er, fl]; omega) (by rw [fl_er, MixedRows.lb_r]; exact u) (by rw [fl_er, dep_r]; exact w)
          refine ⟨a.1, ?_⟩
          obtain ⟨t, ht, _⟩ := T i l
          have a := a.2
          rw [ht, Nat.add_sub_cancel_left]
          rwa [ht, fl_er, dep_r] at a
        · intro i l u w
          obtain ⟨t, ht, lt⟩ := T i l
          have a := p.rt (((d, l') :: fl (d+1) (er k)).length + i) (by simp [er, fl]; omega) (by rw [show ((d, l') :: fl (d+1) (er k)).length = (x :: ms k).length by simp [ms_len _ (d+1)], ms, mg_r]; exact u) (by rw [fl_er, dep_r]; exact w)
          refine a.imp id (And.imp id fun a => ?_)
          rw [ht, Nat.add_sub_cancel_left]
          rw [ht, fl_er, ms] at a
          exact bl_r' (by simp [ms_len _ (e+1)]) g₀ (hd_fl _ _) a
    · -- the first row goes further
      have pos : ∀ i, i < (fl d (er (.cons l x k r))).length → 1 ≤ f i := by
        intro i l
        rcases i with _ | i
        · omega
        · have := h.lt 0 (i+1) (by omega) l; omega
      obtain ⟨P, Q, e₀, u, v⟩ := cut_trees (X := []) (f := f) (c := 1 + (fl (e+1) (er k')).length) d (er (.cons l x k r)) 0 (fun i j a b => h.lt i j a (by omega)) (by
        intro i j a b x y
        rw [Nat.zero_add] at y ⊢
        have x := (h.sec i j a b).mp x
        by_contra w
        obtain ⟨t, ht⟩ : ∃ t, f j = ((e, l') :: fl (e+1) (er k')).length + t := ⟨f j - ((e, l') :: fl (e+1) (er k')).length, by simp; omega⟩
        rw [ht, fl_er] at x
        exact sec_x (d := e) g₀ (by simp; omega) (hd_fl _ _) x)
      obtain ⟨P, Q, e₁, rfl, rfl⟩ := er_split e₀
      rw [e₁] at h p pos ⊢
      rw [er_app, MixedRows.fl_app] at h p pos
      rw [ms_app] at p
      have len : ∀ {i}, i < (fl d (er P)).length → i < (fl d (er P) ++ fl d (er Q)).length := fun l => by simp; omega
      have lP := ms_len P d
      refine .down rfl ?_ ?_
      · have hh : LM (decide (m = .top)) d e ([] ++ fl d (er P) ++ fl d (er Q)) ([(e, l')] ++ fl (e+1) (er k') ++ fl e (er r')) f := h
        have pp : Mk m d e ([] ++ fl d (er P) ++ fl d (er Q)) ([(e, l')] ++ fl (e+1) (er k') ++ fl e (er r')) ([] ++ ms P ++ ms Q) ([y] ++ ms k' ++ ms r') f := p
        have T : ∀ i, i < (fl d (er P)).length → ∃ t, f i = t + 1 ∧ t < (fl (e+1) (er k')).length := fun i l => by
          have a := u i l
          have b := pos i (len l)
          rw [Nat.zero_add] at a
          exact ⟨f i - 1, by omega, by omega⟩
        have im : ∀ i, i < (fl d (er P)).length → [(e, l')].length ≤ f (([] : Ls).length + i) ∧ f (([] : Ls).length + i) < [(e, l')].length + (fl (e+1) (er k')).length := fun i l => by
          obtain ⟨t, a, b⟩ := T i l
          simp only [List.length_nil, Nat.zero_add, List.length_singleton, a]; omega
        have dt : ∀ t, t < (fl (e+1) (er k')).length → dep (fl e (er (.cons l' y k' r'))) (t+1) ≠ e := fun t l => by
          rw [fl_er, dep_l (by simp; omega), dep_s]
          have := ge_fl (e+1) (er k') t l; omega
        have s₀ : (decide (m.sub y = .top)) = false := decide_eq_false (sub_top _ _)
        have H := LM.seg (s' := false) (d' := d) (e' := e+1) hh im (by
          intro i l x w
          exfalso
          have a := (h.rt i (len l) (by rw [MixedRows.lb_l l]; exact x) (by rw [dep_l l]; exact w)).2
          obtain ⟨t, ht, lt⟩ := T i l
          rw [ht] at a
          exact dt t lt a)
        rw [← s₀] at H
        refine inc_of_maps (d := d) (e := e+1) H (pp.seg hh rfl (ms_len _ _) rfl (ms_len _ _) im ?_)
        · intro i l x w
          left
          rcases p.rt i (len l) (by rw [mg_l (by omega)]; exact x) (by rw [dep_l l]; exact w) with rfl | ⟨rfl, t, a₁, a₂, a₃⟩
          · rfl
          · obtain ⟨t', ht, lt⟩ := T i l
            rw [ht] at a₃
            have : t = 0 := by
              rcases t with _ | t
              · rfl
              · exact (dt t (a₃.elim (fun h => by omega) fun h => by have := h.1; omega) a₂).elim
            subst this
            have a₁ : y = true := a₁
            rw [a₁]; rfl
      · have hh : LM (decide (m = .top)) d e (fl d (er P) ++ fl d (er Q) ++ []) (((e, l') :: fl (e+1) (er k')) ++ fl e (er r') ++ []) f := by simpa [er, fl] using h
        have pp : Mk m d e (fl d (er P) ++ fl d (er Q) ++ []) (((e, l') :: fl (e+1) (er k')) ++ fl e (er r') ++ []) (ms P ++ ms Q ++ []) ((y :: ms k') ++ ms r' ++ []) f := by simpa [er, fl, ms] using p
        have T : ∀ i, i < (fl d (er Q)).length → ∃ t, f ((fl d (er P)).length + i) = ((e, l') :: fl (e+1) (er k')).length + t ∧ t < (fl e (er r')).length := by
          intro i l
          have a := v i l
          rw [Nat.zero_add] at a
          have b := hh.bd ((fl d (er P)).length + i) (by simp; omega)
          refine ⟨f ((fl d (er P)).length + i) - ((e, l') :: fl (e+1) (er k')).length, ?_, ?_⟩ <;> simp at a b ⊢ <;> omega
        have im := fun i l => (T i l).elim fun t h => (⟨by omega, by omega⟩ : ((e, l') :: fl (e+1) (er k')).length ≤ f ((fl d (er P)).length + i) ∧ f ((fl d (er P)).length + i) < ((e, l') :: fl (e+1) (er k')).length + (fl e (er r')).length)
        refine inc_of_maps (d := d) (e := e) (LM.seg hh im ?_) (pp.seg hh lP (ms_len _ _) (by simp [ms_len _ (e+1)]) (ms_len _ _) im ?_)
        · intro i l x w
          obtain ⟨t, b, a⟩ := T i l
          have c := h.rt ((fl d (er P)).length + i) (by simp; omega) (by rw [MixedRows.lb_r]; exact x) (by rw [dep_r]; exact w)
          refine ⟨c.1, ?_⟩
          have c := c.2
          rw [b, fl_er, dep_r] at c
          rw [b, Nat.add_sub_cancel_left]; exact c
        · intro i l x w
          obtain ⟨t, b, a⟩ := T i l
          have c := p.rt ((fl d (er P)).length + i) (by simp; omega) (by rw [← lP, mg_r]; exact x) (by rw [dep_r]; exact w)
          refine c.imp id (And.imp id fun c => ?_)
          rw [b, Nat.add_sub_cancel_left]
          rw [b, fl_er, ms] at c
          exact bl_r' (by simp [ms_len _ (e+1)]) g₀ (hd_fl _ _) c
termination_by G => G

/-- **Maps of rows are maps of forests**, for forests with one root n. -/
theorem maps_iff {C C' : FF} : (∃ f, IsMapS (fs 0 (.cons .n false C .nil)) (fs 0 (.cons .n false C' .nil)) f) ↔ Inc .top (.cons .n false C .nil) (.cons .n false C' .nil) := by
  have L : ∀ C : FF, (fs 0 (.cons .n false C .nil)).length = (fl 0 (er (.cons .n false C .nil))).length := fun C => by rw [← pl_fs, pl_len]
  have R : ∀ {C : FF} {i : ℕ}, i < (fl 0 (er (.cons .n false C .nil))).length → dep (fl 0 (er (.cons .n false C .nil))) i = 0 → i = 0 := by
    intro C i l w
    rcases i with _ | i
    · rfl
    · have l : i < (fl 1 (er C)).length := by simpa [er, fl] using l
      have := ge_fl 1 (er C) i l
      rw [show fl 0 (er (.cons .n false C .nil)) = (0, .n) :: fl 1 (er C) by simp [er, fl]] at w
      have w : dep (fl 1 (er C)) i = 0 := w
      omega
  constructor
  · rintro ⟨f, ⟨h, p⟩⟩
    rw [pl_fs, pl_fs] at h
    refine inc_of_maps (d := 0) (e := 0) (f := f) ⟨h.bd, h.lt, h.lb, h.sec, fun i j l m u v w => ?_, fun i l u w => ?_⟩ ⟨fun i j l u v w => ?_, fun j l u w => ?_⟩
    · exact dep_of (step_fl _ _) (h.bd j m) (h.par i j l m u (par_of v w))
    · obtain rfl := R l w; cases u
    · obtain ⟨t, a, b, c, d⟩ := p i j (by rw [L]; exact l) (by rw [mk_fs]; exact u) (by rw [pl_fs]; exact par_of v w)
      rw [pl_fs] at c d
      rw [L] at a
      exact ⟨t, by rwa [mk_fs] at b, dep_of (step_fl _ _) a c, d⟩
    · obtain rfl := R l w; cases u
  · intro h
    obtain ⟨f, h, p⟩ := maps_of_inc h 0 0
    refine ⟨f, ⟨?_, ?_⟩⟩
    · rw [pl_fs, pl_fs]
      exact ⟨h.bd, h.lt, h.lb, h.sec, fun i j l m u v => par_of ((h.sec i j l m).mp v.1) (h.par i j l m u v.1 (dep_of (step_fl _ _) m v))⟩
    · intro i j l u v
      rw [pl_fs] at v ⊢
      rw [L] at l
      rw [mk_fs] at u
      have li := v.1.1.trans l
      obtain ⟨t, a, b, c⟩ := p.pr i j l u v.1 (dep_of (step_fl _ _) l v)
      refine ⟨t, by rw [L, ← ms_len]; exact mg_lt a, by rw [mk_fs]; exact a, par_of ?_ b, c⟩
      have s := (h.sec i j li l).mp v.1
      have o : f i < t := by
        by_contra q
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp q) with q | q
        · rcases c with rfl | c
          · have := s.1; omega
          · have := c.2 (f i) q s.1.le; omega
        · rw [q] at b; omega
      exact ⟨o, fun u a b => s.2 u a (b.trans (c.elim (fun h => h.le) fun h => h.1.le))⟩
#print axioms maps_iff
end LogicUnity.CrossRepo.MixedRecog

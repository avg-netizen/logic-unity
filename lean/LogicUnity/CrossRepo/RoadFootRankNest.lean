import LogicUnity.CrossRepo.RoadFoothillNest
import LogicUnity.CrossRepo.RoadFootTwoAll

/-!
# No bound, jumps at most 2: the rank is at most the size of a nested collapse

A general system, one row of letters, changed at the end only, as in `RoadFootReachMono`; no bound on the reach, kinds 0 and 1. F is the
system with one constructor of two arguments that compares the smaller argument first (`First.D`), and E₀ its nested collapse over two
points (`RoadFoothillNest`).

* `code`: every forest as a term of level 1. A point of kind 1 enters with the code of its contents, a point of kind 0 with the
  collapse ϑ of this code. `code_lt`: along each call the code falls, and so does its collapse.
* `rank_le`: the rank of a word is at most that of its value in E₀. `start_le`: the word 0 3 has at most the size of E₀.

No normal forms are used: the code keeps all parts, and the reach of a leaf of kind 1 is the condition on the points in ϑ.
-/

namespace LogicUnity.CrossRepo.RoadFootRankNest
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal LogicUnity.FoothillSystems
open RoadFootTwoAll (start start_step)

theorem kd_plug {b C X} : Kd b (plug C X) ↔ (∀ f ∈ C, Kd b f.1 ∧ f.2 ≤ b) ∧ Kd b X := by
  induction C generalizing X with
  | nil => simp [plug]
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    rw [plug, ih]; simp only [Kd, List.mem_cons, forall_eq_or_imp]; tauto
theorem kd_step {b w v} (h : Step (Max Set.univ) w v) (hw : Kd b w) : Kd b v := by
  cases h with
  | top => exact hw.1
  | zero P j B S k =>
    obtain ⟨h1, h2⟩ := kd_plug.1 hw
    refine kd_plug.2 ⟨fun f hf => h1 f (by simp [hf]), ?_⟩
    have := h1 (P, j) (by simp)
    induction k with
    | zero => exact ⟨this.1, this.2, h2.1⟩
    | succ k ih => exact ⟨ih, this.2, h2.1⟩
  | go A B S i k h =>
    obtain ⟨h1, h2⟩ := kd_plug.1 hw
    refine kd_plug.2 ⟨h1, ?_⟩
    induction k with
    | zero => exact h2.1
    | succ k ih => exact ⟨h2.1, by have := h2.2.1; omega, kd_plug.2 ⟨fun f hf => h1 f (by simp [hf]), ih⟩⟩

section code
variable {E₀ E₁ : Type} [LinearOrder E₀] [LinearOrder E₁] (N : Nested First.D (Fin 2) E₀ E₁)

theorem sm2 {x z : E₁} (h : x < z) : StrictMono (![x, z] : Fin 2 → E₁) := fun i j hij => by
  fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
/-- The constructor of level 1. -/
def c (x z : E₁) (h : x < z) : E₁ := N.C.th ⟨(), ![x, z], sm2 h⟩
theorem lt_c {x z : E₁} (h : x < z) : z < c N x z h := N.C.arg ⟨(), ![x, z], _⟩ (1 : Fin 2)
theorem c_lt {x z y w : E₁} (h : x < z) (g : y < w) (l : x < y ∨ x = y ∧ z < w) (hz : z < c N y w g) : c N x z h < c N y w g :=
  N.C.th_lt _ _ l fun i => by fin_cases i; exacts [h.trans hz, hz]
theorem par_c {x z : E₁} (h : x < z) {e} : N.C.Par e (c N x z h) ↔ N.C.Par e x ∨ N.C.Par e z := by
  constructor
  · intro k
    generalize q : c N x z h = b at k
    cases k with
    | pt => exact absurd q.symm N.C.at_ne
    | th p i k => cases N.C.th_inj q; fin_cases i; exacts [.inl k, .inr k]
  · rintro (k | k)
    · exact Col.Par.th (C := N.C) ⟨(), ![x, z], sm2 h⟩ (0 : Fin 2) k
    · exact Col.Par.th (C := N.C) ⟨(), ![x, z], sm2 h⟩ (1 : Fin 2) k
theorem par_at {x e} : N.C.Par e (N.C.at' x) ↔ e = x := by
  constructor
  · intro k
    generalize q : N.C.at' x = b at k
    cases k with
    | pt => exact (N.C.at_lt.injective q).symm
    | th p i k => exact absurd q N.C.at_ne
  · rintro rfl; exact .pt
/-- The least points. -/
def o (i : Fin 2) : E₁ := N.C.at' (N.pt i)
def base : E₁ := c N (o N 0) (o N 1) (N.C.at_lt (N.pt_lt (by decide)))

/-- Two different elements in order; for equal ones the least point before it. `x` is never the least point here. -/
def pr (x y : E₁) (h : o N 0 < x) : E₁ :=
  if l : x < y then c N x y l else if l' : y < x then c N y x l' else c N (o N 0) x h
theorem pr_gt {x y} (h : o N 0 < x) : x < pr N x y h ∧ y < pr N x y h := by
  unfold pr; split_ifs with l l'
  · exact ⟨l.trans (lt_c N l), lt_c N l⟩
  · exact ⟨lt_c N l', l'.trans (lt_c N l')⟩
  · obtain rfl := le_antisymm (not_lt.1 l') (not_lt.1 l); exact ⟨lt_c N h, lt_c N h⟩
/-- `x` and behind it a point with the entry `y`: it counts like x + ω^y, but keeps all parts. -/
def ad (x y : E₁) (h : o N 0 < x) : E₁ := c N y (pr N x y h) (pr_gt N h).2
theorem lt_ad {x y} (h : o N 0 < x) : x < ad N x y h := (pr_gt N h).1.trans (lt_c N _)
theorem ad_lt {x x' y y'} (h : o N 0 < x) (h' : o N 0 < x') (l : y < y') (k : x < ad N x' y' h') : ad N x y h < ad N x' y' h' := by
  have hy' : y' < ad N x' y' h' := (pr_gt N h').2.trans (lt_c N _)
  have hy : y < ad N x' y' h' := l.trans hy'
  refine c_lt N _ _ (.inl l) ?_
  change _ < ad N x' y' h'
  unfold pr; split_ifs with q q'
  · exact c_lt N _ _ (.inl (q.trans l)) hy
  · exact c_lt N _ _ (.inl l) k
  · exact c_lt N _ _ (.inl (h.trans_le ((not_lt.1 q').trans l.le |> fun a => a))) k
theorem par_ad {x y} (h : o N 0 < x) {e} : (N.C.Par e (ad N x y h) → N.C.Par e x ∨ N.C.Par e y ∨ e = N.pt 0) ∧ (N.C.Par e x ∨ N.C.Par e y → N.C.Par e (ad N x y h)) := by
  unfold ad
  rw [par_c]
  unfold pr; split_ifs with q q'
  · rw [par_c]; tauto
  · rw [par_c]; tauto
  · obtain rfl := le_antisymm (not_lt.1 q') (not_lt.1 q)
    rw [par_c, o, par_at]; tauto

/-- The code, with the fact that it is no point. -/
def cod : F → {q : E₁ // ∀ e, N.C.at' e < q}
  | nil => ⟨base N, fun _ => N.C.at_th _ _⟩
  | pt P k X => ⟨ad N (cod P).1 (if k = 0 then N.C.at' (N.th (cod X).1) else (cod X).1) ((cod P).2 _), fun _ => N.C.at_th _ _⟩
def code (X : F) : E₁ := (cod N X).1
def ent (k : ℕ) (X : F) : E₁ := if k = 0 then N.C.at' (N.th (code N X)) else code N X
theorem at_code (e X) : N.C.at' e < code N X := (cod N X).2 e
theorem code_pt (P k X) : code N (pt P k X) = ad N (code N P) (ent N k X) (at_code N _ _) := rfl
theorem par_pt {P k X e} : (N.C.Par e (code N (pt P k X)) → N.C.Par e (code N P) ∨ N.C.Par e (ent N k X) ∨ e = N.pt 0) ∧
    (N.C.Par e (code N P) ∨ N.C.Par e (ent N k X) → N.C.Par e (code N (pt P k X))) := by rw [code_pt]; exact par_ad N _
theorem lt_pt (P k X) : code N P < code N (pt P k X) := by rw [code_pt]; exact lt_ad N _
theorem pt_mono {S P k k' X X'} (h : ent N k X < ent N k' X') (l : code N S < code N (pt P k' X')) : code N (pt S k X) < code N (pt P k' X') := by
  rw [code_pt, code_pt] at *; exact ad_lt N _ _ h l

/-- `X'` lies below `X`, and so do the points that occur. -/
def Lo (X' X : F) : Prop := code N X' < code N X ∧ ∀ e, N.C.Par e (code N X') → (∃ e', N.C.Par e' (code N X) ∧ e ≤ e') ∨ e = N.pt 0
/-- `X'` lies below `X`, and all points that occur lie below `z`. -/
def Un (z : E₀) (X' X : F) : Prop := code N X' < code N X ∧ ∀ e, N.C.Par e (code N X') → e < z
variable {N}
theorem Lo.un {X' X} (h : Lo N X' X) : Un N (N.th (code N X)) X' X := ⟨h.1, fun e he => by
  rcases h.2 e he with ⟨e', h1, h2⟩ | rfl
  · exact h2.trans_lt (N.arg _ _ h1)
  · exact N.pt_th _ _⟩
/-- **The collapse falls, too.** -/
theorem Un.th {X' X} (h : Un N (N.th (code N X)) X' X) : N.th (code N X') < N.th (code N X) := N.th_lt _ _ h.1 h.2
theorem Un.zero {X' X} (h : Un N (N.th (code N X)) X' X) (P) : Lo N (pt P 0 X') (pt P 0 X) := by
  have l : ent N 0 X' < ent N 0 X := N.C.at_lt h.th
  refine ⟨pt_mono N l (lt_pt N _ _ _), fun e he => ?_⟩
  rcases (par_pt N).1 he with he | he | he
  · exact .inl ⟨e, (par_pt N).2 (.inl he), le_rfl⟩
  · obtain rfl := (par_at N).1 he
    exact .inl ⟨_, (par_pt N).2 (.inr ((par_at N).2 rfl)), h.th.le⟩
  · exact .inr he
theorem Lo.pt {X' X} (h : Lo N X' X) (P k) : Lo N (pt P k X') (pt P k X) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h.un.zero P
  have en : ∀ Y, ent N k Y = code N Y := fun Y => if_neg hk.ne'
  refine ⟨pt_mono N (by rw [en, en]; exact h.1) (lt_pt N _ _ _), fun e he => ?_⟩
  rcases (par_pt N).1 he with he | he | he
  · exact .inl ⟨e, (par_pt N).2 (.inl he), le_rfl⟩
  · rw [en] at he
    refine (h.2 e he).imp_left fun ⟨e', h1, h2⟩ => ⟨e', (par_pt N).2 (.inr (by rw [en]; exact h1)), h2⟩
  · exact .inr he
theorem Lo.plug {X' X} (h : Lo N X' X) (C) : Lo N (plug C X') (plug C X) := by
  induction C generalizing X X' with
  | nil => exact h
  | cons f C ih => exact ih (h.pt f.1 f.2)
theorem Un.plug {z A} (hA : ∀ f ∈ A, 1 ≤ f.2) : ∀ {X' X}, (∀ f ∈ A, ∀ e, N.C.Par e (code N f.1) → e < z) → N.pt 0 < z → Un N z X' X → Un N z (plug A X') (plug A X) := by
  induction A with
  | nil => exact fun _ _ h => h
  | cons f A ih =>
    intro X' X hz h0 h
    have en : ∀ Y, ent N f.2 Y = code N Y := fun Y => if_neg (by have := hA f (by simp); omega)
    refine ih (fun g hg => hA g (by simp [hg])) (fun g hg => hz g (by simp [hg])) h0 ⟨pt_mono N (by rw [en, en]; exact h.1) (lt_pt N _ _ _), fun e he => ?_⟩
    rcases (par_pt N).1 he with he | he | he
    · exact hz f (by simp) e he
    · rw [en] at he; exact h.2 e he
    · exact he ▸ h0
/-- What occurs before a place occurs in the whole, over points of kind ≥ 1. -/
theorem par_plug {A} (hA : ∀ f ∈ A, 1 ≤ f.2) : ∀ {X e}, (N.C.Par e (code N X) ∨ ∃ f ∈ A, N.C.Par e (code N f.1)) → N.C.Par e (code N (plug A X)) := by
  induction A with
  | nil => intro X e h; exact h.resolve_right (by simp)
  | cons f A ih =>
    intro X e h
    have en : ∀ Y, ent N f.2 Y = code N Y := fun Y => if_neg (by have := hA f (by simp); omega)
    refine ih (fun g hg => hA g (by simp [hg])) ?_
    rcases h with h | ⟨g, hg, h⟩
    · exact .inl ((par_pt N).2 (.inr (by rw [en]; exact h)))
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl ((par_pt N).2 (.inl h))
      · exact .inr ⟨g, hg, h⟩
theorem lo_leaf (S k) : Lo N S (F.pt S k nil) := ⟨lt_pt N _ _ _, fun e he => .inl ⟨e, (par_pt N).2 (.inl he), le_rfl⟩⟩
theorem lo_rep (P j S k) : Lo N (rep P j S k) (F.pt P j (F.pt S 0 nil)) := by
  have h := (lo_leaf (N := N) S 0).pt P j
  have hl : ent N j S < ent N j (F.pt S 0 nil) := by
    unfold ent; split_ifs
    · exact N.C.at_lt (lo_leaf S 0).un.th
    · exact lt_pt N _ _ _
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ⟨pt_mono N hl ih.1, fun e he => ?_⟩
    rcases (par_pt N).1 he with he | he | he
    · exact ih.2 e he
    · exact h.2 e ((par_pt N).2 (.inr he))
    · exact .inr he
/-- **Along each call the code falls**, and all points in it are bounded by such as occurred before, or, if the call reaches the bottom, by the collapse. -/
theorem code_lt {w v} (h : Step (Max Set.univ) w v) (hw : Kd 1 w) : Un N (N.th (code N w)) v w := by
  cases h with
  | top => exact (lo_leaf v 0).un
  | zero P j B S k => exact ((lo_rep P j S k).plug B).un
  | go A B S i k h =>
    obtain ⟨hA, hB⟩ := h.2 trivial
    have hA : ∀ f ∈ A, 1 ≤ f.2 := fun f hf => by have := hA f hf; omega
    have i0 : i = 0 := by have := (kd_plug.1 hw).2.2.1; omega
    subst i0
    set Y := plug A (F.pt S 1 nil) with hY
    have pS : ∀ e, N.C.Par e (code N S) → e < N.th (code N Y) := fun e he => N.arg _ _ (par_plug hA (.inl ((par_pt N).2 (.inl he))))
    have pA : ∀ f ∈ A, ∀ e, N.C.Par e (code N f.1) → e < N.th (code N Y) := fun f hf e he => N.arg _ _ (par_plug hA (.inr ⟨f, hf, he⟩))
    have key : ∀ k, Un N (N.th (code N Y)) (it S 0 A k) (F.pt S 1 nil) := fun k => by
      induction k with
      | zero => exact ⟨lt_pt N _ _ _, pS⟩
      | succ k ih =>
        have u := (Un.plug hA pA (N.pt_th _ _) ih).th
        refine ⟨pt_mono N (by rw [ent, if_pos rfl, ent, if_neg one_ne_zero]; exact at_code N _ _) (lt_pt N _ _ _), fun e he => ?_⟩
        rcases (par_pt N).1 he with he | he | he
        · exact pS e he
        · obtain rfl := (par_at N).1 he; exact u
        · exact he ▸ N.pt_th _ _
    have u := Un.plug hA pA (N.pt_th _ _) (key k)
    rw [plug_app, plug_app]
    cases B with
    | nil => exact u
    | cons f B =>
      obtain ⟨P, j⟩ := f
      obtain rfl : j = 0 := by have := hB (P, j) B rfl; simp only at this; omega
      exact ((u.zero P).plug B).un

/-- **The rank of a word is at most that of its value.** -/
theorem rank_le [WellFoundedLT E₀] {w} (a : Acc (Dn (Max Set.univ)) w) (hw : Kd 1 w) : a.rank ≤ typein (α := E₀) (· < ·) (N.th (code N w)) := by
  induction a with
  | intro w a ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ((ih v s (kd_step s hw)).trans_lt ?_)
    exact (typein_lt_typein _).2 (code_lt s hw).th
end code

theorem first_wf : ∀ (Y : Type) [LinearOrder Y] [WellFoundedLT Y], First.D.Wf Y := (wf_iff_mono First.D).2 First.mono
/-- F, nested twice. -/
abbrev FF := nest First.D first_wf

/-- **No bound: the word 0 3 has at most the size of F nested twice**, over two points. -/
theorem start_le {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col FF (Fin 2) E) : (ends (start 1)).rank ≤ typeLT E := by
  obtain ⟨E₁, _, _, ⟨N⟩⟩ := K.two
  rw [Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨v, s⟩ => ?_
  obtain ⟨k, rfl⟩ := start_step s rfl
  have hk : ∀ k, Kd 1 (it nil 1 [] k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨trivial, le_rfl, ih⟩
  exact Order.succ_le_of_lt ((rank_le (N := N) (w := pt nil 0 (it nil 1 [] k)) _ ⟨trivial, by omega, hk k⟩).trans_lt (typein_lt_type _ _))
/-- Such collapses exist, and all have the same size. -/
theorem ex_size : ∃ (E : Type) (_ : LinearOrder E) (_ : WellFoundedLT E), Nonempty (Col FF (Fin 2) E) ∧ (ends (start 1)).rank ≤ typeLT E := by
  obtain ⟨E, _, ⟨K⟩⟩ := exists_col FF (nest_wf First.D first_wf) (Fin 2)
  haveI := K.wf (nest_wf First.D first_wf)
  exact ⟨E, inferInstance, inferInstance, ⟨K⟩, start_le K⟩
end LogicUnity.CrossRepo.RoadFootRankNest

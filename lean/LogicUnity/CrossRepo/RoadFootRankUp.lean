import LogicUnity.CrossRepo.RoadFoothillIter

/-!
# No bound: the word 0 (n + 2) has at most the size of F nested n times more

The map of `RoadFootRankNest` for all kinds. A collapse of `Fn m` has m + 1 levels; all of them are seen from the top level T (`Fl`): `d k q` is
the collapse of q down to level k, `P j e q` says that e occurs in q as a point of level j. A point of kind k enters with the code of its
contents, collapsed down to level k. `code_lt`: along each call the code, collapsed to the bottom, falls. `start_le`: the bound.
-/

namespace LogicUnity.CrossRepo.RoadFootRankUp
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal LogicUnity.FoothillSystems
open RoadFootTwoAll (start start_step)
open RoadFootRankNest (kd_plug kd_step)

/-- All levels, seen from the top. -/
structure Fl {m : ℕ} {X E : Type} [LinearOrder X] [LinearOrder E] (K : Col (Fn m).D X E) (T : Type) [LinearOrder T] where
  c : ∀ x z : T, x < z → T
  lt_c : ∀ {x z} (h : x < z), z < c x z h
  c_lt : ∀ {x z y w} (h : x < z) (g : y < w), (x < y ∨ x = y ∧ z < w) → z < c y w g → c x z h < c y w g
  D : T → E
  em : E → T
  em_lt : StrictMono em
  ι : X → T
  ι_lt : StrictMono ι
  d : ℕ → T → T
  P : ℕ → T → T → Prop
  d0 : ∀ q, d 0 q = em (D q)
  dm : ∀ q, d m q = q
  A1 : ∀ {j e q}, j < m → P j e q → e < d j q
  A2 : ∀ {k q q'}, k ≤ m → q < q' → (∀ j, k ≤ j → j < m → ∀ e, P j e q → e < d j q') → d k q < d k q'
  A3 : ∀ {j k q x z} (h : x < z), j < k → k ≤ m → d j q < d k (c x z h)
  A4 : ∀ {j k e q}, k ≤ j → j < m → (P j e (d k q) ↔ e = d k q)
  A4' : ∀ {j k e q}, j < k → k ≤ m → (P j e (d k q) ↔ P j e q)
  A5 : ∀ {j e x z} (h : x < z), j < m → (P j e (c x z h) ↔ P j e x ∨ P j e z)
  B1 : ∀ {y x z} (h : x < z), K.Par y (D (c x z h)) ↔ K.Par y (D x) ∨ K.Par y (D z)
  B2 : ∀ {k y q}, k ≤ m → (K.Par y (D (d k q)) ↔ K.Par y (D q))
  B3 : ∀ {y x}, K.Par y (D (ι x)) ↔ y = x
  B4 : ∀ {k y x z} (h : x < z), k ≤ m → ι y < d k (c x z h)
  B5 : ∀ {j e x}, j < m → (P j e (ι x) ↔ e = ι x)

theorem ex_fl : ∀ (m : ℕ) (X E : Type) [LinearOrder X] [LinearOrder E] [WellFoundedLT E] (K : Col (Fn m).D X E),
    ∃ (T : Type) (_ : LinearOrder T), Nonempty (Fl K T) := by
  intro m
  induction m with
  | zero =>
    intro X E _ _ _ K
    change Col First.D X E at K
    have sm2 : ∀ {x z : E}, x < z → StrictMono (![x, z] : Fin 2 → E) := fun h i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
    refine ⟨E, inferInstance, ⟨{
      c := fun x z h => K.th ⟨(), ![x, z], sm2 h⟩
      lt_c := fun {x z} h => K.arg ⟨(), ![x, z], sm2 h⟩ (1 : Fin 2)
      c_lt := fun {x z y w} h g l hz => K.th_lt _ _ l fun i => by fin_cases i; exacts [h.trans hz, hz]
      D := id, em := id, em_lt := strictMono_id, ι := K.at', ι_lt := K.at_lt, d := fun _ => id, P := fun _ _ _ => False
      d0 := fun _ => rfl, dm := fun _ => rfl
      A1 := fun h => absurd h (Nat.not_lt_zero _)
      A2 := fun _ h _ => h
      A3 := fun _ h h' => absurd h (by omega)
      A4 := fun _ h => absurd h (Nat.not_lt_zero _)
      A4' := fun h h' => absurd h (by omega)
      A5 := fun _ h => absurd h (Nat.not_lt_zero _)
      B1 := fun {y x z} h => ?_
      B2 := fun _ => Iff.rfl
      B3 := K.par_at
      B4 := fun _ _ => K.at_th _ _
      B5 := fun h => absurd h (Nat.not_lt_zero _) }⟩⟩
    refine (K.par_th (p := ⟨(), ![x, z], sm2 h⟩)).trans ⟨?_, ?_⟩
    · rintro ⟨i, h⟩; fin_cases i; exacts [.inl h, .inr h]
    · rintro (h | h); exacts [⟨(0 : Fin 2), h⟩, ⟨(1 : Fin 2), h⟩]
  | succ m ih =>
    intro X E _ _ _ K
    obtain ⟨E', _, _, ⟨N⟩⟩ := ex_lev (G := Fn m) K
    obtain ⟨T, _, ⟨F⟩⟩ := ih E E' N.C
    refine ⟨T, inferInstance, ⟨{
      c := F.c, lt_c := F.lt_c, c_lt := F.c_lt
      D := fun q => N.th (F.D q), em := F.ι, em_lt := F.ι_lt, ι := fun x => F.ι (K.at' x), ι_lt := F.ι_lt.comp K.at_lt
      d := fun k => match k with | 0 => fun q => F.ι (N.th (F.D q)) | k + 1 => F.d k
      P := fun j => match j with | 0 => fun e q => ∃ e0, e = F.ι e0 ∧ N.C.Par e0 (F.D q) | j + 1 => F.P j
      d0 := fun _ => rfl, dm := F.dm
      A1 := fun {j e q} h h' => ?_
      A2 := fun {k q q'} h l h' => ?_
      A3 := fun {j k q x z} h l l' => ?_
      A4 := fun {j k e q} l l' => ?_
      A4' := fun {j k e q} l l' => ?_
      A5 := fun {j e x z} h l => ?_
      B1 := fun {y x z} h => ?_
      B2 := fun {k y q} h => ?_
      B3 := fun {y x} => ?_
      B4 := fun {k y x z} h l => ?_
      B5 := fun {j e x} l => ?_ }⟩⟩
    · cases j with
      | zero => obtain ⟨e0, rfl, h⟩ := h'; exact F.ι_lt (N.arg _ _ h)
      | succ j => exact F.A1 (Nat.lt_of_succ_lt_succ h) h'
    · cases k with
      | zero =>
        refine F.ι_lt (N.th_lt _ _ ?_ fun e he => F.ι_lt.lt_iff_lt.1 (h' 0 le_rfl (Nat.succ_pos m) _ ⟨e, rfl, he⟩))
        have := F.A2 (Nat.zero_le m) l fun j _ hj e he => h' (j + 1) (Nat.zero_le _) (Nat.succ_lt_succ hj) e he
        rw [F.d0, F.d0] at this; exact F.em_lt.lt_iff_lt.1 this
      | succ k => exact F.A2 (Nat.le_of_succ_le_succ h) l fun j hj hj' e he => h' (j + 1) (Nat.succ_le_succ hj) (Nat.succ_lt_succ hj') e he
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      cases j with
      | zero => exact F.B4 h (Nat.le_of_succ_le_succ l')
      | succ j => exact F.A3 h (Nat.lt_of_succ_lt_succ l) (Nat.le_of_succ_le_succ l')
    · cases k with
      | zero =>
        cases j with
        | zero =>
          constructor
          · rintro ⟨e0, rfl, h⟩; rw [F.B3.1 h]
          · rintro rfl; exact ⟨_, rfl, F.B3.2 rfl⟩
        | succ j => exact F.B5 (Nat.lt_of_succ_lt_succ l')
      | succ k =>
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact F.A4 (Nat.le_of_succ_le_succ l) (Nat.lt_of_succ_lt_succ l')
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      cases j with
      | zero => exact exists_congr fun e0 => and_congr_right fun _ => F.B2 (Nat.le_of_succ_le_succ l')
      | succ j => exact F.A4' (Nat.lt_of_succ_lt_succ l) (Nat.le_of_succ_le_succ l')
    · cases j with
      | zero =>
        constructor
        · rintro ⟨e0, h1, h2⟩; exact ((F.B1 h).1 h2).imp (fun h => ⟨e0, h1, h⟩) fun h => ⟨e0, h1, h⟩
        · rintro (⟨e0, h1, h2⟩ | ⟨e0, h1, h2⟩); exacts [⟨e0, h1, (F.B1 h).2 (.inl h2)⟩, ⟨e0, h1, (F.B1 h).2 (.inr h2)⟩]
      | succ j => exact F.A5 h (Nat.lt_of_succ_lt_succ l)
    · refine (N.par _ _).trans (Iff.trans ?_ (or_congr (N.par _ _) (N.par _ _)).symm)
      constructor
      · rintro ⟨e, h1, h2⟩; exact ((F.B1 h).1 h1).imp (fun h => ⟨e, h, h2⟩) fun h => ⟨e, h, h2⟩
      · rintro (⟨e, h1, h2⟩ | ⟨e, h1, h2⟩); exacts [⟨e, (F.B1 h).2 (.inl h1), h2⟩, ⟨e, (F.B1 h).2 (.inr h1), h2⟩]
    · cases k with
      | zero =>
        refine (N.par _ _).trans ⟨fun ⟨e, h1, h2⟩ => ?_, fun h => ⟨_, F.B3.2 rfl, h⟩⟩
        rw [F.B3.1 h1] at h2; exact h2
      | succ k => exact (N.par _ _).trans ((exists_congr fun e => and_congr_left fun _ => F.B2 (Nat.le_of_succ_le_succ h)).trans (N.par _ _).symm)
    · refine (N.par _ _).trans ⟨fun ⟨e, h1, h2⟩ => ?_, fun h => ⟨_, F.B3.2 rfl, K.par_at.2 h⟩⟩
      rw [F.B3.1 h1] at h2; exact K.par_at.1 h2
    · cases k with
      | zero => exact F.ι_lt (N.pt_th _ _)
      | succ k => exact F.B4 h (Nat.le_of_succ_le_succ l)
    · cases j with
      | zero =>
        constructor
        · rintro ⟨e0, rfl, h⟩; rw [F.B3.1 h]
        · rintro rfl; exact ⟨_, rfl, F.B3.2 rfl⟩
      | succ j => exact F.B5 (Nat.lt_of_succ_lt_succ l)

section code
variable {m : ℕ} {E T : Type} [LinearOrder E] [LinearOrder T] {K : Col (Fn m).D (Fin 2) E} (N : Fl K T)
def o : T := N.ι 0
theorem o_c {y x z} (h : x < z) : N.ι y < N.c x z h := by have := N.B4 (y := y) h le_rfl; rwa [N.dm] at this
/-- Two different elements in order; for equal ones the least point before it. -/
def pr (x y : T) (h : o N < x) : T := if l : x < y then N.c x y l else if l' : y < x then N.c y x l' else N.c (o N) x h
theorem pr_gt {x y} (h : o N < x) : x < pr N x y h ∧ y < pr N x y h := by
  unfold pr; split_ifs with l l'
  · exact ⟨l.trans (N.lt_c l), N.lt_c l⟩
  · exact ⟨N.lt_c l', l'.trans (N.lt_c l')⟩
  · obtain rfl := le_antisymm (not_lt.1 l') (not_lt.1 l); exact ⟨N.lt_c h, N.lt_c h⟩
/-- `x` and behind it a point with the entry `y`: it counts like x + ω^y, but keeps all parts. -/
def ad (x y : T) (h : o N < x) : T := N.c y (pr N x y h) (pr_gt N h).2
theorem lt_ad {x y} (h : o N < x) : x < ad N x y h := (pr_gt N h).1.trans (N.lt_c _)
theorem ad_lt {x x' y y'} (h : o N < x) (h' : o N < x') (l : y < y') (k : x < ad N x' y' h') : ad N x y h < ad N x' y' h' := by
  have hy' : y' < ad N x' y' h' := (pr_gt N h').2.trans (N.lt_c _)
  have hy : y < ad N x' y' h' := l.trans hy'
  refine N.c_lt _ _ (.inl l) ?_
  change _ < ad N x' y' h'
  unfold pr; split_ifs with q q'
  · exact N.c_lt _ _ (.inl (q.trans l)) hy
  · exact N.c_lt _ _ (.inl l) k
  · exact N.c_lt _ _ (.inl (h.trans_le ((not_lt.1 q').trans l.le))) k
theorem par_ad {x y j e} (h : o N < x) (hj : j < m) : (N.P j e (ad N x y h) → N.P j e x ∨ N.P j e y ∨ e = o N) ∧ (N.P j e x ∨ N.P j e y → N.P j e (ad N x y h)) := by
  unfold ad
  rw [N.A5 _ hj]
  unfold pr; split_ifs with q q'
  · rw [N.A5 _ hj]; tauto
  · rw [N.A5 _ hj]; tauto
  · obtain rfl := le_antisymm (not_lt.1 q') (not_lt.1 q)
    rw [N.A5 _ hj, o, N.B5 hj]; tauto

/-- The code, with the fact that it is no point. -/
def cod : F → {q : T // ∃ x z h, q = N.c x z h}
  | nil => ⟨N.c (N.ι 0) (N.ι 1) (N.ι_lt (by decide)), _, _, _, rfl⟩
  | pt P k X => ⟨ad N (cod P).1 (N.d k (cod X).1) (by obtain ⟨x, z, h, e⟩ := (cod P).2; rw [e]; exact o_c N h), _, _, _, rfl⟩
def code (X : F) : T := (cod N X).1
theorem o_code (X) : o N < code N X := by obtain ⟨x, z, h, e⟩ := (cod N X).2; rw [code, e]; exact o_c N h
theorem o_d {k} (hk : k ≤ m) (X) : o N < N.d k (code N X) := by obtain ⟨x, z, h, e⟩ := (cod N X).2; rw [code, e]; exact N.B4 h hk
theorem d_d {j k q} (hj : j < k) (hk : k ≤ m) (X) : N.d j q < N.d k (code N X) := by obtain ⟨x, z, h, e⟩ := (cod N X).2; rw [code, e]; exact N.A3 h hj hk
theorem code_pt (P k X) : code N (pt P k X) = ad N (code N P) (N.d k (code N X)) (o_code N _) := rfl
theorem par_pt {P k X j e} (hj : j < m) : (N.P j e (code N (pt P k X)) → N.P j e (code N P) ∨ N.P j e (N.d k (code N X)) ∨ e = o N) ∧
    (N.P j e (code N P) ∨ N.P j e (N.d k (code N X)) → N.P j e (code N (pt P k X))) := by rw [code_pt]; exact par_ad N _ hj
theorem lt_pt (P k X) : code N P < code N (pt P k X) := by rw [code_pt]; exact lt_ad N _
theorem pt_mono {S P k k' X X'} (h : N.d k (code N X) < N.d k' (code N X')) (l : code N S < code N (pt P k' X')) : code N (pt S k X) < code N (pt P k' X') := by
  rw [code_pt, code_pt] at *; exact ad_lt N _ _ h l

/-- `X'` lies below `X`, and so do the points that occur, but for those in `Q`. -/
def Rl (Q : ℕ → T → Prop) (X' X : F) : Prop :=
  code N X' < code N X ∧ ∀ j < m, ∀ e, N.P j e (code N X') → (∃ e', N.P j e' (code N X) ∧ e ≤ e') ∨ Q j e ∨ e = o N
variable {N}
theorem Rl.mono {Q Q' : ℕ → T → Prop} {X' X} (h : Rl N Q X' X) (hQ : ∀ j < m, ∀ e, Q j e → (∃ e', N.P j e' (code N X) ∧ e ≤ e') ∨ Q' j e) : Rl N Q' X' X :=
  ⟨h.1, fun j hj e he => by
    rcases h.2 j hj e he with h | h | h
    · exact .inl h
    · exact (hQ j hj e h).imp_right .inl
    · exact .inr (.inr h)⟩
/-- **The collapse falls, too.** -/
theorem Rl.fall {Q : ℕ → T → Prop} {X' X k} (h : Rl N Q X' X) (hk : k ≤ m) (hQ : ∀ j, k ≤ j → j < m → ∀ e, Q j e → e < N.d j (code N X)) :
    N.d k (code N X') < N.d k (code N X) := N.A2 hk h.1 fun j hj hj' e he => by
  rcases h.2 j hj' e he with ⟨e', h1, h2⟩ | h | rfl
  · exact h2.trans_lt (N.A1 hj' h1)
  · exact hQ j hj hj' e h
  · exact o_d N hj'.le _
theorem Rl.pt {Q : ℕ → T → Prop} {X' X k} (h : Rl N Q X' X) (hk : k ≤ m) (hQ : ∀ j, k ≤ j → j < m → ∀ e, Q j e → e < N.d j (code N X)) (P) :
    Rl N (fun j e => j < k ∧ Q j e) (pt P k X') (pt P k X) := by
  have f := h.fall hk hQ
  refine ⟨pt_mono N f (lt_pt N _ _ _), fun j hj e he => ?_⟩
  rcases (par_pt N hj).1 he with he | he | he
  · exact .inl ⟨e, (par_pt N hj).2 (.inl he), le_rfl⟩
  · rcases le_or_gt k j with q | q
    · rw [(N.A4 q hj).1 he]
      exact .inl ⟨_, (par_pt N hj).2 (.inr ((N.A4 q hj).2 rfl)), f.le⟩
    · rw [N.A4' q hk] at he
      rcases h.2 j hj e he with ⟨e', h1, h2⟩ | h | h
      · exact .inl ⟨e', (par_pt N hj).2 (.inr ((N.A4' q hk).2 h1)), h2⟩
      · exact .inr (.inl ⟨q, h⟩)
      · exact .inr (.inr h)
  · exact .inr (.inr he)
abbrev Lo (X' X : F) : Prop := Rl N (fun _ _ => False) X' X
theorem Rl.weak {X' X Q} (h : Lo (N := N) X' X) : Rl N Q X' X := h.mono fun _ _ _ h => h.elim
theorem lo_plug {C} (hC : ∀ f ∈ C, f.2 ≤ m) : ∀ {X' X}, Lo (N := N) X' X → Lo (N := N) (plug C X') (plug C X) := by
  induction C with
  | nil => exact fun h => h
  | cons f C ih => exact fun h => ih (fun g hg => hC g (by simp [hg])) ((h.pt (hC f (by simp)) (fun _ _ _ _ h => h.elim) f.1).mono fun _ _ _ h => h.2.elim)
theorem lo_leaf (S k) : Lo (N := N) S (F.pt S k nil) := ⟨lt_pt N _ _ _, fun j hj e he => .inl ⟨e, (par_pt N hj).2 (.inl he), le_rfl⟩⟩
theorem lo_rep (P j S k) (hj : j ≤ m) : Lo (N := N) (rep P j S k) (F.pt P j (F.pt S 0 nil)) := by
  have h : Lo (N := N) (F.pt P j S) (F.pt P j (F.pt S 0 nil)) := lo_plug (C := [(P, j)]) (by simpa using hj) (lo_leaf S 0)
  have hl := (lo_leaf (N := N) S 0).fall hj fun _ _ _ _ h => h.elim
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ⟨pt_mono N hl ih.1, fun i hi e he => ?_⟩
    rcases (par_pt N hi).1 he with he | he | he
    · exact ih.2 i hi e he
    · exact h.2 i hi e ((par_pt N hi).2 (.inr he))
    · exact .inr (.inr he)
/-- **Along each call the code falls**, collapsed to the bottom. -/
theorem code_lt {w v} (h : Step (Max Set.univ) w v) (hw : Kd m w) : N.d 0 (code N v) < N.d 0 (code N w) := by
  cases h with
  | top => exact (lo_leaf v 0).fall (Nat.zero_le _) fun _ _ _ _ h => h.elim
  | zero P j B S k =>
    have h1 := (kd_plug.1 hw).1
    exact (lo_plug (fun f hf => (h1 f (by simp [hf])).2) (lo_rep P j S k (h1 (P, j) (by simp)).2)).fall (Nat.zero_le _) fun _ _ _ _ h => h.elim
  | go A B S i k h =>
    obtain ⟨hA, hB⟩ := h.2 trivial
    obtain ⟨k1, _, k2, _⟩ := kd_plug.1 hw
    have kA : ∀ f ∈ A, f.2 ≤ m := fun f hf => (k1 f (by simp [hf])).2
    have kB : ∀ f ∈ B, f.2 ≤ m := fun f hf => (k1 f (by simp [hf])).2
    set Y := plug A (F.pt S (i + 1) nil) with hY
    let Q : ℕ → T → Prop := fun j e => (j < i ∧ ∃ e', N.P j e' (code N Y) ∧ e ≤ e') ∨ i ≤ j ∧ e < N.d i (code N Y) ∧ ∀ j', i < j' → j' ≤ m → ∀ W, e < N.d j' (code N W)
    let Q' : ℕ → T → Prop := fun j e => i ≤ j ∧ e < N.d i (code N Y) ∧ ∀ j', i < j' → j' ≤ m → ∀ W, e < N.d j' (code N W)
    have up : ∀ A : Ctx, (∀ f ∈ A, i + 1 ≤ f.2) → (∀ f ∈ A, f.2 ≤ m) → ∀ X' X, Rl N Q X' X → Rl N Q (plug A X') (plug A X) := fun A => by
      induction A with
      | nil => exact fun _ _ _ _ h => h
      | cons f A ih =>
        intro h1 h2 X' X h
        refine ih (fun g hg => h1 g (by simp [hg])) (fun g hg => h2 g (by simp [hg])) _ _ ((h.pt (h2 f (by simp)) (fun j hj hj' e he => ?_) f.1).mono fun _ _ _ h => .inr h.2)
        have := h1 f (by simp)
        rcases he with ⟨h, _⟩ | ⟨_, _, h⟩
        · omega
        · exact h j (by omega) hj'.le _
    have un : ∀ j < m, ∀ e, Q' j e → e < N.d j (code N Y) := fun j hj e he => by
      rcases he.1.eq_or_lt with rfl | h
      · exact he.2.1
      · exact he.2.2 j h hj.le _
    have fin : ∀ {Z}, Rl N Q Z Y → Rl N Q' Z Y := fun h => h.mono fun j hj e he => by
      rcases he with h | h
      · exact .inl h.2
      · exact .inr h
    have key : ∀ k, Rl N Q (it S i A k) (F.pt S (i + 1) nil) := fun k => by
      induction k with
      | zero => exact (lo_leaf S (i + 1)).weak
      | succ k ih =>
        have r := up A hA kA _ _ ih
        have u : N.d i (code N (plug A (it S i A k))) < N.d i (code N Y) := (fin r).fall (by omega) fun j _ hj => un j hj
        refine ⟨pt_mono N (d_d N (Nat.lt_succ_self i) k2 _) (lt_pt N _ _ _), fun j hj e he => ?_⟩
        rcases (par_pt N hj).1 he with he | he | he
        · exact .inl ⟨e, (par_pt N hj).2 (.inl he), le_rfl⟩
        · rcases le_or_gt i j with q | q
          · rw [(N.A4 q hj).1 he]; exact .inr (.inl (.inr ⟨q, u, fun j' h h' W => d_d N h h' W⟩))
          · rw [N.A4' q (by omega)] at he
            rcases r.2 j hj e he with h | h | h
            · exact .inr (.inl (.inl ⟨q, h⟩))
            · exact .inr (.inl h)
            · exact .inr (.inr h)
        · exact .inr (.inr he)
    have u := fin (up A hA kA _ _ (key k))
    rw [plug_app, plug_app]
    cases B with
    | nil => exact u.fall (Nat.zero_le _) fun j _ hj => un j hj
    | cons f B =>
      have hf : f.2 < i + 1 := hB f B rfl
      have := (u.pt (kB f (by simp)) (fun j _ hj => un j hj) f.1).mono (Q' := fun _ _ => False) fun j _ e h => by have := h.2.1; omega
      exact (lo_plug (C := B) (fun g hg => kB g (by simp [hg])) this).fall (Nat.zero_le _) fun _ _ _ _ h => h.elim

/-- **The rank of a word is at most that of its value.** -/
theorem rank_le [WellFoundedLT E] {w} (a : Acc (Dn (Max Set.univ)) w) (hw : Kd m w) : a.rank ≤ typein (α := E) (· < ·) (N.D (code N w)) := by
  induction a with
  | intro w a ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ((ih v s (kd_step s hw)).trans_lt ?_)
    have := code_lt (N := N) s hw
    rw [N.d0, N.d0] at this
    exact (typein_lt_typein _).2 (N.em_lt.lt_iff_lt.1 this)
end code

/-- **No bound: the word 0 (n + 2) has at most the size of F nested n times more**, over two points. -/
theorem start_le {n : ℕ} {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn n).D (Fin 2) E) : (ends (start n)).rank ≤ typeLT E := by
  obtain ⟨T, _, ⟨N⟩⟩ := ex_fl n (Fin 2) E K
  rw [Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨v, s⟩ => ?_
  obtain ⟨k, rfl⟩ := start_step s rfl
  have hk : ∀ k, Kd n (it nil n [] k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨trivial, le_rfl, ih⟩
  exact Order.succ_le_of_lt ((rank_le (N := N) (w := pt nil 0 (it nil n [] k)) _ ⟨trivial, by omega, hk k⟩).trans_lt (typein_lt_type _ _))
end LogicUnity.CrossRepo.RoadFootRankUp

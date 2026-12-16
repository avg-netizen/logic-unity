import LogicUnity.CrossRepo.Wilken2021TSFullSplit
/-!
# W16 — Full Lemma 3.21 of Wilken 2021 (soundness of `tsτ`)

`Wilken2021TSFullSound` (W14) ended with a private insertion lemma `doInsert`. Private
declarations cannot be imported, so the W14 helper block is re-hosted verbatim below
(still private), followed by the outer strong induction that W14's report specified.

Main results: `tsBase_mem_TS`, `tsExt_mem_ExtTS`, `lemma_3_21_full`.
-/
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a b x y z q : TSOrd} {s r : List TSOrd}

/-! ### W14 helper block (verbatim, private) -/

private theorem powlog (p : IsAddPrincipal a) : ω ^ log ω a = a := by
  obtain ⟨w,e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e,log_opow one_lt_omega0]

private theorem epsP (e : IsEps x) : IsAddPrincipal x :=
  ⟨principal_of_eps e,ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

private theorem endDvd (p : IsAddPrincipal q) (d : q ∣ a) (g : IsLastSplit x y a) : q ∣ y := by
  apply principal_dvd_of_le p.1 p.2 g.2.1 g.2.2.1
  by_contra! l
  have X : x < a := by rw [g.1]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr g.2.2.1)
  have h : q * (x/q) < a := (le_self_add.trans (div_add_mod x q).le).trans_lt X
  have k := dvd_add_le (show q ∣ q * (x/q) from dvd_mul_right _ _) d h
  have v := add_lt_add_right (p.1 (Ordinal.mod_lt x p.2) l) (q * (x/q))
  rw [← add_assoc,div_add_mod,← g.1] at v
  exact not_lt_of_ge k v

private theorem refFacts (h : RefEnd t s x) :
    s.reverse.headD t = x ∧ t < x ∧ IsEps x ∧ x < infOp t ∧
    (∀ z ∈ s, t < z ∧ IsEps z ∧ z ≤ x) ∧ ∃ r, s = r ++ [x] := by
  induction h with
  | first l e u => exact ⟨rfl,l,e,u,by simpa using And.intro l e,[],rfl⟩
  | @step s x y _ l e u _ i =>
    refine ⟨by simp,i.2.1.trans l,e,u,?_,s,rfl⟩
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨v,w,k⟩ := i.2.2.2.2.1 z h
      exact ⟨v,w,k.trans l.le⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨i.2.1.trans l,e,le_rfl⟩

private theorem asTrack (h : RefEnd t s x) : Tracking t s := by
  cases h with
  | first l e u => exact .single (epsP e) l.le u
  | step h _ e u m => exact .more h (epsP e) (one_lt_of_eps e) u m

private theorem toRef (h : Tracking t s) (e : IsEps x) (g : s = r ++ [x])
    (l : r.reverse.headD t < x) : RefEnd t s x := by
  cases h with
  | single _ _ u =>
    obtain ⟨w,rfl⟩ := List.append_singleton_inj.mp (show [] ++ [_] = _ from g)
    subst r
    exact .first l e u
  | more h _ _ u m =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp g
    rw [(refFacts h).1] at l
    exact .step h l e u m

private theorem pathFacts (h : MultPath t s x) :
    t < s.headD 0 ∧ s.headD 0 ≤ x ∧ s.getLast? = some x ∧
    ∀ z ∈ s, z = x ∨ (t < z ∧ IsEps z ∧ z < x) := by
  induction h with
  | first l _ _ => exact ⟨l,le_rfl,rfl,by simp⟩
  | @step s x y _ e d _ _ _ i =>
    have H : (s ++ [y]).headD 0 = s.headD 0 := by
      cases s with
      | nil => exact (not_lt_of_ge zero_le i.1).elim
      | cons => rfl
    rw [H]
    refine ⟨i.1,i.2.1.trans d.le,List.getLast?_concat,?_⟩
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · rcases i.2.2.2 z h with rfl|⟨l,f,k⟩
      · exact .inr ⟨i.1.trans_le i.2.1,e,d⟩
      · exact .inr ⟨l,f,k.trans d⟩
    · exact .inl (List.mem_singleton.mp h)

private def Attach (t x : TSOrd) (r : List TSOrd) (a : TSOrd) : Prop :=
  (r = [] ∧ t ≤ x) ∨ ∃ y, RefEnd t r y ∧ y < x ∧ a ≤ muBase t y

private theorem splice (ht : IsE1 t) (e : IsEps x) (l : t < x)
    (h : MultPath x s b) (u : b < infOp t) (p : IsAddPrincipal b)
    (g : Attach t x r (s.headD 0)) : Tracking t (r ++ s) ∧ (IsEps b → RefEnd t (r ++ s) b) := by
  induction h with
  | first k _ _ =>
    rcases g with ⟨rfl,_⟩|⟨_,H,D,m⟩
    · exact ⟨.single p (l.trans k).le u,fun f => .first (l.trans k) f u⟩
    · exact ⟨.more H p ((one_lt_of_eps e).trans k) u m,fun f => .step H (by exact lt_trans (by assumption) k) f u m⟩
  | @step s y b h f d m _ _ i =>
    have F := pathFacts h
    have H : (s ++ [b]).headD 0 = s.headD 0 := by
      cases s with
      | nil => exact (not_lt_of_ge zero_le F.1).elim
      | cons => rfl
    rw [H] at g
    have v := i (d.trans u) (epsP f) g
    have k := F.1.trans_le F.2.1
    rw [← muBase_between ht e f l k (d.trans u)] at m
    rw [← List.append_assoc]
    exact ⟨.more (v.2 f) p ((one_lt_of_eps f).trans d) u m,fun j => .step (v.2 f) d j u m⟩

private def Finish (q : TSOrd) (s : List TSOrd) : Prop :=
  ∃ z w, s.getLast? = some z ∧ IsLastSplit w q (log ω z)

private theorem justB (p : IsAddPrincipal q) (E : b = ω ^ q) (g : s.getLast? = some b) : Finish q s :=
  ⟨b,0,g,by rw [E,log_opow one_lt_omega0,zero_add],p.1,p.2,dvd_zero _⟩

private def Eligible (t b q x : TSOrd) (r : List TSOrd) : Prop :=
  (b ≤ x ∧ q ∣ log ω x) ∨ (IsEps x ∧ t < x ∧ r.reverse.headD t < x)

private theorem candidate (ht : IsE1 t) (p : IsAddPrincipal q) (E : b = ω ^ q)
    (m : IsMultPrincipal b) (u : b < infOp t) (px : IsAddPrincipal x) (v : x*b < infOp t)
    (ok : Eligible t b q x r)
    (g : (r = [] ∧ t ≤ x) ∨ ∃ y, RefEnd t r y ∧ (tsCandidate x b).headD 0 ≤ muBase t y) :
    Tracking t (r ++ tsCandidate x b) ∧ Finish q (r ++ tsCandidate x b) := by
  by_cases l : x < b
  · obtain ⟨e,k,j⟩ := ok.resolve_left (fun h => l.not_ge h.1)
    have hx : IsE1 x := .inr e
    have U := u.trans_le (infOp_mono_le ht hx k.le)
    have pb : IsAddPrincipal b := by rw [E]; exact ⟨isPrincipal_add_omega0_opow _,ne_of_gt (opow_pos _ omega0_pos)⟩
    have h := lemma_3_21_mult hx pb m l U
    have w : tsCandidate x b = tsBase x b := by rw [tsCandidate,if_pos l,tsBase_mult hx m l U]
    rw [w] at g ⊢
    refine ⟨(splice ht e k h u pb ?_).1,justB p E ?_⟩
    · rcases g with g|⟨y,f,a⟩
      · exact .inl g
      · rw [(refFacts f).1] at j
        exact .inr ⟨y,f,j,a⟩
    · rw [List.getLast?_append,(pathFacts h).2.2.1]; rfl
  · have D : q ∣ log ω x := by
      rcases ok with h|⟨e,_,_⟩
      · exact h.2
      · have K : log ω x = x := by exact (congrArg (log ω) e.symm).trans (log_opow one_lt_omega0 x)
        rw [K]
        exact principal_dvd_of_le p.1 p.2 px.1 px.2 ((right_le_opow _ one_lt_omega0).trans (E.ge.trans (le_of_not_gt l)))
    have pb : IsPrincipal (· + ·) b := by rw [E]; exact isPrincipal_add_omega0_opow _
    have lb : 1 < x*b := m.2.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (Order.one_le_iff_ne_zero.mpr px.2) (show 0 ≤ b from zero_le))
    have P : IsAddPrincipal (x*b) := ⟨isPrincipal_add_mul_of_isPrincipal_add _ m.2.ne' pb,ne_of_gt (zero_lt_one.trans lb)⟩
    rw [tsCandidate,if_neg l] at g ⊢
    constructor
    · rcases g with ⟨rfl,h⟩|⟨_,f,a⟩
      · exact .single P (h.trans (by simpa using mul_le_mul_of_nonneg_left m.2.le (show 0 ≤ x from zero_le))) v
      · exact .more f P lb v a
    · refine ⟨_,log ω x,List.getLast?_concat,?_,p.1,p.2,D⟩
      have Y : ω ^ (log ω x + q) = x*b := by rw [opow_add,powlog px,← E]
      rw [← Y,log_opow one_lt_omega0]

private theorem doInsert (ht : IsE1 t) (p : IsAddPrincipal q) (E : b = ω ^ q)
    (m : IsMultPrincipal b) (u : b < infOp t) (v : ∀ z ∈ r ++ [x], z*b < infOp t)
    (h : Tracking t (r ++ [x])) (ok : Eligible t b q x r) :
    Tracking t (tsInsertRev t b (x :: r.reverse)) ∧ Finish q (tsInsertRev t b (x :: r.reverse)) := by
  induction r using (measure (fun r : List TSOrd => r.length)).wf.induction generalizing x
  rename_i r ih
  have V := v x (by simp)
  generalize S : r ++ [x] = s at h
  cases h with
  | single px l _ =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (show _ = [] ++ [_] from S)
    rw [List.reverse_nil,tsInsertRev.eq_2]
    exact candidate ht p E m u px V ok (.inl ⟨rfl,l⟩)
  | @more s y z f px _ _ _ =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp S
    obtain ⟨_,k,e,_,_,w,R⟩ := refFacts f
    subst r
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,tsInsertRev.eq_3]
    split
    · rename_i g
      rw [List.reverse_cons,List.reverse_reverse]
      exact candidate ht p E m u px V ok (.inr ⟨y,f,g⟩)
    · have j : w.reverse.headD t < y := by
        generalize S : w ++ [y] = s at f
        cases f with
        | first l _ _ =>
          obtain ⟨rfl,_⟩ := List.append_singleton_inj.mp (show _ = [] ++ [_] from S)
          exact l
        | step f l _ _ _ =>
          obtain ⟨rfl,_⟩ := List.append_singleton_inj.mp S
          rw [(refFacts f).1]; exact l
      exact ih w (by change w.length < (w ++ [y]).length; simp) (fun z a => v z (List.mem_append_left _ a)) (asTrack f) (.inr ⟨e,k,j⟩)

/-! ### W12 localization helpers (re-hosted from `Wilken2021TSCover`, private there) -/

private theorem locStart (h : IsE1 a) (p : IsAddPrincipal b) (l : a < b)
    (u : b < infOp a) : [a, b].Sublist (locList a b) := by
  have A := isTheta0_of_lt_oneInf (baseLadder h) p.1 (by rw [baseΩ_zero]; exact l.le) u
  have k : 0 < locLen (baseΩ a) b := by
    by_contra! e
    have F := loc_locLen (baseLadder h) A
    rw [Nat.eq_zero_of_le_zero e, loc_zero, baseΩ_zero] at F
    exact l.ne F
  have H := locList_step h A k
  rw [loc_zero, baseΩ_zero] at H
  have Z : locList a a = [a] := by
    have E : locLen (baseΩ a) a = 0 := locLen_Omega0 (Ω := baseΩ a)
    simp [locList, E, List.range_succ, loc_zero, baseΩ_zero]
  rwa [Z] at H

private theorem locExtend (h : IsE1 a) (E : MuEdgeLoc a)
    (p : IsAddPrincipal b) (u : b < infOp a) (r : RefEnd a s x)
    (l : x < b) (c : b ≤ muBase a x) (q : (a :: s).Sublist (locList a x)) :
    (a :: (s ++ [b])).Sublist (locList a b) := by
  have D : a < x ∧ IsEps x := by
    clear q c l
    induction r with
    | first d e _ => exact ⟨d, e⟩
    | step _ d e _ _ ih => exact ⟨ih.1.trans d, e⟩
  have A := isTheta0_of_lt_oneInf (baseLadder h) p.1
    (by rw [baseΩ_zero]; exact (D.1.trans l).le) u
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp (E x b D.1 D.2 l p u c)
  have k := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have ne : i ≠ locLen (baseΩ a) b := by
    intro F
    rw [F, loc_locLen (baseLadder h) A] at eq
    exact l.ne eq.symm
  have H := locList_step h A (k.lt_of_ne ne)
  rw [eq] at H
  exact (q.append (List.Sublist.refl [b])).trans H

private theorem refLoc (h : IsE1 a) (E : MuEdgeLoc a)
    (r : RefEnd a s x) : (a :: s).Sublist (locList a x) := by
  induction r with
  | first d e u => exact locStart h (epsP e) d u
  | step r d e u c ih => exact locExtend h E (epsP e) u r d c ih

/-! ### New: the outer strong induction -/

private theorem baseOne (ht : IsE1 t) : 1 ≤ t :=
  ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)

private theorem trackPrincipal (h : Tracking t s) : ∀ y ∈ s, IsAddPrincipal y := by
  cases h with
  | single p _ _ => intro y hy; rw [List.mem_singleton.mp hy]; exact p
  | more f p _ _ _ =>
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact epsP ((refFacts f).2.2.2.2.1 y h).2.1
    · rw [List.mem_singleton.mp h]; exact p

/-- The induction invariant of W14's report: soundness, a designated bounded end, and
transport of the last multiplicative factor `ω^q` of `a` to the end of `tsτ(a)`. -/
private def Inv (t a : TSOrd) : Prop :=
  Tracking t (tsBase t a) ∧ ∃ z, BoundedEnd a (tsBase t a) z ∧ IsAddPrincipal z ∧
    ∀ w q, IsLastSplit w q (log ω a) → ∃ w', IsLastSplit w' q (log ω z)

private theorem invBase (ht : IsE1 t) (p : IsAddPrincipal a) (l : t ≤ a) (u : a < infOp t)
    (k : IsMultPrincipal a ∨ a ≤ t ^ ω) : Inv t a := by
  refine ⟨?_, a, ?_, p, fun w q h => ⟨w, h⟩⟩
  · have T := tsBase_mem_TS_of_mult_or_small ht p l u k
    rwa [IsTS, max_eq_left (baseOne ht)] at T
  by_cases m : IsMultPrincipal a ∧ t < a
  · have H := lemma_3_21_mult ht p m.1 m.2 u
    generalize tsBase t a = s at H ⊢
    cases H with
    | first _ _ _ => exact ⟨[], rfl, by simp, le_rfl⟩
    | step R _ d _ _ _ =>
      refine ⟨_, rfl, fun y hy => ?_, le_rfl⟩
      rcases (pathFacts R).2.2.2 y hy with rfl | ⟨_, _, k⟩
      · exact d
      · exact k.trans d
  · have e : tsBase t a = [a] := by
      rcases k with k | k
      · have eq := l.eq_of_not_lt (fun h => m ⟨k, h⟩)
        subst a; exact tsBase_self ht
      · exact tsBase_small ht k m
    rw [e]; exact ⟨[], rfl, by simp, le_rfl⟩

private theorem invBar (ht : IsE1 t) (p : IsAddPrincipal a) (u : a < infOp t)
    (m : ¬ IsMultPrincipal a) (w : t ^ ω < a) (ih : Inv t (bar (baseΩ t) a)) : Inv t a := by
  have g := baseOne ht
  have d : t < a := (left_le_opow _ omega0_pos).trans_lt w
  obtain ⟨_, l0, P0, E1, Pb, b1, ba⟩ := tsBase_bar_factor ht p d u
  obtain ⟨_, _, _, _, M, Ep, Eb⟩ := bar_mnf_split ht p m w u
  have la : log ω a ≠ 0 := by
    intro z
    have Y := powlog p
    rw [z, opow_zero] at Y
    exact (ne_of_lt ((baseOne ht).trans_lt d)) Y
  have S := lastSplit_spec la
  have lp : log ω (bar (baseΩ t) a) = (lastSplit (log ω a)).1 := by
    rw [Ep, log_opow one_lt_omega0]
  have w0 : (lastSplit (log ω a)).1 ≠ 0 := by
    intro z
    rw [z, opow_zero] at Ep
    rw [Ep, one_mul] at E1
    rw [Ep, Ordinal.div_one] at M
    exact m M
  obtain ⟨T0, z0, ⟨r0, e0, B0, zl⟩, pz, D0⟩ := ih
  have S1 := lastSplit_spec (show log ω (bar (baseΩ t) a) ≠ 0 by rwa [lp])
  obtain ⟨w', W⟩ := D0 _ _ S1
  have qP : IsAddPrincipal (lastSplit (log ω a)).2 := ⟨S.2.1, S.2.2.1⟩
  have qd : (lastSplit (log ω a)).2 ∣ (lastSplit (log ω (bar (baseΩ t) a))).2 := by
    apply endDvd qP _ S1
    rw [lp]; exact S.2.2.2
  have qz : (lastSplit (log ω a)).2 ∣ log ω z0 := by
    rw [W.1]; exact dvd_add' (qd.trans W.2.2.2) qd
  have bz : a / bar (baseΩ t) a ≤ z0 := by
    rw [Eb, ← powlog pz]
    apply opow_le_opow_right omega0_pos
    exact (Ordinal.le_of_dvd W.2.2.1 qd).trans (by rw [W.1]; exact le_add_self)
  have unf : tsBase t a = tsJoin t (a / bar (baseΩ t) a) (tsBase t (bar (baseΩ t) a)) := by
    rw [tsBase, max_eq_left g, tsAt, if_neg u.ne, if_neg (fun h => m h.1), if_neg w.not_ge,
      dif_pos l0, tsBase, max_eq_left g]
  have Pall := trackPrincipal T0
  have FE := lemma_3_21_2_step ht p d u m w ⟨by rw [e0]; simp, fun y hy => ⟨by
    rw [e0] at hy
    rcases List.mem_append.mp hy with h | h
    · exact (B0 y h).le
    · rw [List.mem_singleton.mp h]; exact zl, Pall y hy⟩⟩
  obtain ⟨x, BE, px, _⟩ := FE
  have ub : a / bar (baseΩ t) a < infOp t := ba.trans_lt u
  have key : Tracking t (tsBase t a) ∧ Finish (lastSplit (log ω a)).2 (tsBase t a) := by
    rw [unf, e0]
    rw [e0] at T0
    unfold tsJoin
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    split
    · rename_i c
      exact ⟨.more (toRef T0 c.1 rfl c.2.1) Pb b1 ub c.2.2, justB qP Eb List.getLast?_concat⟩
    · refine doInsert ht qP Eb M ub (fun y hy => ?_) T0 (.inl ⟨bz, qz⟩)
      have yl : y ≤ bar (baseΩ t) a := by
        rcases List.mem_append.mp hy with h | h
        · exact (B0 y h).le
        · rw [List.mem_singleton.mp h]; exact zl
      exact ((mul_le_mul_left yl _).trans E1.le).trans_lt u
  refine ⟨key.1, x, BE, px, fun w q h => ?_⟩
  obtain ⟨z1, w1, L1, F1⟩ := key.2
  obtain ⟨rx, ex, _, _⟩ := BE
  rw [ex, List.getLast?_concat] at L1
  cases L1
  obtain ⟨_, rfl⟩ := S.unique h
  exact ⟨w1, F1⟩

private theorem invAll (ht : IsE1 t) :
    ∀ a, IsAddPrincipal a → t ≤ a → a < infOp t → Inv t a := by
  intro a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    intro p l u
    by_cases k : IsMultPrincipal a ∨ a ≤ t ^ ω
    · exact invBase ht p l u k
    · rw [not_or, not_le] at k
      have d : t < a := (left_le_opow _ omega0_pos).trans_lt k.2
      obtain ⟨hl, hlt, hp, -⟩ := tsBase_bar_factor ht p d u
      exact invBar ht p u k.1 k.2 (ih _ hlt hp hl (hlt.trans u))

/-! ### Public statements -/

/-- **Lemma 3.21**, soundness clause: `tsτ(α) ∈ TSτ` for every `α ∈ [τ, τ^∞) ∩ P`. -/
theorem tsBase_mem_TS (ht : IsE1 t) (p : IsAddPrincipal a) (l : t ≤ a) (u : a < infOp t) :
    IsTS t (tsBase t a) := by
  rw [IsTS, max_eq_left (baseOne ht)]
  exact (invAll ht a p l u).1

/-- Def. 3.24 lands in the extended class `TS` (union of all `λ-TS`) for every `α ∈ P`. -/
theorem tsExt_mem_ExtTS (p : IsAddPrincipal a) : IsExtTS (tsExt a) :=
  tsExt_mem_of_base p fun _ ht l u => tsBase_mem_TS ht p l u

/-- Every entry of `tsτ(α)` is at most `α`, all but the last strictly below. -/
theorem tsBase_bounded (ht : IsE1 t) (p : IsAddPrincipal a) (l : t ≤ a) (u : a < infOp t) :
    ∃ r z, tsBase t a = r ++ [z] ∧ (∀ y ∈ r, y < a) ∧ z ≤ a := by
  obtain ⟨_, z, ⟨r, e, B, zl⟩, _⟩ := invAll ht a p l u
  exact ⟨r, z, e, B, zl⟩

/-- For `α ∈ M ∩ (τ, τ^∞)`, the first entry of `tsτ(α)` lies strictly above `τ`. -/
theorem tsBase_mult_head (ht : IsE1 t) (p : IsAddPrincipal a) (m : IsMultPrincipal a)
    (l : t < a) (u : a < infOp t) : ∃ y w, tsBase t a = y :: w ∧ t < y := by
  have F := pathFacts (lemma_3_21_mult ht p m l u)
  cases e : tsBase t a with
  | nil => rw [e] at F; exact absurd F.2.2.1 (by simp)
  | cons y w => rw [e] at F; exact ⟨y, w, rfl, F.1⟩

/-- The first entry of `tsτ(α)` is at least `τ`. -/
theorem tsBase_head_ge (ht : IsE1 t) (p : IsAddPrincipal a) (l : t ≤ a) (u : a < infOp t) :
    ∃ y w, tsBase t a = y :: w ∧ t ≤ y := by
  have T := (invAll ht a p l u).1
  generalize tsBase t a = s at T ⊢
  cases T with
  | single _ k _ => exact ⟨_, [], rfl, k⟩
  | @more r x b R _ _ _ _ =>
    obtain ⟨_, _, _, _, F, r', e⟩ := refFacts R
    cases r with
    | nil => simp at e
    | cons y w => exact ⟨y, w ++ [b], rfl, (F y (by simp)).1.le⟩

private theorem refChain (h : RefEnd t s x) : s.Pairwise (· < ·) := by
  induction h with
  | first => simp
  | @step s a b R l _ _ _ ih =>
    rw [List.pairwise_append]
    refine ⟨ih, by simp, fun y hy z hz => ?_⟩
    rw [List.mem_singleton.mp hz]
    exact ((refFacts R).2.2.2.2.1 y hy).2.2.trans_lt l

private theorem refPrefix (h : RefEnd t s x) (q : r ++ [y] <+: s) : RefEnd t (r ++ [y]) y := by
  induction h with
  | first l e u =>
    rcases List.prefix_concat_iff (l₂ := []) |>.mp q with h | h
    · have hx := congrArg List.getLast? h
      simp at hx
      subst y
      rw [h]
      exact .first l e u
    · simp at h
  | step R l e u c ih =>
    rcases List.prefix_concat_iff.mp q with h | h
    · have hx := congrArg List.getLast? h
      simp at hx
      subst y
      rw [h]
      exact .step R l e u c
    · exact ih h

private theorem refEdge (h : RefEnd t (r ++ [x] ++ [y]) z) : y ≤ muBase t x := by
  generalize S : r ++ [x] ++ [y] = s at h
  cases h with
  | first _ _ _ =>
    have := congrArg List.length S
    simp at this
  | step R _ _ _ c =>
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp S
    obtain ⟨r', E⟩ := (refFacts R).2.2.2.2.2
    obtain ⟨_, rfl⟩ := List.append_singleton_inj.mp E
    exact c

private theorem trackEdge (ht : IsE1 t) (h : Tracking t s) (q : r ++ [x, y] <+: s) :
    y ≤ muBase t x ∧ (x < y → (t :: (r ++ [x, y])).Sublist (locList t y)) := by
  have E := muEdgeLoc_holds ht
  have q' : (r ++ [x]) ++ [y] <+: s := by simpa using q
  have form : r ++ [x, y] = r ++ [x] ++ [y] := by simp
  rw [form]
  cases h with
  | single _ _ _ =>
    have := q.length_le
    simp at this
  | @more s0 a b R p _ u c =>
    rcases List.prefix_concat_iff.mp q' with e | e
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp e
      obtain ⟨r', E'⟩ := (refFacts R).2.2.2.2.2
      obtain ⟨_, rfl⟩ := List.append_singleton_inj.mp E'
      exact ⟨c, fun l => locExtend ht E p u R l c (refLoc ht E R)⟩
    · have R' := refPrefix R e
      exact ⟨refEdge R', fun _ => refLoc ht E R'⟩

/-- **Lemma 3.21** (3.14 of [17]), all four clauses, plus `tsτ(α) ∈ TSτ`.
Let `τ ∈ E₁`, `α ∈ [τ, τ^∞) ∩ P`, `s := tsτ(α)`.
* (0) `s ∈ TSτ`;
* (1) if `α ∈ M` then `s` ends in `α` and every prefix `(α₁,…,αᵢ)` equals `tsτ(αᵢ)`;
* (2) if `log α =NF w + q` (so `ω^q` is the last factor of the MNF of `α`), the final entry
  `αₙ ∈ P ∩ [ω^q, α]` has the same last factor: `log αₙ =NF w' + q`;
* (3) `(α₁,…,αₙ₋₁)` is a strictly increasing sequence of epsilon numbers in `(τ, α)`;
* (4) every edge `αᵢ, αᵢ₊₁` has `αᵢ₊₁ ≤ μτ_{αᵢ}`, and if `αᵢ < αᵢ₊₁` then
  `(τ, α₁,…,αᵢ₊₁)` is a subsequence of the τ-localization of `αᵢ₊₁`. -/
theorem lemma_3_21_full (ht : IsE1 t) (p : IsAddPrincipal a) (l : t ≤ a) (u : a < infOp t) :
    IsTS t (tsBase t a) ∧
    (IsMultPrincipal a → (tsBase t a).getLast? = some a ∧
      ∀ r x, r ++ [x] <+: tsBase t a → tsBase t x = r ++ [x]) ∧
    (∀ w q, IsLastSplit w q (log ω a) → ∃ r z, tsBase t a = r ++ [z] ∧ IsAddPrincipal z ∧
      ω ^ q ≤ z ∧ z ≤ a ∧ ∃ w', IsLastSplit w' q (log ω z)) ∧
    (∃ r z, tsBase t a = r ++ [z] ∧ r.Pairwise (· < ·) ∧ ∀ y ∈ r, IsEps y ∧ t < y ∧ y < a) ∧
    (∀ r x y, r ++ [x, y] <+: tsBase t a →
      y ≤ muBase t x ∧ (x < y → (t :: (r ++ [x, y])).Sublist (locList t y))) := by
  obtain ⟨T, z, ⟨r, e, B, zl⟩, pz, D⟩ := invAll ht a p l u
  refine ⟨by rw [IsTS, max_eq_left (baseOne ht)]; exact T,
    fun m => lemma_3_21_1 ht p m l u, fun w q h => ?_, ?_, fun r x y q => trackEdge ht T q⟩
  · obtain ⟨w', W⟩ := D w q h
    refine ⟨r, z, e, pz, ?_, zl, w', W⟩
    rw [← powlog pz]
    exact opow_le_opow_right omega0_pos (by rw [W.1]; exact le_add_self)
  · refine ⟨r, z, e, ?_⟩
    rw [e] at T
    generalize S : r ++ [z] = s at T
    cases T with
    | single _ _ _ =>
      obtain ⟨rfl, _⟩ := List.append_singleton_inj.mp (show r ++ [z] = [] ++ [_] from S)
      simp
    | more R _ _ _ _ =>
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp S
      refine ⟨refChain R, fun y hy => ?_⟩
      obtain ⟨k, f, _⟩ := (refFacts R).2.2.2.2.1 y hy
      exact ⟨f, k, B y hy⟩

#print axioms tsBase_mem_TS
#print axioms tsExt_mem_ExtTS
#print axioms lemma_3_21_full
#print axioms tsBase_bounded
#print axioms tsBase_mult_head
#print axioms tsBase_head_ge
end LogicUnity.CrossRepo.Wilken2021

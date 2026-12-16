import LogicUnity.CrossRepo.Wilken2021TSFullSplit
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a b x y z q : TSOrd} {s r : List TSOrd}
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

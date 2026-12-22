import Rank

/-! A second rank, using bids as in PowerRayPrice. Only old active cut
addresses may sponsor a new address. The three sources are explicit. -/
namespace Row314.Promotion
open Row314.Refinement

set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

structure Tail (W : ℕ → ℕ) : Prop where
  row : ∀ ⦃d⦄, Active W d → ∃ n, d = B n
  floor : ∀ ⦃d⦄, Active W d → d ≤ W d
  least : Minimal (Active W)

variable {W : ℕ → ℕ} {b d c : ℕ} {P : ℕ → Prop}

def Sponsor (W : ℕ → ℕ) (b d : ℕ) :=
  Active W b ∧ Cut b ∧ d ∈ calls b

def available (W : ℕ → ℕ) (d k : ℕ) :=
  k = 3370881*W d+1 ∨ ∃ b, Sponsor W b d ∧ k = 3370881*W b

theorem nonempty (W : ℕ → ℕ) (d : ℕ) : ∃ k, available W d k :=
  ⟨_,Or.inl rfl⟩

noncomputable def base (W : ℕ → ℕ) (d : ℕ) : ℕ := by
  classical
  exact Nat.find (nonempty W d)

noncomputable def cost (W : ℕ → ℕ) (d : ℕ) :=
  (base W d)^2 + min (base W d) d

theorem selected (W : ℕ → ℕ) (d : ℕ) : available W d (base W d) := by
  classical
  exact Nat.find_spec (nonempty W d)

theorem bound {k : ℕ} (ok : available W d k) : base W d ≤ k := by
  classical
  exact Nat.find_min' (nonempty W d) ok

theorem lt (h : base W c < base W d) : cost W c < cost W d := by
  have m := Nat.pow_le_pow_left (show base W c + 1 ≤ base W d from h) 2
  have u : (base W c + 1)^2 = (base W c)^2 + 2*base W c + 1 := by ring
  have v := min_le_left (base W c) c
  unfold cost
  omega

theorem inherit_old (live : Active (cost W) d) (old : base W d=3370881*W d+1) :
    Active W d := by
  obtain ⟨ok,P,inv,l,f⟩ := live
  refine ⟨ok,P,inv,?_,f⟩
  intro c p r less
  apply l c p r
  apply lt
  have h : base W c ≤ 3370881*W c+1 := bound (.inl rfl)
  omega

theorem source (live : Active (cost W) d) :
    (Active W d ∧ base W d = 3370881*W d+1) ∨
    ∃ b, Sponsor W b d ∧ base W d = 3370881*W b := by
  rcases selected W d with a|b
  · exact .inl ⟨inherit_old live a,a⟩
  · exact .inr b

theorem excludes (live : Active (cost W) d) : ¬ Cut d := by
  intro h
  rcases source live with ⟨act,p⟩|⟨b,⟨_,u,m⟩,_⟩
  · obtain ⟨_,P,inv,l,f⟩ := live
    apply f (buy inv h ?_)
    intro c m
    have v := ((facts h).2 c m).1
    apply l c v.1 v.2
    apply lt
    exact (bound (W:=W) (d:=c) (.inr ⟨d,⟨act,h,m⟩,rfl⟩)).trans_lt
      (by rw [p]; exact Nat.lt_succ_self _)
  · exact ((facts u).2 d m).2.1 h

theorem floor_base (prior : Tail W) (live : Active (cost W) d) : d ≤ base W d := by
  rcases source live with ⟨a,p⟩|⟨b,⟨a,h,m⟩,p⟩
  · have := prior.floor a
    omega
  · have := prior.floor a
    have z := ((facts h).2 d m).2.2
    omega

theorem floor_cost (prior : Tail W) (live : Active (cost W) d) : d ≤ cost W d := by
  unfold cost
  rw [min_eq_right (floor_base prior live)]
  omega

theorem separate (prior : Tail W) (u : Active (cost W) c) (v : Active (cost W) d)
    (eq : cost W c = cost W d) : c=d := by
  have same : base W c = base W d := by
    rcases lt_trichotomy (base W c) (base W d) with a|a|a
    · exact ((lt a).ne eq).elim
    · exact a
    · exact ((lt a).ne eq.symm).elim
  unfold cost at eq
  rw [min_eq_right (floor_base prior u),min_eq_right (floor_base prior v),same] at eq
  exact Nat.add_left_cancel eq

theorem absent_seek (n : ℕ) (rs : List Link)
    (miss : ¬ ∃ r ∈ rs, ∃ t, r.hi.atN t=n) : seek n rs = none := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [seek]
    split
    · rename_i hit
      exact (miss ⟨r,List.mem_cons_self,_,hit⟩).elim
    · apply ih
      rintro ⟨f,g,t,h⟩
      exact miss ⟨f,List.mem_cons_of_mem _ g,t,h⟩

theorem hard_source (prior : Tail W) (s : Sponsor W b d) :
    ∃ t, b=B (base68.atN t) ∧
      (d=B (first68.atN t) ∨ d=B (mid68.atN t) ∨ d=B (last68.atN t)) := by
  obtain ⟨a,⟨n,rfl,no⟩,m⟩ := s
  have miss : ¬ Covered n := fun hit => excluded prior.least hit a
  have slow : ¬Quick n := by
    intro fast
    obtain ⟨_,P,inv,_,bad⟩ := a
    exact bad ((normalized inv n).mpr (equal inv ⟨24,24,fast⟩))
  have heavy : 2^68 ∣ X n + 1 := by
    by_contra noth
    exact no ⟨noth,miss,slow⟩
  obtain ⟨t,rfl⟩ := (hard68 n).mp heavy
  refine ⟨t,rfl,?_⟩
  rw [calls_at,List.mem_map] at m
  obtain ⟨k,hk,rfl⟩ := m
  have absent := absent_seek _ book miss
  unfold reduce at hk
  rw [reduceWith,absent] at hk
  have member := ((strip_spec (P:=fun _ => True) (fun _ => Iff.rfl)
    (finish (base68.atN t))).2.2 k hk).1
  rw [finish,if_pos heavy,locate, F.atN,Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by decide : 0 < base68.s)] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem frontier (prior : Tail W) (live : Active (cost W) d) :
    (∃ n, d=B n ∧ Required n) ∧
    (Active W d ∨ ∃ t, Active W (B (base68.atN t)) ∧
      (d=B (first68.atN t) ∨ d=B (mid68.atN t) ∨ d=B (last68.atN t))) := by
  have off := excludes live
  rcases source live with ⟨a,_⟩|⟨b,s,_⟩
  · obtain ⟨n,rfl⟩ := prior.row a
    exact ⟨⟨n,rfl,by by_contra h; exact off ⟨n,rfl,h⟩⟩,.inl a⟩
  · obtain ⟨t,rfl,which⟩ := hard_source prior s
    refine ⟨?_,.inr ⟨t,s.1,which⟩⟩
    rcases which with rfl|rfl|rfl <;>
      exact ⟨_,rfl,by by_contra h; exact off ⟨_,rfl,h⟩⟩

def Triple (t d : ℕ) :=
  d=B (first68.atN t) ∨ d=B (mid68.atN t) ∨ d=B (last68.atN t)

theorem unique_index {s t : ℕ} (h : Triple s d) (k : Triple t d) : s=t := by
  unfold Triple B first68 mid68 last68 F.atN at h k
  dsimp at h k
  rcases h with h|h|h <;> rcases k with k|k|k <;> omega

theorem unique_sponsor (prior : Tail W) (u : Sponsor W b d) (v : Sponsor W c d) :
    b=c := by
  obtain ⟨s,rfl,g⟩ := hard_source prior u
  obtain ⟨t,rfl,h⟩ := hard_source prior v
  rw [unique_index (d:=d) (s:=s) (t:=t) g h]

theorem prior_below (l : Below (cost W) P d) (e : 3370881*W b ≤ base W d) :
    Below W P b := by
  intro c p r less
  apply l c p r
  apply lt
  have h : base W c ≤ 3370881*W c+1 := bound (.inl rfl)
  omega

def Remaining (W : ℕ → ℕ) (P : ℕ → Prop) :=
  (∀ n, Required n → Active W (B n) → Below W P (B n) → Q P (B n)) ∧
  (∀ t d, Active W (B (base68.atN t)) → Triple t d →
    Active (cost W) d → Below W P (B (base68.atN t)) → Below (cost W) P d → Q P d)

theorem remaining_iff (prior : Tail W) (inv : Inv P) :
    (∀ n, Test P n) ↔ Remaining W P := by
  constructor
  · intro all
    have q : ∀ n, Q P (B n) := fun n => (normalized inv n).mpr (all n)
    refine ⟨fun n _ _ _ => q n,?_⟩
    intro t d _ which _ _ _
    rcases which with rfl|rfl|rfl <;> exact q _
  · intro pay
    have solve (k : ℕ) : ∀ d, Valid d → cost W d=k → Q P d := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro d v eq
        have l : Below (cost W) P d := by
          intro c p r less
          exact ih _ (less.trans_eq eq) c ⟨p,r⟩ rfl
        by_contra bad
        have live : Active (cost W) d := ⟨v,P,inv,l,bad⟩
        rcases source live with ⟨old,e⟩|⟨b,s,e⟩
        · obtain ⟨n,rfl,req⟩ := (frontier prior live).1
          exact bad (pay.1 n req old (prior_below l (by omega)))
        · obtain ⟨t,rfl,which⟩ := hard_source prior s
          exact bad (pay.2 t d s.1 which live (prior_below l e.ge) l)
    exact fun n => (normalized inv n).mp (solve _ _ (valid n) rfl)

#print axioms unique_sponsor
#print axioms remaining_iff
#print axioms frontier
#print axioms floor_cost
#print axioms separate
end Row314.Promotion

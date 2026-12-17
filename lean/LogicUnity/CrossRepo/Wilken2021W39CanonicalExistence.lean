import LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness

namespace LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence
open Ordinal Order
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF hiding normalize
open LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure (deep_valid)
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
noncomputable section

private abbrev nf := LogicUnity.CrossRepo.Wilken2021W33ResolvedANF.normalize

structure ScopePolicy (s : O → O → O) : Prop where
  stay : ∀ τ x, τ≤x → s τ x=τ
  descend : ∀ τ p, 0<p → p<τ → IsE1 (s τ p) ∧ s τ p≤p ∧ p < infOp (s τ p)
  coherent : ∀ τ p x, 0<p → p<τ → 0<x → x≤p → s τ x=s (s τ p) x

def greedyScope (τ p : O) : O := if p<τ then floorBase p else τ

/-- The largest nonzero parameter selected the first containing υ interval.
All smaller parameters still inside that interval have its same base. -/
theorem greedy_floor_stable {p x : O} (l : floorBase p≤x) (h : x≤p) :
    floorBase x=floorBase p := by
  let s := upsilonSeg p
  have v := upsilonSeg_spec p
  have q : upsilon (s.1+s.2)≤x := (le_max_left _ _).trans l
  have k : x<upsilon (s.1+s.2+1) := h.trans_lt v.2.2
  have e := upsilonSeg_unique v.1 q k
  unfold floorBase
  rw [e]

theorem greedyScope_policy : ScopePolicy greedyScope := by
  refine ⟨?_,?_,?_⟩
  · intro τ x h
    exact if_neg h.not_gt
  · intro τ p pp h
    rw [greedyScope,if_pos h]
    exact ⟨floorBase_IsE1 _,floorBase_le pp,floorBase_cover _⟩
  · intro τ p x pp h xp hx
    simp only [greedyScope,if_pos (hx.trans_lt h),if_pos h]
    by_cases h : x<floorBase p
    · rw [if_pos h]
    · rw [if_neg h,greedy_floor_stable (le_of_not_gt h) hx]

private def ScopedAtom (s : O → O → O) (τ : O) (a : Atom) : Prop :=
  IsE1 a.base ∧ a.base<ω₁ ∧ val a.arg<thetaLimSup (baseΩ a.base) (a.k+1) ∧
    a.base=(if a.k=0 then s τ a.value else τ) ∧ Canon s a.base a.arg

private theorem scoped_members {s : O → O → O} {τ : O} {c : Code} (h : Canon s τ c) :
    ∀ a∈nf c, ScopedAtom s τ a := by
  induction h with
  | nil τ => simp [nf,Wilken2021W33ResolvedANF.normalize]
  | @cons τ b r eb cb db sb hb hr f _ ih =>
    intro a ha
    have H := canon_data (Canon.cons eb cb db sb hb hr f)
    have E := normalize_cons_of_normal H.2.2 (canon_data hr).2.2
    change a∈Wilken2021W33ResolvedANF.normalize (.sum b.code r) at ha
    rw [E] at ha
    rcases List.mem_cons.1 ha with rfl | he
    · exact ⟨eb,cb,db,sb,hb⟩
    · exact ih a he

private theorem scoped_encode {s : O → O → O} {τ : O} {l : List Atom}
    (g : ∀ a∈l, ScopedAtom s τ a) (h : Desc l) : Canon s τ (encode l) := by
  induction l with
  | nil => exact .nil τ
  | cons a l ih =>
    obtain ⟨e,c,d,sc,hc⟩ := g a (by simp)
    have hr := ih (fun x hx => g x (List.mem_cons_of_mem _ hx)) (List.pairwise_cons.1 h).2
    refine .cons e c d sc hc hr ?_
    cases l with
    | nil => exact zero_le
    | cons b l => exact (List.pairwise_cons.1 h).1 b (by simp)

private theorem append_members {a : Atom} {l r : List Atom}
    (m : a∈appendNormal l r) : a∈l ∨ a∈r := by
  induction l with
  | nil => exact .inr m
  | cons b l ih =>
    have q : a=b ∨ a∈appendNormal l r := by
      rw [appendNormal] at m
      generalize e : appendNormal l r = u at m
      cases u with
      | nil => simpa [push] using m
      | cons k u =>
        rw [push] at m
        split at m
        · exact .inr m
        · exact List.mem_cons.1 m
    rcases q with rfl | z
    · exact .inl (by simp)
    · rcases ih z with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

/-- Ordinal addition preserves scoped canonicality with exact value and
a subadditive symbol count. -/
theorem scoped_add {s : O → O → O} {τ : O} {c d : Code}
    (hc : Canon s τ c) (hd : Canon s τ d) :
    ∃ b, Canon s τ b ∧ val b=val c+val d ∧ termLength b≤termLength c+termLength d := by
  have C := canon_data hc
  have D := canon_data hd
  obtain ⟨dc,gc,_,_⟩ := normalize_data (deep_valid C.1) C.2.1
  obtain ⟨dd,gd,_,_⟩ := normalize_data (deep_valid D.1) D.2.1
  obtain ⟨desc,_,vals,sz⟩ := appendNormal_data _ _ gc gd dd
  have scope : ∀ a∈appendNormal (nf c) (nf d), ScopedAtom s τ a := by
    intro a ha
    rcases append_members ha with hc' | hd'
    · exact scoped_members hc a hc'
    · exact scoped_members hd a hd'
  rw [normal_retract C.2.2,normal_retract D.2.2] at vals sz
  exact ⟨_,scoped_encode scope desc,vals,sz⟩

/-- Recontextualization changes no syntax whenever the selection rule agrees
on all values through the value of a countable code. Only the top ANF list
changes ambient context; each tagged argument keeps its own scope. -/
theorem recontextualize {s : O → O → O} {τ σ : O} {c : Code}
    (h : Canon s σ c) (small : val c<ω₁)
    (matchOn : ∀ x, 0<x → x≤val c → s τ x=s σ x) : Canon s τ c := by
  induction h with
  | nil σ => exact .nil τ
  | @cons σ a r ea ca da sa ha hr f _ ir =>
    have inv : a.value≤val (.sum a.code r) := le_self_add
    have ks : a.k=0 := (low_atom_iff ea ca da).1 (inv.trans_lt small)
    have pp : 0<a.value := thetaLim_pos (baseLadder ea) _ _
    have sel : a.base=(if a.k=0 then s τ a.value else τ) := by
      rw [if_pos ks,matchOn _ pp inv]
      simpa [ks] using sa
    refine .cons ea ca da sel ha (ir ?_ ?_) f
    · exact le_add_self.trans_lt small
    · intro x x0 xx
      exact matchOn x x0 (xx.trans le_add_self)

theorem canonical_from_TLim {s : O → O → O} (S : ScopePolicy s) {τ : O}
    (ht : IsE1 τ) (ct : τ<ω₁) {x : O} (T : TLim (baseΩ τ) 0 x) :
    ∃ c, Canon s τ c ∧ val c=x := by
  suffices H : ∀ τ : O, IsE1 τ → τ<ω₁ → ∀ x : O, TLim (baseΩ τ) 0 x →
      ∃ c, Canon s τ c ∧ val c=x by exact H τ ht ct x T
  intro τ
  induction τ using Ordinal.lt_wf.induction with
  | h τ earlier =>
    intro ht ct x T
    induction T with
    | @lowΩ p hp =>
      rcases eq_zero_or_pos p with rfl | pz
      · exact ⟨.hole 0,.nil τ,rfl⟩
      obtain ⟨hs,sl,si⟩ := S.descend τ p pz hp
      have st : s τ p<τ := sl.trans_lt hp
      have pp : p < baseΩ (s τ p) 1 := si.trans (infOp_lt_baseΩ_one hs)
      have tP := (TLim_zero_iff_lt_oneInf (baseLadder hs) pp).2
        (show p < oneInf (baseΩ (s τ p)) from si)
      obtain ⟨c,hc,e⟩ := earlier _ st hs (st.trans ct) p tP
      have sm : val c<ω₁ := e.symm ▸ hp.trans ct
      have hnew := recontextualize hc sm (fun x x0 xx => S.coherent τ p x pz hp x0 (xx.trans_eq e))
      exact ⟨c,hnew,e⟩
    | @add a b _ _ ia ib =>
      obtain ⟨c,hc,ec⟩ := ia
      obtain ⟨d,hd,ed⟩ := ib
      obtain ⟨w,hw,ew,_⟩ := scoped_add hc hd
      exact ⟨w,hw,by rw [ew,ec,ed]⟩
    | @high k x hk hdom tx ih =>
      obtain ⟨c,hc,e⟩ := ih
      let a : Atom := ⟨τ,k,c⟩
      have D := TLim_dom (baseLadder ht) tx hk hdom
      have sel : a.base=(if a.k=0 then s τ a.value else τ) := by
        change τ=(if k=0 then s τ a.value else τ)
        split
        · rename_i z
          have H : τ≤a.value :=
            ((baseLadder ht).strictMono.monotone (Nat.zero_le k)).trans
              (Omega_le_thetaLim (baseLadder ht) k _)
          exact (S.stay _ _ H).symm
        · rfl
      exact ⟨.sum a.code (.hole 0),.cons ht ct (e.symm ▸ D) sel hc (.nil τ) zero_le,
        by simp [a,Atom.code,val,e]⟩

theorem canonical_in_interval {s : O → O → O} (S : ScopePolicy s) {τ x : O}
    (ht : IsE1 τ) (ct : τ<ω₁) (hi : x < infOp τ) :
    ∃! c, Canon s τ c ∧ val c=x := by
  have hx : x<baseΩ τ 1 := hi.trans (infOp_lt_baseΩ_one ht)
  have T := (TLim_zero_iff_lt_oneInf (baseLadder ht) hx).2
    (show x<oneInf (baseΩ τ) from hi)
  obtain ⟨c,hc,e⟩ := canonical_from_TLim S ht ct T
  exact ⟨c,⟨hc,e⟩,fun _ q => canon_unique q.1 hc (q.2.trans e.symm)⟩

theorem canonical_greedy {τ x : O} (ht : IsE1 τ) (ct : τ<ω₁) (hi : x < infOp τ) :
    ∃! c, Canon greedyScope τ c ∧ val c=x := canonical_in_interval greedyScope_policy ht ct hi

end
end LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence


#print axioms LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence.greedy_floor_stable
#print axioms LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence.greedyScope_policy
#print axioms LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence.scoped_add
#print axioms LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence.recontextualize
#print axioms LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence.canonical_from_TLim
#print axioms LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence.canonical_in_interval
#print axioms LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence.canonical_greedy

/-! ## Ranks of relations -/
universe u₁
variable {S T : Type}

/-- **How a rank is found.** `f` falls at every step from a point of `C`, the steps stay in `C`, and below `f p` every ordinal is reached by one step. Then `f` is the rank:
the supremum of the successors of the ranks after one step (`Acc.rank_eq`). -/
theorem rank_of {r : S → S → Prop} {C : S → Prop} {f : S → O} (cl : ∀ {p q}, C p → r q p → C q) (lt : ∀ {p q}, C p → r q p → f q < f p)
    (co : ∀ {p z}, C p → z < f p → ∃ q, r q p ∧ z ≤ f q) (p : S) (h : C p) : ∃ a : Acc r p, a.rank = f p := by
  have key : ∀ x p, C p → f p = x → ∃ a : Acc r p, a.rank = f p := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro p h e
      have g : ∀ q, r q p → ∃ a : Acc r q, a.rank = f q := fun q s => ih (f q) (e ▸ lt h s) q (cl h s) rfl
      have a : Acc r p := ⟨p,fun q s => (g q s).1⟩
      refine ⟨a,le_antisymm ?_ (le_of_forall_lt fun z l => ?_)⟩
      · rw [a.rank_eq]
        refine Ordinal.iSup_le fun ⟨q,s⟩ => Order.succ_le_of_lt ?_
        obtain ⟨b,k⟩ := g q s
        exact k.trans_lt (lt h s)
      · obtain ⟨q,s,l⟩ := co h l
        obtain ⟨b,k⟩ := g q s
        exact (l.trans k.symm.le).trans_lt (Acc.rank_lt_of_rel a s)
  exact key _ p h rfl

/-- The rank by calls has the two properties of `rank_of`, on the accessible points. -/
noncomputable def accR (r : S → S → Prop) (p : S) : O := open Classical in if h : Acc r p then h.rank else 0
theorem accR_eq {r : S → S → Prop} (h : Acc r p) : accR r p = h.rank := dif_pos h
theorem accR_lt {r : S → S → Prop} (h : Acc r p) (s : r q p) : accR r q < accR r p := by
  rw [accR_eq h,accR_eq (h.inv s)]; exact Acc.rank_lt_of_rel h s
theorem accR_co {r : S → S → Prop} (h : Acc r p) (l : z < accR r p) : ∃ q, r q p ∧ z ≤ accR r q := by
  rw [accR_eq h,h.rank_eq] at l
  obtain ⟨⟨q,s⟩,l⟩ := Ordinal.lt_iSup_iff.mp l
  exact ⟨q,s,by rw [accR_eq (h.inv s)]; exact Order.lt_succ_iff.mp l⟩

/-- **One step of a pair**: one step of the left or of the right component. -/
inductive PairR (r : S → S → Prop) (s : T → T → Prop) : S × T → S × T → Prop
  | left {p p' : S} (q : T) : r p' p → PairR r s (p',q) (p,q)
  | right (p : S) {q q' : T} : s q' q → PairR r s (p,q') (p,q)

/-- **One step of a list**: one step of one entry. -/
inductive ListR (r : S → S → Prop) : List S → List S → Prop
  | mk (a : List S) {p q : S} (b : List S) : r q p → ListR r (a++q::b) (a++p::b)

/-- **One step of a multiset**: `p` is taken away, and finitely many points are put back, each of them one step below `p`; repetitions are allowed. -/
inductive CutR (r : S → S → Prop) : Multiset S → Multiset S → Prop
  | mk {p : S} (k m : Multiset S) : (∀ q ∈ k, r q p) → CutR r (k+m) (p ::ₘ m)

/-- The hypotheses of `rank_of` as one statement: `f` is the rank by calls on `C`. -/
structure IsRk (r : S → S → Prop) (C : S → Prop) (f : S → O) : Prop where
  cl : ∀ {p q}, C p → r q p → C q
  lt : ∀ {p q}, C p → r q p → f q < f p
  co : ∀ {p z}, C p → z < f p → ∃ q, r q p ∧ z ≤ f q

theorem IsRk.rank {r : S → S → Prop} {C : S → Prop} {f : S → O} (h : IsRk r C f) (p : S) (c : C p) : ∃ a : Acc r p, a.rank = f p := rank_of h.cl h.lt h.co p c
theorem isRk_acc (r : S → S → Prop) : IsRk r (Acc r) (accR r) := ⟨fun h s => h.inv s,accR_lt,accR_co⟩

section
variable {r : S → S → Prop} {s : T → T → Prop} {C : S → Prop} {D : T → Prop} {f : S → O} {g : T → O}

/-- **The rank of a pair is the natural sum of the ranks.** -/
theorem IsRk.pair (h : IsRk r C f) (k : IsRk s D g) : IsRk (PairR r s) (fun p => C p.1 ∧ D p.2) (fun p => hsum (f p.1) (g p.2)) where
  cl := by rintro _ _ ⟨a,b⟩ (⟨_,e⟩|⟨_,e⟩); exacts [⟨h.cl a e,b⟩,⟨a,k.cl b e⟩]
  lt := by rintro _ _ ⟨a,b⟩ (⟨_,e⟩|⟨_,e⟩); exacts [hsum_left (h.lt a e),hsum_right (k.lt b e)]
  co := by
    rintro ⟨p,q⟩ z ⟨a,b⟩ l
    rcases lt_hsum.mp l with ⟨u,l,e⟩|⟨u,l,e⟩
    · obtain ⟨p',c,i⟩ := h.co a l
      exact ⟨(p',q),.left q c,e.trans (hsum_mono i le_rfl)⟩
    · obtain ⟨q',c,i⟩ := k.co b l
      exact ⟨(p,q'),.right p c,e.trans (hsum_mono le_rfl i)⟩

/-- The natural sum of the values of `f`. -/
noncomputable def fsum (f : S → O) (l : List S) : O := msum (Multiset.map f (l : Multiset S))
theorem fsum_nil : fsum f [] = 0 := rfl
theorem fsum_cons (p : S) (l : List S) : fsum f (p::l) = hsum (f p) (fsum f l) := by
  rw [fsum,← Multiset.cons_coe,Multiset.map_cons,msum_cons]; rfl
theorem fsum_mid (a : List S) (p : S) (b : List S) : fsum f (a++p::b) = hsum (f p) (fsum f (a++b)) := by
  rw [← fsum_cons]; unfold fsum
  rw [Multiset.coe_eq_coe.mpr List.perm_middle]

theorem lt_fsum : ∀ {l : List S}, z < fsum f l → ∃ a p b, l = a++p::b ∧ ∃ u < f p, z ≤ hsum u (fsum f (a++b)) := by
  intro l
  induction l generalizing z with
  | nil => intro l; exact absurd l (not_lt.mpr zero_le)
  | cons p l ih =>
    intro h
    rw [fsum_cons] at h
    rcases lt_hsum.mp h with ⟨u,h,e⟩|⟨v,h,e⟩
    · exact ⟨[],p,l,rfl,u,h,e⟩
    · obtain ⟨a,q,b,rfl,u,i,j⟩ := ih h
      refine ⟨p::a,q,b,rfl,u,i,e.trans ((hsum_mono le_rfl j).trans ?_)⟩
      rw [List.cons_append,fsum_cons,← hsum_assoc,hsum_comm _ u,hsum_assoc]

/-- **The rank of a finite list is the natural sum of the ranks.** -/
theorem IsRk.list (h : IsRk r C f) : IsRk (ListR r) (fun l => ∀ p ∈ l, C p) (fsum f) where
  cl := by
    rintro _ _ a ⟨x,y,e⟩ q m
    rcases List.mem_append.mp m with m|m
    · exact a _ (List.mem_append_left _ m)
    · rcases List.mem_cons.mp m with rfl|m
      · exact h.cl (a _ (by simp)) e
      · exact a _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  lt := by
    rintro _ _ a ⟨x,y,e⟩
    rw [fsum_mid,fsum_mid]; exact hsum_left (h.lt (a _ (by simp)) e)
  co := by
    intro l z a i
    obtain ⟨x,p,y,rfl,u,j,e⟩ := lt_fsum i
    obtain ⟨q,c,i⟩ := h.co (a p (by simp)) j
    exact ⟨_,.mk x y c,by rw [fsum_mid]; exact e.trans (hsum_mono i le_rfl)⟩

/-- The natural sum of the powers `ω^(f p)`. -/
noncomputable def psum (f : S → O) (m : Multiset S) : O := msum (m.map fun p => ω^f p)
theorem psum_cons (p : S) (m : Multiset S) : psum f (p ::ₘ m) = hsum (ω^f p) (psum f m) := by rw [psum,Multiset.map_cons,msum_cons]; rfl
theorem psum_add (k m : Multiset S) : psum f (k+m) = hsum (psum f k) (psum f m) := by rw [psum,Multiset.map_add,msum_add]; rfl

theorem lt_psum {m : Multiset S} : z < psum f m → ∃ p n, m = p ::ₘ n ∧ ∃ u < ω^f p, z ≤ hsum u (psum f n) := by
  induction m using Multiset.induction generalizing z with
  | empty => intro l; exact absurd l (not_lt.mpr zero_le)
  | cons p m ih =>
    intro h
    rw [psum_cons] at h
    rcases lt_hsum.mp h with ⟨u,h,e⟩|⟨v,h,e⟩
    · exact ⟨p,m,rfl,u,h,e⟩
    · obtain ⟨q,n,rfl,u,i,j⟩ := ih h
      refine ⟨q,p ::ₘ n,Multiset.cons_swap _ _ _,u,i,e.trans ((hsum_mono le_rfl j).trans ?_)⟩
      rw [psum_cons,← hsum_assoc,hsum_comm _ u,hsum_assoc]

/-- **The rank of a multiset, if a point is replaced by finitely many points below it, is the natural sum of the powers `ω^rank`.** -/
theorem IsRk.cut (h : IsRk r C f) : IsRk (CutR r) (fun m => ∀ p ∈ m, C p) (psum f) where
  cl := by
    rintro _ _ a ⟨k,m,e⟩ q i
    rcases Multiset.mem_add.mp i with i|i
    · exact h.cl (a _ (Multiset.mem_cons_self _ _)) (e q i)
    · exact a _ (Multiset.mem_cons_of_mem i)
  lt := by
    rintro _ _ a ⟨k,m,e⟩
    rw [psum_add,psum_cons]
    refine hsum_left (msum_lt_pow _ _ fun x i => ?_)
    obtain ⟨q,i,rfl⟩ := Multiset.mem_map.mp i
    exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (h.lt (a _ (Multiset.mem_cons_self _ _)) (e q i))
  co := by
    intro m z a i
    obtain ⟨p,n,rfl,u,j,e⟩ := lt_psum i
    have cp := a p (Multiset.mem_cons_self _ _)
    suffices ∃ k : Multiset S, (∀ q ∈ k, r q p) ∧ u ≤ psum f k by
      obtain ⟨k,b,l⟩ := this
      exact ⟨_,.mk k n b,by rw [psum_add]; exact e.trans (hsum_mono l le_rfl)⟩
    by_cases z0 : f p = 0
    · rw [z0,opow_zero,Order.lt_one_iff] at j
      exact ⟨0,by simp,by rw [j]; exact zero_le⟩
    obtain ⟨c,l,n,b⟩ := (lt_omega0_opow z0).mp j
    obtain ⟨q,s,l⟩ := h.co cp l
    refine ⟨Multiset.replicate n q,fun x i => by rw [Multiset.eq_of_mem_replicate i]; exact s,?_⟩
    rw [psum,Multiset.map_replicate]
    exact (b.le.trans (mul_le_mul_left (opow_le_opow_right omega0_pos l) _)).trans (replicate_ge _ _)
end

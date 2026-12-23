
/-! ## Tapes -/

/-- **A call that lowers the rank**: rules 2 and 5 as long as they apply, then rule 3, or rule 4 with any number `n`. -/
def CallS (Q P : Pat) : Prop := ∃ k i, (Raw.case (tie k P) = .successor ∨ Raw.case (tie k P) = .limit) ∧ rawStep (tie k P) i = some Q

/-- **A walk that lowers the rank**: any number of calls, by any rules, to a tape of smaller rank. -/
def DropS (Q P : Pat) : Prop := Reaches P Q ∧ ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ y < x

/-- The rank of a tape as a function; 0 if there is none. -/
noncomputable def rkT (P : Pat) : O := open Classical in if h : Ranked P then h.choose else 0
theorem rkT_eq (r : HasRankRaw P x) : rkT P = x := by
  have h : Ranked P := ⟨x,r⟩
  rw [rkT,dif_pos h]; exact hasRankRaw_unique h.choose_spec r
theorem rkT_spec (h : Ranked P) : HasRankRaw P (rkT P) := by obtain ⟨x,r⟩ := h; rwa [rkT_eq r]

theorem tie_rank : ∀ (k : ℕ) {P : Pat}, HasRankRaw P x → HasRankRaw (tie k P) x ∧ Reaches P (tie k P) := by
  intro k
  induction k with
  | zero => exact fun r => ⟨r,.refl _⟩
  | succ k ih =>
    intro P r
    have h : HasRankRaw (tie1 P) x ∧ Reaches P (tie1 P) := by
      cases r with
      | zero c => have t : tie1 P = P := by simp only [tie1,c]
                  rw [t]; exact ⟨.zero c,.refl _⟩
      | del c r => have t : tie1 P = P.dropLast := by simp only [tie1,c]
                   rw [t]; exact ⟨r,.call ⟨0,by simp [rawStep,c]⟩⟩
      | succ c r => have t : tie1 P = P := by simp only [tie1,c]
                    rw [t]; exact ⟨.succ c r,.refl _⟩
      | lim f q c e r => have t : tie1 P = P := by simp only [tie1,c]
                         rw [t]; exact ⟨.lim f q c e r,.refl _⟩
      | @trans _ q _ c m r => have t : tie1 P = q := by simp only [tie1,c,m,Option.getD_some]
                              rw [t]; exact ⟨r,.call ⟨0,by simp [rawStep,c,m]⟩⟩
    obtain ⟨a,b⟩ := ih h.1
    exact ⟨a,h.2.trans b⟩

theorem CallS.path (h : CallS Q P) (r : Ranked P) : Reaches P Q := by
  obtain ⟨k,i,-,e⟩ := h; obtain ⟨x,r⟩ := r
  exact (tie_rank k r).2.trans (.call ⟨i,e⟩)

/-- **In the cones of roots: the rank by calls that lower the rank is the rank.** -/
theorem call_rk : IsRk CallS Root rkT where
  cl := fun h s => h.reached (s.path h.ranked)
  lt := by
    rintro P Q h ⟨k,i,c,e⟩
    obtain ⟨x,r⟩ := h.ranked
    obtain ⟨rk,w⟩ := tie_rank k r
    obtain ⟨y,s⟩ := ((h.reached w).child e).ranked
    rw [rkT_eq r,rkT_eq s]
    exact ((h.reached w).strict_iff e rk s).mpr (by rcases c with c|c <;> rw [c] <;> decide)
  co := by
    intro P z h l
    obtain ⟨x,r⟩ := h.ranked
    rw [rkT_eq r] at l
    obtain ⟨k,⟨c1,c2⟩,w,q⟩ := tie_stop r
    cases c : Raw.case (tie k P) with
    | M => exact absurd c c1
    | del => exact absurd c c2
    | zero => cases q with
      | zero _ => exact absurd l (not_lt.mpr zero_le)
      | del h _ | succ h _ | trans h _ _ | lim _ _ h _ _ => rw [c] at h; cases h
    | successor => cases q with
      | @succ _ a _ s => exact ⟨(tie k P).dropLast,⟨k,0,.inl c,by simp [rawStep,c]⟩,by rw [rkT_eq s]; exact Order.lt_add_one_iff.mp l⟩
      | zero h | del h _ | trans h _ _ | lim _ _ h _ _ => rw [c] at h; cases h
    | limit =>
      obtain ⟨n,A,a,e,ra,l⟩ := calls_sup c q l
      exact ⟨A,⟨k,n,.inr c,e⟩,by rw [rkT_eq ra]; exact l.le⟩

/-- **For every ranked tape: the rank by walks that lower the rank is the rank.** -/
theorem drop_rk : IsRk DropS Ranked rkT where
  cl := fun _ s => by obtain ⟨-,x,y,-,q,-⟩ := s; exact ⟨y,q⟩
  lt := fun _ s => by obtain ⟨-,x,y,p,q,l⟩ := s; rwa [rkT_eq p,rkT_eq q]
  co := by
    have key : ∀ {P : Pat} {x : O}, HasRankRaw P x → ∀ z < x, ∃ Q y, Reaches P Q ∧ HasRankRaw Q y ∧ z ≤ y ∧ y < x := by
      intro P x r
      induction r with
      | zero _ => exact fun z l => absurd l (not_lt.mpr zero_le)
      | @del p _ c d ih => intro z l; obtain ⟨Q,y,w,h⟩ := ih z l; exact ⟨Q,y,(Reaches.call ⟨0,by simp [rawStep,c]⟩).trans w,h⟩
      | @succ p a c d ih => exact fun z l => ⟨_,a,.call ⟨0,by simp [rawStep,c]⟩,d,Order.lt_add_one_iff.mp l,Order.lt_add_one_iff.mpr le_rfl⟩
      | @lim p f q c m s ih =>
        intro z l
        obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l
        have w : Reaches p (q n) := .call ⟨n,by simp only [rawStep,c]; exact m n⟩
        rcases (Ordinal.le_iSup f n).lt_or_eq with g|g
        · exact ⟨_,_,w,s n,h.le,g⟩
        · obtain ⟨Q,y,v,a,b,d⟩ := ih n z h
          exact ⟨Q,y,w.trans v,a,b,g ▸ d⟩
      | @trans p q _ c m d ih => intro z l; obtain ⟨Q,y,w,h⟩ := ih z l; exact ⟨Q,y,(Reaches.call ⟨0,by simp [rawStep,c,m]⟩).trans w,h⟩
    intro P z h l
    obtain ⟨x,r⟩ := h
    rw [rkT_eq r] at l
    obtain ⟨Q,y,w,q,a,b⟩ := key r z l
    exact ⟨Q,⟨w,x,y,r,q,b⟩,by rwa [rkT_eq q]⟩

/-- **Two tapes, all rules, every `n`.** Rules 2 and 5 count as steps here, so the rank of one tape by these steps is `accR`, not `HasRankRaw`. -/
theorem pair_all (p : Ranked P) (q : Ranked Q) :
    ∃ h : Acc (PairR (StepR rawStep) (StepR rawStep)) (P,Q), h.rank = hsum (accR (StepR rawStep) P) (accR (StepR rawStep) Q) := by
  obtain ⟨x,p⟩ := p; obtain ⟨y,q⟩ := q
  exact ((isRk_acc _).pair (isRk_acc _)).rank (P,Q) ⟨raw_calls_accessible p,raw_calls_accessible q⟩

/-- **Two tapes in cones of roots, calls that lower the rank: the rank of the pair is the natural sum of the ranks.** -/
theorem pair_call (p : Root P) (q : Root Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) : ∃ h : Acc (PairR CallS CallS) (P,Q), h.rank = hsum x y := by
  obtain ⟨h,e⟩ := (call_rk.pair call_rk).rank (P,Q) ⟨p,q⟩
  exact ⟨h,by rw [e]; simp only [rkT_eq r,rkT_eq s]⟩

/-- **Any two ranked tapes, walks that lower the rank.** -/
theorem pair_drop (r : HasRankRaw P x) (s : HasRankRaw Q y) : ∃ h : Acc (PairR DropS DropS) (P,Q), h.rank = hsum x y := by
  obtain ⟨h,e⟩ := (drop_rk.pair drop_rk).rank (P,Q) ⟨⟨x,r⟩,⟨y,s⟩⟩
  exact ⟨h,by rw [e]; simp only [rkT_eq r,rkT_eq s]⟩

/-- **Finite lists of tapes in cones of roots.** -/
theorem list_call (l : List Pat) (h : ∀ P ∈ l, Root P) : ∃ a : Acc (ListR CallS) l, a.rank = fsum rkT l := call_rk.list.rank l h
theorem list_drop (l : List Pat) (h : ∀ P ∈ l, Ranked P) : ∃ a : Acc (ListR DropS) l, a.rank = fsum rkT l := drop_rk.list.rank l h
/-- All rules as steps. -/
theorem list_all (l : List Pat) (h : ∀ P ∈ l, Ranked P) : ∃ a : Acc (ListR (StepR rawStep)) l, a.rank = fsum (accR (StepR rawStep)) l :=
  (isRk_acc _).list.rank l fun P m => by obtain ⟨x,r⟩ := h P m; exact raw_calls_accessible r

/-- **Multisets of tapes in cones of roots**: a tape is replaced by finitely many of its calls. The rank is the natural sum of the `ω^rank`. -/
theorem cut_call (m : Multiset Pat) (h : ∀ P ∈ m, Root P) : ∃ a : Acc (CutR CallS) m, a.rank = psum rkT m := call_rk.cut.rank m h
theorem cut_drop (m : Multiset Pat) (h : ∀ P ∈ m, Ranked P) : ∃ a : Acc (CutR DropS) m, a.rank = psum rkT m := drop_rk.cut.rank m h
theorem cut_all (m : Multiset Pat) (h : ∀ P ∈ m, Ranked P) : ∃ a : Acc (CutR (StepR rawStep)) m, a.rank = psum (accR (StepR rawStep)) m :=
  (isRk_acc _).cut.rank m fun P m => by obtain ⟨x,r⟩ := h P m; exact raw_calls_accessible r
/-- One tape. -/
theorem cut_one (h : Root P) (r : HasRankRaw P x) : ∃ a : Acc (CutR CallS) {P}, a.rank = ω^x := by
  obtain ⟨a,e⟩ := cut_call {P} fun Q m => by rw [Multiset.mem_singleton.mp m]; exact h
  exact ⟨a,by rw [e,psum,Multiset.map_singleton,msum_one,rkT_eq r]⟩

/-- **All rules count more**: the rank is at most the rank by all steps. -/
theorem rk_le_all (r : HasRankRaw P x) : x ≤ accR (StepR rawStep) P := by
  induction r with
  | zero _ => exact zero_le
  | del c r ih => exact ih.trans (accR_lt (raw_calls_accessible (.del c r)) ⟨0,by simp [rawStep,c]⟩).le
  | succ c r ih => exact Order.add_one_le_iff.mpr (ih.trans_lt (accR_lt (raw_calls_accessible (.succ c r)) ⟨0,by simp [rawStep,c]⟩))
  | lim f q c m s ih => exact Ordinal.iSup_le fun n => (ih n).trans (accR_lt (raw_calls_accessible (.lim f q c m s)) ⟨n,by simp only [rawStep,c]; exact m n⟩).le
  | trans c m r ih => exact ih.trans (accR_lt (raw_calls_accessible (.trans c m r)) ⟨0,by simp [rawStep,c,m]⟩).le

/-! ## Names -/

namespace CNam
/-- The natural sum of a list of names. -/
def nsumL (l : List CNam) : CNam := l.foldr nsum 0
theorem ord_nsumL (l : List CNam) : (nsumL l).ord = fsum ord l := by
  induction l with
  | nil => exact ord_zero
  | cons a l ih => rw [nsumL,List.foldr_cons,ord_nsum,← nsumL,ih,fsum_cons]
end CNam
open CNam

/-- **Two tapes of the chain cones: the rank of the pair is the name `nsum`**, and `tapeC` of it is one tape with this rank. -/
theorem pair_name {a b : CNam} (p : Reaches (family epsStep i) P) (q : Reaches (family epsStep j) Q) (r : HasRankRaw P a.ord) (s : HasRankRaw Q b.ord) :
    ∃ h : Acc (PairR CallS CallS) (P,Q), h.rank = (nsum a b).ord ∧ HasRankRaw (tapeC (nsum a b)) h.rank := by
  obtain ⟨h,e⟩ := pair_call ((rootAt epsilon_jump i).1.reached p) ((rootAt epsilon_jump j).1.reached q) r s
  rw [← ord_nsum] at e
  exact ⟨h,e,by rw [e]; exact tapeC_rank _⟩

/-- **Multisets of tapes with ranks below the height**: the rank of the multiset is the rank of one tape of `OrdK`. The name exists; no program is given for it. -/
theorem cut_name (m : Multiset Pat) (h : ∀ P ∈ m, Root P ∧ rkT P < height εF) :
    ∃ (a : Acc (CutR CallS) m) (u : CNam), a.rank = u.ord ∧ HasRankRaw (tapeC u) a.rank := by
  obtain ⟨a,e⟩ := cut_call m fun P i => (h P i).1
  have l : psum rkT m < height εF := by
    rw [← height_pow]
    refine msum_lt_pow _ _ fun x i => ?_
    obtain ⟨P,w,rfl⟩ := Multiset.mem_map.mp i
    exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (h P w).2
  obtain ⟨u,hu⟩ := ord_onto l
  exact ⟨a,u,by rw [e,hu],by rw [e,← hu]; exact tapeC_rank u⟩

/-- **With finite ranks it is computed**: a tape of rank `k` counts `ω^k`. -/
theorem cut_powW (l : List (Pat × ℕ)) (h : ∀ p ∈ l, Root p.1 ∧ HasRankRaw p.1 (p.2 : O)) :
    ∃ a : Acc (CutR CallS) ((l.map Prod.fst : List Pat) : Multiset Pat), a.rank = (nsumL (l.map fun p => powW p.2)).ord := by
  obtain ⟨a,e⟩ := cut_call ((l.map Prod.fst : List Pat) : Multiset Pat) fun P m => by
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp m); exact (h p i).1
  refine ⟨a,e.trans ?_⟩
  rw [ord_nsumL,psum,fsum,Multiset.map_coe,Multiset.map_coe,List.map_map,List.map_map]
  congr 2
  refine List.map_congr_left fun p i => ?_
  simp only [Function.comp,rkT_eq (h p i).2,ord_powW,opow_natCast]

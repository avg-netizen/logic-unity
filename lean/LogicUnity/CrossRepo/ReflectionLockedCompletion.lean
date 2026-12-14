import LogicUnity.CrossRepo.ReflectionCertificatesClean

/-! A completion-free rank theorem that permits suitable high rows.
The certificate itself forces their completion gaps to be empty
through every *literal* call. This removes the Clean shape ban,
not the problem of certifying arbitrary moving gaps. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves RawTransientClosure
open RawStableCopy RawStableFrontier RawPersistentPrefix RawAffineTransient

def Mild (r : Row × ℕ) : Prop :=
  (∃ i j, r = ([0,1,2,i,j],2)) ∨
    (∃ p i j, 3 ≤ p ∧ r = ([0,1,2,p,i,j],3)) ∨ 3 ≤ hd r

def MildTape (P : Pat) : Prop :=
  ∀ r ∈ P, 3 ≤ fromEnd r.1 2 → Mild r

theorem mild_pre {P Q : Pat} (c : MildTape Q) (pre : P <+: Q) : MildTape P :=
  fun r hr => c r (pre.subset hr)

private theorem mild_app {P B : Pat} (c : MildTape P) (other : ∀ r ∈ B, Mild r) :
    MildTape (P ++ B) := by
  intro r hr own
  rcases List.mem_append.mp hr with h | h
  · exact c _ h own
  · exact other _ h

private theorem mild_tail {P B : Pat} (v : Valid (P ++ B)) (c : MildTape (P ++ B))
    (base : 2 ≤ P.length) : ∀ r ∈ B, Mild r := by
  intro r hr
  apply c _ (List.mem_append_right _ hr)
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  have e := (v.rows (P.length+i) (by simp [hi])).own
  rw [List.getElem_append_right (by omega)] at e
  simp only [Nat.add_sub_cancel_left] at e
  omega

private theorem mild_rename {n m : ℕ} {D : ℕ → Prop} {f : ℕ → ℕ}
    (F : Ren n m D f) {r : Row × ℕ} (nice : Mild r) (support : ∀ x ∈ r.1, D x) :
    Mild (mapRow f r) := by
  rcases nice with ⟨i,j,rfl⟩ | ⟨p,i,j,h,rfl⟩ | high
  · exact .inl ⟨f i,f j,by simp [mapRow,F.fix]⟩
  · exact .inr (.inl ⟨f p,f i,f j,F.big (support _ (by simp)) h,by simp [mapRow,F.fix]⟩)
  · have present : D (hd r) := by
      unfold hd at *
      cases e : r.1 with
      | nil => simp [e] at high
      | cons a l => exact support a (by simp [e])
    exact .inr (.inr (by rw [F.head]; exact F.big present high))

private theorem mild_copied {Z : Pat} {r : Row × ℕ} (v : Valid (Z++[r]))
    (c : MildTape Z) (big : 3 ≤ hd r) (fit : Fits r (spanRows Z r)) :
    MildTape (Z++(spanRows Z r).map (mapRow (act r))) := by
  have t := rowAt_last v
  have low : 3 ≤ cutLo r := big.trans (head_le_cut t.increasing t.step_fits)
  have vz : Valid Z := by
    have bd := cuts t
    simpa using v.dropLast (by simp; omega)
  apply mild_app c
  intro q hq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
  have hn : Mild u := by
    apply c _ (sub_span hu)
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j,e⟩ := span_get i hi
    rw [e,(vz.rows _ j).own]
    omega
  exact mild_rename (act_ren t big) hn (fit.dom u hu)

private theorem mild_blocks {H B : Pat} (c : MildTape (H++B)) (v : Valid (H++B))
    {a : ℕ} (a3 : 3≤a) (addr : H.length+1=a) (k : ℕ) :
    MildTape (H++RawTransientClosure.copies a B k) := by
  have cb := mild_tail v c (by omega)
  apply mild_app (mild_pre c (List.prefix_append ..))
  induction k with
  | zero => simp [RawTransientClosure.copies]
  | succ k ih =>
    intro t ht
    rcases List.mem_append.mp ht with earlier | new
    · exact ih _ earlier
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp new
      exact mild_rename (shift_ren a3 _) (cb u hu) (fun _ _ => trivial)

variable {Ω : Type*} [LinearOrder Ω]

/-- Suitable active facts explicitly forbid a point strictly between
their two completion pins. Other active facts need no such axiom. -/
structure LockedSys extends Sys Ω where
  locked : ∀ (xs : List Ω) (l : ℕ), Act xs l → xs.length = 2*l+1 → 2 ≤ l →
    ∀ lo hi, xs[l-1]? = some lo → xs[l]? = some hi →
    ¬ ∃ x, lo < x ∧ x < hi

private theorem gap_adjacent (S : LockedSys (Ω := Ω)) {P : Pat} {θ : ℕ → Ω}
    (c : Cert S.toSys P θ) {r : Row × ℕ} {i : ℕ} (row : RowAt i r)
    (suit : suitable r.1 = true) (active : S.Act (r.1.map θ) r.2) (owner : i ≤ P.length) :
    gapHi r = gapLo r + 1 := by
  obtain ⟨size,l2⟩ := suitable_size row suit
  have bounds := gap_bounds row suit
  have left : (r.1.map θ)[r.2-1]? = some (θ (gapLo r)) := by
    have b : r.2-1 < r.1.length := by omega
    rw [List.getElem?_map,List.getElem?_eq_getElem b]
    rw [gapLo,List.getD_eq_getElem _ _ b]; rfl
  have right : (r.1.map θ)[r.2]? = some (θ (gapHi r)) := by
    have b : r.2 < r.1.length := by omega
    rw [List.getElem?_map,List.getElem?_eq_getElem b]
    rw [gapHi,List.getD_eq_getElem _ _ b]; rfl
  have locked := S.locked _ _ active (by simpa using size) l2 _ _ left right
  by_contra ne
  have middle : gapLo r + 1 < gapHi r := by have := bounds.1; omega
  exact locked ⟨θ (gapLo r+1),
    c.mono _ _ (by omega) (by have := bounds.2.1; omega),
    c.mono _ _ middle (by have := bounds.2.1; omega)⟩

theorem stable_of_locked (S : LockedSys (Ω := Ω)) {P : Pat} {θ : ℕ → Ω}
    (v : Valid P) (m : MildTape P) (c : Cert S.toSys P θ) : Stable P := by
  intro D r hr suit
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hr
  have row : RowAt (i+1) r := eq ▸ v.rows i hi
  have big := suitable_after_base v hi (eq.symm ▸ suit)
  have shape := m r hr (by rw [row.own]; omega)
  have bounds := gap_bounds row suit
  apply triv_of_predecessor bounds.1
  have adj : gapHi r = gapLo r + 1 := by
    rcases shape with ⟨a,b,rfl⟩ | ⟨p,a,b,pp,rfl⟩ | active
    · rfl
    · simp [suitable] at suit
    · exact gap_adjacent S c row suit ((c.rows _ hr).1 active) (by omega)
  have fit : gapHi r ≤ P.length := by have := bounds.2.1; omega
  have down := predecessor_lt v (by have := bounds.1; omega) fit
  have pre : predecessor (P++D) (gapHi r) = predecessor P (gapHi r) := by
    unfold predecessor
    rw [List.getD_append _ _ _ _ (by have := bounds.1; omega)]
  rw [pre]
  omega

/-- The ordinary raw rank exists without the high-suitable shape ban.
The interior gap is locked by the noncanonical system; numerical
adjacency is a consequence of the current certificate, not assumed
in the raw recursion. -/
theorem ranked_of_locked [WellFoundedLT Ω] (S : LockedSys (Ω := Ω))
    {P : Pat} {θ : ℕ → Ω} (v : Valid P) (m : MildTape P) (c : Cert S.toSys P θ) :
    Ranked P := by
  apply (ranked_iff_acc v).mpr
  suffices H : ∀ cap : Ω, ∀ P θ, θ (P.length+1) = cap → Valid P → MildTape P →
      Cert S.toSys P θ → Acc (StepR rawStep) P from H _ P θ rfl v m c
  intro cap
  induction cap using WellFoundedLT.induction with
  | ind cap ih =>
  intro P θ top v mild cert
  refine Acc.intro P ?_
  rintro Q ⟨k,go⟩
  have vQ := raw_call_valid v go
  have size : 2<P.length := by
    by_contra! h
    have e : P.length=2 := by have := v.base_len; omega
    exact step_zero (by simp [Raw.case,e]) go
  suffices next : MildTape Q ∧ ∃ θ', Cert S.toSys Q θ' ∧
      θ' (Q.length+1)<θ (P.length+1) by
    obtain ⟨mQ,θ',cQ,lower⟩ := next
    exact ih _ (top ▸ lower) Q θ' rfl vQ mQ cQ
  cases tag : Raw.case P with
  | zero => exact (step_zero tag go).elim
  | del =>
    rw [step_del tag go]
    exact ⟨mild_pre mild (List.dropLast_prefix P),θ,cert_dropLast cert (by omega)⟩
  | successor =>
    rw [step_succ tag go]
    exact ⟨mild_pre mild (List.dropLast_prefix P),θ,cert_dropLast cert (by omega)⟩
  | limit =>
    obtain ⟨Y,a,rfl,pa,fit⟩ := limit_node v tag
    rw [node_step v pa fit] at go
    cases go
    have yv : Valid Y := by simpa using v.dropLast size
    have ym : MildTape Y := mild_pre mild (List.prefix_append ..)
    have s := List.take_append_drop (a-1) Y
    have len : (Y.take (a-1)).length+1=a := by rw [List.length_take]; omega
    refine ⟨mild_blocks (s.symm ▸ ym) (s.symm ▸ yv) pa len _,?_⟩
    have two : 2 ^ (k+1) = (2 ^ (k+1)-1)+1 := by
      have := Nat.one_le_two_pow (n := k+1)
      omega
    obtain ⟨θ',c',inv⟩ := cert_copies S.toSys v pa fit cert (2^(k+1)-1)
    rw [← two] at c'
    refine ⟨θ',c',?_⟩
    have lenQ : (Y.take (a-1) ++ RawTransientClosure.copies a (Y.drop (a-1)) (2^(k+1))).length+1 =
        a+(Y.length+1-a)*(2^(k+1)-1)+(Y.length+1-a) := by
      simp only [List.length_append,List.length_take,copies_len,List.length_drop]
      rw [show min (a-1) Y.length=a-1 by omega,
        show Y.length-(a-1)=Y.length+1-a by omega]
      conv_lhs => rw [two,Nat.mul_succ]
      omega
    rw [lenQ,inv _ le_rfl]
    exact cert.mono _ _ (by simp; omega) (by simp)
  | M =>
    have actMove : M P = some Q :=
      (show k=0 ∧ M P=some Q by simpa [rawStep,tag] using go).2
    rcases nil_or_last P with rfl | ⟨Z,r,rfl⟩
    · simp at size
    have vz : Valid Z := by simpa using v.dropLast size
    have t := rowAt_last v
    have high : 3 ≤ hd r := by
      rcases mild r (by simp) (by rw [t.own]; have := vz.base_len; omega) with
        ⟨i,j,rfl⟩ | ⟨p,i,j,pp,rfl⟩ | good
      · exact ((root_case vz.starts).1 tag).elim
      · unfold Raw.case at tag
        rw [kind_concat (by have := vz.base_len; omega)] at tag
        simp at tag
        split_ifs at tag
      · exact good
    have existsCopy : copied (Z++[r]) ≠ none := by
      intro no
      unfold Raw.case at tag
      rw [if_neg size.ne',if_pos no] at tag
      contradiction
    have fit := fits_of_copy v high existsCopy
    have copy := copied_of_fits v high fit
    have validCopy := copied_valid v copy
    have mildCopy := mild_copied v (mild_pre mild (List.prefix_append ..)) high fit
    obtain ⟨θ',c',lower⟩ := cert_copied S.toSys v copy (fun r' hr' => by
      rw [List.getLast?_concat] at hr'
      exact Option.some.inj hr' ▸ high) cert
    have stable := stable_of_locked S validCopy mildCopy c'
    have justCopy := M_of_triv copy (by simpa only [List.append_nil] using stable [])
    have same := Option.some.inj (justCopy.symm.trans actMove)
    cases same
    exact ⟨mildCopy,θ',c',lower⟩

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.stable_of_locked
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.ranked_of_locked

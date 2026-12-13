import LogicUnity.Lanes.AstraA8.HistoryFreshMovingReceiverStem

/-! A non-earlier relay of any width can only use the
original named inputs between its old head and source.
This bounds its arity before or after arbitrary sparse
placement; it is not a bound on raw tape length. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {q t : R} {n m : ℕ}

private theorem getElm_lt_iff {L : List ℕ} (ord : L.Pairwise (·<·))
    {i j : ℕ} (hi : i<L.length) (hj : j<L.length) : L[i]<L[j] ↔ i<j := by
  have lt := List.pairwise_iff_getElem.mp ord
  refine ⟨fun h=>?_,lt i j hi hj⟩
  rcases lt_trichotomy i j with l|e|g
  · exact l
  · subst j; omega
  exact ((lt j i hj hi g).not_ge h.le).elim

private theorem named_of_support (row : RowAt n q) {x : ℕ}
    (a : hd q≤x) (b : x<cutLo q) (d : Dom q x) : x∈inputs q := by
  obtain ⟨_,go⟩ := d b
  have shape := ((dispatch row).mp go).1.2
  exact (shape.resolve_left (not_lt.mpr a)).resolve_right b.not_ge

private theorem head_of_shape (fit : t.2+2≤t.1.length) : hd t∈t.1 := by
  unfold hd
  rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

private theorem source_of_shape (fit : t.2+2≤t.1.length) (len : 3≤t.1.length) :
    src t∈t.1 := by
  unfold src cutLo fromEnd
  split <;> rw [List.getD_eq_getElem _ _ (by omega)] <;> exact List.getElem_mem _

private theorem admissible_input_bounds (inc : List.Pairwise (·<·) t.1)
    (fit : t.2+2≤t.1.length) {x : ℕ} (mem : x∈inputs t) :
    hd t≤x ∧ x<cutLo t := by
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem mem
  have jA : j<arity t := jl.trans_le (by simp [inputs])
  have jT : j<t.1.length := by unfold arity at jA;omega
  have kT : arity t<t.1.length := by unfold arity;omega
  have p0 : 0<t.1.length := by omega
  have ord := List.pairwise_iff_getElem.mp inc
  unfold inputs hd cutLo fromEnd
  rw [List.getElem_take,head_getD,List.getD_eq_getElem _ _ p0]
  change t.1[0]≤t.1[j] ∧ t.1[j]<t.1.getD (arity t) 0
  rw [List.getD_eq_getElem _ _ kT]
  refine ⟨?_,ord j (arity t) jT kT jA⟩
  rcases (Nat.zero_le j).eq_or_lt with rfl|lo
  · exact le_rfl
  exact (ord 0 j p0 jT lo).le

/-- In any supported moving external relay which
does not have an earlier head, the entire old input
list embeds into the half-open interval between its
head and its source in the caller's named input list.
This refines strict arity descent by its exact budget. -/
theorem non_earlier_relay_arity_interval (row : RowAt n q)
    (hi : 3≤hd q) (inc : List.Pairwise (·<·) t.1)
    (fits : t.2+2≤t.1.length) (len : 3≤t.1.length)
    (head : hd q≤hd t) (moving : hd t<src t) (old : src t<cutLo q)
    (support : ∀ x∈t.1,Dom q x) :
    ∃ a b, a<b ∧ b<arity q ∧ hd t=q.1.getD a 0 ∧ src t=q.1.getD b 0 ∧
      inputs t ⊆ ((inputs q).drop a).take (b-a) ∧ arity t≤b-a := by
  have hm := head_of_shape (t:=t) fits
  have sm := source_of_shape (t:=t) fits len
  have h := named_of_support row head (moving.trans old) (support _ hm)
  have s := named_of_support row (by omega) old (support _ sm)
  obtain ⟨a,aL,ea⟩ := List.getElem_of_mem h
  obtain ⟨b,bL,eb⟩ := List.getElem_of_mem s
  have ord : (inputs q).Pairwise (·<·) := row.increasing.sublist (List.take_sublist (arity q) q.1)
  have dim : (inputs q).length≤q.1.length := by
    rw [inputs,List.length_take];exact Nat.min_le_right ..
  have aT := aL.trans_le dim
  have bT := bL.trans_le dim
  have aB := (getElm_lt_iff (i:=a) (j:=b) ord aL bL).mp (by rwa [ea,eb])
  have bl : b<arity q := by rwa [(lengths row).1] at bL
  have atA : hd t=q.1.getD a 0 := by
    unfold inputs at ea
    rw [List.getElem_take] at ea
    rw [List.getD_eq_getElem _ _ aT]
    exact ea.symm
  have atB : src t=q.1.getD b 0 := by
    unfold inputs at eb
    rw [List.getElem_take] at eb
    rw [List.getD_eq_getElem _ _ bT]
    exact eb.symm
  have srcEq : src t=cutLo t := if_neg (by omega)
  have sub : inputs t ⊆ ((inputs q).drop a).take (b-a) := by
    intro x mx
    obtain ⟨lo,up⟩ := admissible_input_bounds inc fits mx
    rw [←srcEq] at up
    have z := named_of_support row (head.trans lo) (up.trans old)
      (support _ (List.mem_of_mem_take mx))
    obtain ⟨j,jl,ej⟩ := List.getElem_of_mem z
    have ja : a≤j := by
      by_contra! before
      have l := (getElm_lt_iff (i:=j) (j:=a) ord jl aL).mpr before
      rw [ej,ea] at l
      omega
    have jb := (getElm_lt_iff (i:=j) (j:=b) ord jl bL).mp (by rwa [ej,eb])
    have ix : j-a<(((inputs q).drop a).take (b-a)).length := by
      rw [List.length_take,List.length_drop]
      omega
    have ee : (((inputs q).drop a).take (b-a))[j-a]=(inputs q)[j] := by
      rw [List.getElem_take,List.getElem_drop]
      congr 1
      omega
    exact (ee.trans ej) ▸ List.getElem_mem ix
  have nd : (inputs t).Nodup :=
    (inc.sublist (List.take_sublist (arity t) t.1)).imp (fun h=>h.ne)
  have csub : (inputs t).toFinset⊆(((inputs q).drop a).take (b-a)).toFinset :=
    fun x mx=>List.mem_toFinset.mpr (sub (List.mem_toFinset.mp mx))
  have card := Finset.card_le_card csub
  rw [List.toFinset_card_of_nodup nd] at card
  have m := card.trans (List.toFinset_card_le _)
  have len : (inputs t).length=arity t := by
    rw [inputs,List.length_take,Nat.min_eq_left (by unfold arity;omega)]
  rw [len,List.length_take] at m
  exact ⟨a,b,aB,bl,atA,atB,sub,m.trans (Nat.min_le_left ..)⟩

/-- Width-independent alternative for a moving old
read. The non-earlier alternative strictly loses
arity, even if address gaps are stretched. -/
theorem earlier_head_or_arity_loss (row : RowAt n q)
    (hi : 3≤hd q) (inc : List.Pairwise (·<·) t.1)
    (fits : t.2+2≤t.1.length) (len : 3≤t.1.length)
    (moving : hd t<src t) (old : src t<cutLo q)
    (support : ∀ x∈t.1,Dom q x) :
    (hd t<hd q ∧ act q (hd t)=hd t) ∨ arity t<arity q := by
  by_cases before : hd t<hd q
  · exact .inl ⟨before,Loose.fix row before⟩
  obtain ⟨a,b,_,bl,_,_,_,bound⟩ := non_earlier_relay_arity_interval row hi inc fits len
    (by omega) moving old support
  exact .inr (bound.trans_lt (Nat.sub_le _ _ |>.trans_lt bl))

/-- Applied to the sparse exit callback itself:
validity of the *actual* terminal suffices. Its
native increasing row and moving source are pulled
back from the supported names. Thus arbitrary
internal reminting or compressing unused names does
not evade the arity loss. -/
theorem sparse_external_exit_earlier_or_arity {Γ : List ℕ} {C : Pat} {g : ℕ→ℕ}
    (row : RowAt (n+1) q) (hi : 3≤hd q) (hName : hd q∈Γ)
    (support : OnRows (Dom q) (C++[t]))
    (move : SparseMove Γ (n+1) ((C++[t]).map (mapRow (act q))) g)
    (actual : RowAt m (mapRow (g∘act q) t))
    (moving : hd (mapRow (g∘act q) t)<src (mapRow (g∘act q) t))
    (old : src t<cutLo q) :
    hd (mapRow (g∘act q) t)<g (hd q) ∨ arity (mapRow (g∘act q) t)<arity q := by
  have pin : g (n+1)-1+1=g (n+1) := by
    have := move.nonshrinking
    omega
  have F := move.ren_comp pin (act_ren row hi)
  have dh := mapped_keep (Γ:=Γ) (n:=n) (f:=act q) support
  have on : ∀ x∈t.1,Keep Γ n (C++[t]) (Dom q) (act q) x :=
    dh _ (by simp)
  have inc := actual.increasing
  change List.Pairwise (·<·) (t.1.map (g∘act q)) at inc
  rw [List.pairwise_map] at inc
  have ord : List.Pairwise (·<·) t.1 := by
    apply inc.imp_of_mem
    intro x y hx hy l
    exact (F.cmp (on _ hx) (on _ hy)).mp l
  have sz := actual.nontrivial
  have fits := actual.step_fits
  simp only [mapRow,List.length_map] at sz fits
  have h := on _ (head_of_shape fits)
  have s := on _ (source_of_shape fits sz)
  rw [F.head,F.src _ h] at moving
  have lt := (F.cmp h s).mp moving
  rcases earlier_head_or_arity_loss row hi ord fits sz lt old (support _ (by simp)) with
    ⟨earlier,fixed⟩|loss
  · apply Or.inl
    rw [F.head]
    change g (act q (hd t))<g (hd q)
    rw [fixed]
    exact move.lt (fixed ▸ h.2) (.inr (.inl hName)) earlier
  exact .inr (by simpa only [arity,mapRow,List.length_map] using loss)

#print axioms non_earlier_relay_arity_interval
#print axioms sparse_external_exit_earlier_or_arity

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

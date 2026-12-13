import LogicUnity.Lanes.AstraA8.HistorySelfReadPlacement

/-! Reading a donor slice does not use the ambient saved-world
placement on coordinates internal to the slice. It uses their
offsets, then emits them at the new owners. Compare those offsets
rather than comparing ambient renamings of old donor rows. -/
namespace LogicUnity.Lanes.AstraA8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder Wide
variable {n m : ℕ} {L : ℕ→Prop} {f : ℕ→ℕ} {r : R}

def readPlace (r : R) (f : ℕ→ℕ) (x : ℕ) : ℕ :=
  if x<cutLo r then f x else f (cutLo r)+(x-cutLo r)

theorem Ren.act_below_read (F : Ren n m L f) {i j x : ℕ}
    (native : RowAt i r) (receiving : RowAt j (mapRow f r))
    (names : ∀ y∈r.1,L y) (marked : L x) (lo : x<cutLo r) (dom : Dom r x) :
    act (mapRow f r) (f x)=f (act r x) ∧ Dom (mapRow f r) (f x) := by
  obtain ⟨z,go⟩ := dom lo
  have lowM : f x<cutLo (mapRow f r) := by
    change f x<fromEnd (r.1.map f) (r.2+2)
    rw [F.last]
    exact F.lt marked (names _ (end_mem (by omega) native.step_fits)) lo
  have hi := (cuts native).1
  have shi := (cuts receiving).1
  have h : (r.1.map f).headD 0=f (r.1.headD 0) := F.head r
  have named : f x∈r.1.map f ↔ x∈r.1 := by
    refine ⟨fun e=>?_,List.mem_map_of_mem⟩
    obtain ⟨y,hy,e⟩ := List.mem_map.mp e
    rcases lt_trichotomy y x with a|a|a
    · exact absurd e (F.lt (names _ hy) marked a).ne
    · rwa [←a]
    exact absurd e (F.lt marked (names _ hy) a).ne'
  have smaller : f x<f (r.1.headD 0) ↔ x<r.1.headD 0 :=
    F.cmp marked (names _ (head_mem native))
  have a : apEntry (r.1.map f) r.2 (f x)=(apEntry r.1 r.2 x).map f := by
    unfold apEntry
    -- Crossing either upper cut is impossible below its lower cut.
    erw [if_neg (show ¬cutHi r<x by omega),
      if_neg (show ¬cutHi (mapRow f r)<f x by omega)]
    simp only [h,smaller,if_pos (show x<fromEnd r.1 (r.2+2) from lo),
      if_pos (show f x<fromEnd (r.1.map f) (r.2+2) from lowM),
      named,F.idx marked r.1 names,F.get]
    split_ifs <;> rfl
  rw [go] at a
  exact ⟨(act_eq receiving a).trans (congrArg f (act_eq native go).symm),fun _=>⟨_,a⟩⟩

theorem Ren.act_readPlace (F : Ren n m L f) {i : ℕ}
    (native : RowAt i r) (receiving : RowAt (i+(m-n)) (mapRow f r))
    (newOwner : n < i) (names : ∀ y∈r.1,L y) {x : ℕ}
    (lowNames : x<cutLo r → L x) (fit : Dom r x) :
    act (mapRow f r) (readPlace r f x)=f (act r x) := by
  by_cases before : x<cutLo r
  · rw [readPlace,if_pos before]
    exact (F.act_below_read native receiving names (lowNames before) before fit).1
  have eq : cutLo (mapRow f r)=f (cutLo r) := F.last _ _
  have le := F.le
  have b := (cuts native).2
  unfold readPlace
  rw [if_neg before]
  unfold act
  rw [eq,if_neg before,if_neg (by omega),native.own,receiving.own,
    F.shift (x+(i-cutLo r)) (by omega)]
  have b₂ := (cuts receiving).1.le.trans (cuts receiving).2
  rw [eq] at b₂
  have hc : cutLo r ≤ i := (cuts native).1.le.trans b
  omega

end LogicUnity.Lanes.AstraA8

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {H K V : Pat} {r : R} {f : ℕ→ℕ}

private theorem map_relative_ordinary_output
    (F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f)
    (v : Valid (H++V++[r])) (w : Valid (K++V.map (mapRow f)++[mapRow f r]))
    (fit : Fits r (spanRows (H++V) r))
    (low : ∀ t∈spanRows (H++V) r,∀ x∈t.1,x<cutLo r → Names Γ (H.length+1) (V++[r]) x) :
    ((spanRows (H++V) r).map (mapRow (readPlace r f))).map (mapRow (act (mapRow f r)))=
      ((spanRows (H++V) r).map (mapRow (act r))).map (mapRow f) := by
  have names : OnRows (Names Γ (H.length+1) (V++[r])) (V++[r]) :=
    fun t m x mx=>.inr (.inr (.inr ⟨t,m,mx⟩))
  have rn := rowAt_last v
  have rk := rowAt_last w
  have len : (K++V.map (mapRow f)).length+1=(H++V).length+1+(K.length-H.length) := by
    simp only [List.length_append,List.length_map]
    have := F.le
    omega
  rw [len] at rk
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro t m
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x mx
  exact F.act_readPlace rn rk (by rw [List.length_append];omega) (names r (by simp))
    (low t m x mx) (fit.dom t m x mx)

theorem read_relative_copy_align
    (F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f)
    (v : Valid (H++V++[r])) (w : Valid (K++V.map (mapRow f)++[mapRow f r]))
    (fit : Fits r (spanRows (H++V) r))
    (low : ∀ t∈spanRows (H++V) r,∀ x∈t.1,x<cutLo r → Names Γ (H.length+1) (V++[r]) x)
    (matchRead : spanRows (K++V.map (mapRow f)) (mapRow f r)=
        (spanRows (H++V) r).map (mapRow (readPlace r f))) :
    (spanRows (K++V.map (mapRow f)) (mapRow f r)).map (mapRow (act (mapRow f r)))=
      ((spanRows (H++V) r).map (mapRow (act r))).map (mapRow f) := by
  rw [matchRead]
  exact map_relative_ordinary_output F v w fit low

private theorem list_eq_of_marked_map {α β : Type} {l₁ l₂ : List α} {g : α→β}
    (e : l₁.map g=l₂.map g)
    (inj : ∀ x∈l₁,∀ y∈l₂,g x=g y → x=y) : l₁=l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at e
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at e
      rw [inj x (by simp) y (by simp) e.1,
        ih e.2 (fun a ma b mb h=>inj a (List.mem_cons_of_mem _ ma) b (List.mem_cons_of_mem _ mb) h)]

private theorem mapRow_inj_of_domains {q u t : R} {i : ℕ} (row : RowAt i q)
    (high : 3≤hd q) (dt : ∀ x∈t.1,Dom q x) (du : ∀ x∈u.1,Dom q x)
    (e : mapRow (act q) t=mapRow (act q) u) : t=u := by
  have F := act_ren row high
  simp only [mapRow,Prod.mk.injEq] at e
  refine Prod.ext (list_eq_of_marked_map e.1 ?_) e.2
  intro x a y b eq
  rcases lt_trichotomy x y with lt|same|gt
  · exact absurd eq (F.lt (dt x a) (du y b) lt).ne
  · exact same
  exact absurd eq (F.lt (du y b) (dt x a) gt).ne'

/-- For fitted high reads, relative-slice equality is not
just sufficient for the two ordinary outputs to align.
It is exact: the partial copy is injective on its domain. -/
theorem read_relative_copy_align_iff
    (F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f)
    (v : Valid (H++V++[r])) (w : Valid (K++V.map (mapRow f)++[mapRow f r]))
    (fit : Fits r (spanRows (H++V) r))
    (low : ∀ t∈spanRows (H++V) r,∀ x∈t.1,x<cutLo r → Names Γ (H.length+1) (V++[r]) x)
    (big : 3≤hd r)
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r))) :
    ((spanRows (K++V.map (mapRow f)) (mapRow f r)).map (mapRow (act (mapRow f r)))=
      ((spanRows (H++V) r).map (mapRow (act r))).map (mapRow f)) ↔
    spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow (readPlace r f)) := by
  refine ⟨fun e=>?_,read_relative_copy_align F v w fit low⟩
  rw [← map_relative_ordinary_output F v w fit low] at e
  apply list_eq_of_marked_map e
  intro x mx y my exy
  have rn := rowAt_last v
  have rk := rowAt_last w
  have named : ∀ x∈r.1,Names Γ (H.length+1) (V++[r]) x :=
    fun x mx=>.inr (.inr (.inr ⟨r,by simp,mx⟩))
  have bigK : 3≤hd (mapRow f r) := by
    rw [F.head]
    exact F.big (named _ (head_mem rn)) big
  apply mapRow_inj_of_domains rk bigK (targetFits.dom _ mx) _ exy
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp my
  intro z mz
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mz
  by_cases before : u<cutLo r
  · rw [readPlace,if_pos before]
    exact (F.act_below_read rn rk named (low t mt u mu before) before (fit.dom _ mt _ mu)).2
  rw [readPlace,if_neg before]
  intro impossible
  have eq : cutLo (mapRow f r)=f (cutLo r) := F.last _ _
  omega

theorem read_relative_output_supported
    (F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f)
    (v : Valid (H++V++[r]))
    (fit : Fits r (spanRows (H++V) r))
    (low : ∀ t∈spanRows (H++V) r,∀ x∈t.1,x<cutLo r → Names Γ (H.length+1) (V++[r]) x) :
    OnRows (Names Γ (H.length+1) (V++[r]))
      (V++(spanRows (H++V) r).map (mapRow (act r))) := by
  have on : OnRows (Names Γ (H.length+1) (V++[r])) (V++[r]) :=
    fun t m x mx=>.inr (.inr (.inr ⟨t,m,mx⟩))
  intro t m x mx
  rcases List.mem_append.mp m with old|copy
  · exact on t (List.mem_append_left _ old) x mx
  obtain ⟨t,rd,rfl⟩ := List.mem_map.mp copy
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
  by_cases b : y<cutLo r
  · exact supported_act_image F v (on r (by simp)) (low t rd y my b) (fit.dom _ rd _ my)
  apply F.high
  unfold act
  rw [if_neg b,(rowAt_last v).own,List.length_append]
  omega

/-- A paid head and cut already support every actually needed
below-cut donor entry, even if the full slice is not marked. -/
theorem Real.read_relative_low_names {Accept : Pat→Prop}
    (old : Real Accept Γ H) (v : Valid (H++V++[r]))
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r)
    (fit : Fits r (spanRows (H++V) r)) :
    ∀ t∈spanRows (H++V) r,∀ x∈t.1,x<cutLo r → Names Γ (H.length+1) (V++[r]) x := by
  intro t mt x mx lx
  by_cases small : x≤2
  · exact .inl small
  by_cases stays : x<hd r
  · exact .inr (.inl (old.fixed_name_in_old_read_paid head cut moving clear mt mx (by omega) stays))
  obtain ⟨z,e⟩ := fit.dom t mt x mx lx
  have upper := (cuts (rowAt_last v)).1
  unfold apEntry at e
  erw [if_neg (show ¬cutHi r<x by omega),
    if_neg (show ¬x<r.1.headD 0 from stays),
    if_pos (show x<fromEnd r.1 (r.2+2) from lx)] at e
  split at e
  · rename_i hit
    exact .inr (.inr (.inr ⟨r,by simp,hit⟩))
  contradiction

/-- A mismatched ambient donor placement is not by itself a
rank obstruction. If the actual read matches in relative
coordinates, an unranked child still forces an older source
debt and all below-cut support is supplied by the paid saves. -/
theorem Real.clean_relative_debt_older_target
    (old : Real Unbounded.Tape Γ H) {Y : Pat}
    (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Unbounded.Tape (Γ.map f) K)
    (minimum : NativeMinimalIn Unbounded.Tape H Γ (H.length+1) (V++[r]))
    (v : Unbounded.Tape (H++V++[r]))
    (w : Unbounded.Tape (K++V.map (mapRow f)++[mapRow f r]))
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r))
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (matchRead : spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow (readPlace r f)))
    (call : StepR rawStep Y (K++V.map (mapRow f)++[mapRow f r])) (bad : ¬A Y) :
    ∃ t∈spanRows (H++V) r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
      act r (src t)≤H.length ∧ act r (src t)∉Γ ∧ ∀ k∈Γ,k<act r (src t) := by
  have F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  have low := old.read_relative_low_names v.1 clear head cut moving fit
  exact old.clean_aligned_debt_older_target move pin recv minimum v w clear head cut moving big
    fit targetFits (read_relative_copy_align F v.1 w.1 fit low matchRead)
    (read_relative_output_supported F v.1 fit low) call bad

#print axioms read_relative_copy_align
#print axioms read_relative_output_supported
#print axioms Real.clean_relative_debt_older_target
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

import LogicUnity.Lanes.AstraA8.HistoryPaidBoundary

/-! A support-cleared receiver suffix can fail its world test only by an
external exit from one of its original moving donor rows. Its source has
already been saved below the cut being certified. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {W Z : Pat} {r : R} {p : ℕ} {g : ℕ→ℕ}

def Suffix (W : Pat) (p : ℕ) := W.drop (p-1)

/-- Unlike a new missing target, this failure enters through an existing
saved source. The donor row is located in the literal suffix being tested. -/
structure SuffixExit (Γ : List ℕ) (W : Pat) (p : ℕ) (g : ℕ→ℕ) (Z : Pat) (r : R) : Prop where
  move : Move p g
  obstruction : Obstruction (Γ.map g) Z r
  horizon : Horizon (Γ.map g) r
  boundary : g p≤Z.length+1
  native : ExitTrace (W.take (p-1)) (Suffix W p) (p-1) id g Z r
  donor : ∃ t∈Suffix W p, src t∈Γ ∧ src t<p ∧ 3≤hd t ∧ hd t<src t ∧
    src r=g (src t) ∧ hd r=g (hd t) ∧ r.1.length=t.1.length

theorem suffix_exit (s : Six W) (rank : A W) (lo : 3≤p) (le : p≤W.length+1)
    (old : ∀ x∈Γ, x<p) (clear : Clear Γ p (Suffix W p))
    (bad : ¬Block Γ p (Suffix W p)) : ∃ g Z r, SuffixExit Γ W p g Z r := by
  let H := W.take (p-1)
  let D := Suffix W p
  have len : H.length=p-1 := by unfold H;rw [List.length_take];omega
  have wrap : H++D=W := List.take_append_drop ..
  have starts : Raw.base<+:H := List.prefix_of_prefix_length_le s.1.starts
    (List.take_prefix ..) (by change 2≤H.length;omega)
  let L := fun x : ℕ => x≤2 ∨ p≤x ∨ ∃ t∈D, x∈t.1
  let E := fun (a b : ℕ) (σ : Stamp) => ∃ t∈D,
    src t=a ∧ hd t=b ∧ stamp t=σ ∧ (a≤2 ∨ a∈Γ) ∧ a<p
  have F : Ren H.length H.length L id :=
    ⟨by omega,le_rfl,fun _ h=>.inl h,by intros;rfl,fun _ h=>.inr (.inl (by omega)),
      by intros;simp,fun _ _ h=>h⟩
  have offr : Admitted Γ H.length L id := by
    rintro x (l|l|⟨t,m,h⟩) b
    · exact .inl l
    · omega
    rcases clear _ m _ h with low|done|large|free
    · exact .inl low
    · exact .inr (.inl done)
    · omega
    exact .inr (.inr free.1)
  have mark : Mark H.length L E D := by
    refine ⟨fun t m x h=>.inr (.inr ⟨t,m,h⟩),?_⟩
    intro t m exit
    obtain ⟨_,row⟩ := row_mem s.1 (by rw [←wrap];exact List.mem_append_right _ m)
    refine ⟨t,m,rfl,rfl,rfl,?_,by omega⟩
    rcases clear _ m _ (src_mem row) with low|done|high|free
    · exact .inl low
    · exact .inr done
    · omega
    exact (free.2 rfl).elim
  by_contra no
  apply bad
  have stop : TracedExits E Γ H.length H D L id := by
    rintro g mv Z r ctx f bound trace ext used ⟨a,b,σ,⟨t,mt,hs,hh,hw,paid,alt⟩,se,he,sz⟩
    norm_num only [id_eq] at se he
    have v : Move p g := by rwa [show H.length+1=p by omega] at mv
    have bnd : g p≤Z.length+1 := by rwa [show H.length+1=p by omega] at bound
    have h : Horizon (Γ.map g) r := by
      intro y my ly absent x mx
      obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mx
      by_contra! ge
      have below : y<g (H.length+1) := ge.trans_lt (v.mono (by have := old k mk;omega))
      obtain ⟨x,dx,l,eq⟩ := used y my below
      simp only [id_eq] at eq
      rcases offr _ dx l with small|saved|past
      · change x≤2 at small
        rw [←eq,v.fix x small] at ly
        omega
      · exact absent (eq ▸ List.mem_map_of_mem saved)
      exact ge.not_gt (eq ▸ v.mono (past _ mk))
    have savedA : a∈Γ := by
      rcases paid with small|saved
      · exact (no_base_exit (by rw [se,v.fix _ small];exact small) f.bad).elim
      exact saved
    have save : Saved (Γ.map g) r := by
      intro y my ly le
      by_contra miss
      have ge := h y my ly miss _ (List.mem_map_of_mem savedA)
      rw [se] at le
      omega
    have o : Obstruction (Γ.map g) Z r := ⟨ctx,save,f⟩
    obtain ⟨hi,up,_⟩ := o.moving
    rw [se,he] at up
    have bh : 3≤b := by
      by_contra! small
      rw [he,v.fix _ (by omega)] at hi;omega
    apply no
    rw [len] at trace
    exact ⟨g,Z,r,v,o,h,bnd,trace,t,mt,hs ▸ savedA,hs ▸ alt,hh ▸ bh,
      by rwa [hs,hh,←v.mono.lt_iff_lt],hs ▸ se,hh ▸ he,by rw [sz,←hw]; rfl⟩
  have safe : ∀ a b σ, E a b σ → L a → a≤H.length → id a≤2 ∨ id a∈Γ := by
    rintro a b σ ⟨_,_,_,_,_,paid,_⟩ _ _
    exact paid
  have cert := action_traced F starts (wrap.symm ▸ s.1) (wrap.symm ▸ s.2.1)
    (wrap.symm ▸ rank) mark offr safe stop
  have idMap : mapRow id=id := by funext t; simp [mapRow]
  simpa only [idMap,List.map_id,show H.length+1=p by omega] using cert

/-- A concrete failure of the support test: an external name is not
saved, and is either a source or buried behind an older save. -/
def NameDefect (Γ : List ℕ) (W : Pat) (p : ℕ) :=
  ∃ t∈Suffix W p, ∃ x∈t.1, 3≤x ∧ x<p ∧ x∉Γ ∧
    (x=src t ∨ ∃ y∈Γ, x≤y)

theorem name_defect_iff : NameDefect Γ W p ↔ ¬Clear Γ p (Suffix W p) := by
  unfold NameDefect Clear
  push Not
  constructor
  · rintro ⟨t,mt,x,mx,lo,hi,no,why⟩
    refine ⟨t,mt,x,mx,by omega,no,by omega,?_⟩
    intro free
    rcases why with src|⟨y,my,le⟩
    · exact src
    exact (le.not_gt (free _ my)).elim
  rintro ⟨t,mt,x,mx,lo,no,hi,why⟩
  refine ⟨t,mt,x,mx,by omega,by omega,no,?_⟩
  by_cases same : x=src t
  · exact .inl same
  right
  have a : ¬∀ k∈Γ,k<x := fun free=>same (why free)
  push Not at a
  exact a

def SuffixDefect (Γ : List ℕ) (W : Pat) (p : ℕ) :=
  NameDefect Γ W p ∨ ∃ g Z r, SuffixExit Γ W p g Z r

theorem suffix_defect (s : Six W) (rank : A W) (lo : 3≤p) (le : p≤W.length+1)
    (old : ∀ x∈Γ,x<p) (bad : ¬Block Γ p (Suffix W p)) : SuffixDefect Γ W p := by
  by_cases c : Clear Γ p (Suffix W p)
  · exact .inr (suffix_exit s rank lo le old c bad)
  exact .inl (name_defect_iff.mpr c)

/-- If the canonical receiver world fails, identify the first unpaid
cut and separate a syntactic support defect from a moving old-source exit.
The second cut is tested only after the earlier cut is certified. -/
theorem Obstruction.canonical_defect {q : R} (o : Obstruction Γ W q)
    (hz : Horizon Γ q) (m : Missing Γ W q) (bad : ¬Real (receiverWorld Γ q) W) :
    (q.2=3 ∧ cutHi q∉Γ ∧ SuffixDefect Γ W (cutHi q)) ∨
      (q.2=3 ∧ cutHi q∉Γ ∧ Real (cutHi q::Γ) W ∧ SuffixDefect (cutHi q::Γ) W (receiving q)) ∨
      ((q.2=3 → cutHi q∈Γ) ∧ SuffixDefect Γ W (receiving q)) := by
  have u := o.1
  have s := o.2.2.six
  have w := right_prefix u s
  have h := o.moving.1
  obtain ⟨width,cs⟩ := o.wide m
  have a := targetData u s o.2.1 h width (copyFits s h cs) (need_of_missing o hz m)
  have no := mt (o.sequential_iff_world m hz).mp bad
  by_cases extra : q.2=3 ∧ cutHi q∉Γ
  · obtain ⟨mem,lo,lt⟩ := step_three_upper (rowAt_last s.1) width extra.1 h
    have below := hz _ mem lo extra.2
    by_cases c : Block Γ (cutHi q) (Suffix W (cutHi q))
    · have past := (u.saveAbove w lo (lt.le.trans a.target_le) below).mpr c
      have old : ∀ x∈cutHi q::Γ,x<receiving q := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|mx
        · exact lt
        exact a.target_new _ mx
      have badD : ¬Block (cutHi q::Γ) (receiving q) (Suffix W (receiving q)) :=
        fun b=>no ⟨fun _ _=>⟨c,b⟩,fun f=>(extra.2 (f extra.1)).elim⟩
      exact .inr (.inl ⟨extra.1,extra.2,past,suffix_defect w u.base.2 a.target_hi
        (by have := a.target_le;omega) old badD⟩)
    exact .inl ⟨extra.1,extra.2,suffix_defect w u.base.2 lo (by have := a.target_le;omega) below c⟩
  have between : q.2=3 → cutHi q∈Γ :=
    fun q3=>Classical.byContradiction fun miss=>extra ⟨q3,miss⟩
  have badD : ¬Block Γ (receiving q) (Suffix W (receiving q)) :=
    fun b=>no ⟨fun f absent=>(extra ⟨f,absent⟩).elim,fun _=>b⟩
  exact .inr (.inr ⟨between,suffix_defect w u.base.2 a.target_hi
    (by have := a.target_le;omega) a.target_new badD⟩)

#print axioms suffix_exit
#print axioms name_defect_iff
#print axioms Obstruction.canonical_defect
end LogicUnity.Lanes.AstraA8.Transform.History

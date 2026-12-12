import LogicUnity.Lanes.AstraA6.SpineBoundary

/-! The precise predecessor test for a four-row suffix. Positive copies
supply this test even when the initial cut has forward references. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification WidthAnchorRun

namespace EscapeSite
variable {d n : ℕ}

def fourCap (s : EscapeSite d n) (five : Bool) : EscapeSite d n :=
  if five then (emptyChart s).advancedSite 1 else s.advanceAnchor 3

def fourRows (s : EscapeSite d n) (five : Bool) : Pat :=
  if five then s.shiftedFiveSpine else s.pureAnchorSpine

theorem fourCap_pre (s : EscapeSite d n) (five : Bool) :
    (s.fourCap five).pre = s.pre ++ s.fourRows five := by
  cases five <;>
    simp [fourCap,fourRows,advancedSite,input,body,anchors,cut,emptyChart,widthAnchorBody,
      shiftedFiveSpine,advanceAnchor,anchorPrefix,pureAnchorSpine,templateBlocks,
      templateBlock,templateRows,templateRow,escapeAnchor,List.append_assoc,Nat.add_assoc]

theorem fourCap_h (s : EscapeSite d n) (five : Bool) :
    (s.fourCap five).h = s.v := by cases five <;> rfl

theorem fourCap_active (s : EscapeSite d n) (five : Bool) :
    (s.fourCap five).activeRows = s.fourRows five := by
  rw [activeRows,fourCap_pre,fourCap_h,←s.size,Nat.add_sub_cancel,List.drop_left]

theorem fourRows_shift (s u : EscapeSite d n) (five : Bool) (k : ℕ)
    (h : u.h = s.h) (v : u.v = s.v+k) :
    (s.fourRows five).map (mapRow (sh s.v k)) = u.fourRows five := by
  have := s.dh
  have hv := s.hv
  have L (x : ℕ) (hx : x<s.v) : sh s.v k x = x := if_pos hx
  have H (i : ℕ) : sh s.v k (s.v+i) = s.v+k+i := by
    rw [sh,if_neg (by omega)]; omega
  have Z : sh s.v k s.v = s.v+k := if_neg (by omega)
  cases five <;>
    simp [fourRows,shiftedFiveSpine,pureAnchorSpine,escapeLink,escapeAnchor,escapeRollFive,
      mapRow,h,v,L d (by omega),L (d+1) (by omega),L (d+2) (by omega),L s.h hv,
      Nat.add_assoc,H,Z]

def FourFrom (s t : EscapeSite d n) (five : Bool) : Prop :=
  ∃ k, t.h = s.v+k ∧ t.activeRows = (s.fourRows five).map (mapRow (sh s.v k))

theorem fourCap_from (s : EscapeSite d n) (five : Bool) :
    s.FourFrom (s.fourCap five) five :=
  ⟨0,s.fourCap_h five,(s.fourCap_active five).trans (s.fourRows_shift s five 0 rfl rfl).symm⟩

theorem FourSpine.source {t : EscapeSite d n} (H : t.FourSpine) :
    ∃ (s : EscapeSite d n) (five : Bool), s.FourFrom t five := by
  obtain ⟨s,k,h,a|a⟩ := H
  · exact ⟨s,true,k,h,a⟩
  · exact ⟨s,false,k,h,a⟩

theorem FourFrom.decompose {s t : EscapeSite d n} {five : Bool} (H : s.FourFrom t five)
    (st : Stable (t.pre.take (t.h-1))) (bd : EntriesBounded (t.pre.take (t.h-1))) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h = s.h ∧
      u.pre = t.pre.take (t.h-1) ∧ t = u.fourCap five := by
  obtain ⟨k,h,a⟩ := H
  let U := t.pre.take (t.h-1)
  have size := t.size
  have lo := t.dh
  have hi := t.hv
  have len : U.length+1 = t.h := by
    simp [U,min_eq_left (by omega : t.h-1 ≤ t.pre.length)]; omega
  have ch : TerminalOwnerChain U d n := by
    apply TerminalOwnerChain.cut (S:=t.activeRows) _ (by omega)
    rw [show U++t.activeRows=t.pre from List.take_append_drop ..]
    exact t.chain
  have first : ∃ xs, U = ([0,1,2],1)::xs := by
    obtain ⟨xs,p⟩ := t.starts
    exact ⟨xs.take (t.h-2),by rw [show U=t.pre.take (t.h-1) from rfl,p,
      show t.h-1=t.h-2+1 by omega]; rfl⟩
  let u : EscapeSite d n :=
    ⟨U,s.h,t.h,s.dh,by have := s.hv; omega,len,st,ch,first⟩
  refine ⟨u,bd,rfl,rfl,ext_pre_h ?_ (u.fourCap_h five).symm⟩
  rw [fourCap_pre,←s.fourRows_shift u five k rfl h,←a]
  exact (List.take_append_drop ..).symm

theorem FourSpine.decompose {t : EscapeSite d n} (H : t.FourSpine) :
    (Stable (t.pre.take (t.h-1)) ∧ EntriesBounded (t.pre.take (t.h-1))) ↔
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧
      (t = (emptyChart u).advancedSite 1 ∨ t = u.advanceAnchor 3) := by
  constructor
  · rintro ⟨st,bd⟩
    obtain ⟨s,five,F⟩ := H.source
    obtain ⟨u,b,_,_,e⟩ := F.decompose st bd
    cases five
    · exact ⟨u,b,Or.inr e⟩
    · exact ⟨u,b,Or.inl e⟩
  · rintro ⟨u,b,e⟩
    obtain ⟨five,rfl⟩ : ∃ five, t=u.fourCap five := e.elim (fun h=>⟨true,h⟩) (fun h=>⟨false,h⟩)
    rw [fourCap_pre,fourCap_h,←u.size,Nat.add_sub_cancel,List.take_left]
    exact ⟨u.stable,b⟩

/-- The cut before the final copy contains a whole, unshifted first
copy including its tail. Thus it is already stable and bounded. -/
theorem positive_copy_cut {t z : EscapeSite d n} {T : Pat} {m : ℕ}
    (st : Stable (t.pre++T)) (bd : EntriesBounded (t.pre++T)) :
    let P := t.pre++T
    let off := (P.length-(t.h-1))*(2^(m+1)-1)
    z.h=t.h+off →
    E (P++[nodeRow t.h (P.length+1)]) (m+1)=some (z.pre++T.map (mapRow (sh t.h off))) →
    Stable (z.pre.take (z.h-1)) ∧ EntriesBounded (z.pre.take (z.h-1)) ∧
      P <+: z.pre.take (z.h-1) := by
  intro P off hz step
  let U := P.take (t.h-1)
  let S := P.drop (t.h-1)
  let r := (2:ℕ)^(m+1)-1
  have dh := t.dh
  have pn : t.h ≤ P.length := by simp only [P,List.length_append]; have := t.hv; have := t.size; omega
  have len : U.length+1=t.h := by simp [U,min_eq_left (by omega : t.h-1≤P.length)]; omega
  have eq : U++S=P := List.take_append_drop _ _
  have pos : 0<S.length := by simp [S]; omega
  have bound : ∀ a∈S, ∀ x∈a.1, x≤t.h+S.length := by
    intro a ha x hx
    have H := bd a (List.mem_of_mem_drop ha) x hx
    change x≤P.length+1 at H
    simp only [S,List.length_drop]; omega
  let L := suffixLayout t.h S pos bound
  let D := L.blocks t.h r
  have dl : D.length=off := by
    rw [show D.length=S.length*r from L.blocks_len le_rfl _]
    simp [off,r,S]
  have pow : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  have re : r+1=2^(m+1) := by dsimp [r]; omega
  have raw := E_suffix len (by omega : 3≤t.h) pos bound (P.length+1) (m+1)
  rw [eq,←re,Layout.blocks,←List.append_assoc] at raw
  have kept : z.pre.take (z.h-1)=U++D := by
    have p := Option.some.inj (step.symm.trans raw)
    have fit : z.h-1≤z.pre.length := by have := z.hv; have := z.size; omega
    rw [←List.take_append_of_le_length (l₂:=T.map (mapRow (sh t.h off))) fit,p,
      show z.h-1=(U++D).length by rw [List.length_append]; omega]
    exact List.take_left
  have start : ∃ R, P=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := t.starts
    exact ⟨R++T,by simp only [P,e,List.cons_append]⟩
  obtain ⟨i,ri⟩ : ∃ i, r=i+1 := ⟨r-1,by dsimp [r]; omega⟩
  rw [kept]
  unfold D
  rw [ri]
  exact ⟨stable_of_local (positive_blocks_local len pos bound
    (eq.symm ▸ locally_of_stable_first st start) _),
    positive_blocks_entries pos bound (eq.symm ▸ bd) _,
    eq ▸ copied_stem_first_block pos bound i⟩

theorem FourFrom.copy {s t : EscapeSite d n} {five : Bool} (H : s.FourFrom t five)
    (B : EntriesBounded t.pre) (T : Pat) (st : Stable (t.pre++T))
    (bd : EntriesBounded (t.pre++T)) (m : ℕ) :
    let off := ((t.pre++T).length-(t.h-1))*(2^(m+1)-1)
    ∃ (z u : EscapeSite d n), EntriesBounded z.pre ∧ EntriesBounded u.pre ∧
      u.h = s.h ∧ t.pre++T <+: u.pre ∧ z = u.fourCap five ∧
      z.h = t.h+off ∧ z.v = t.v+off ∧
      E ((t.pre++T)++[nodeRow t.h ((t.pre++T).length+1)]) (m+1)=
        some (z.pre++T.map (mapRow (sh t.h off))) := by
  obtain ⟨z,bz,⟨j,hj,aj⟩,hz,vz,cp⟩ := t.activeShift_copy t (.refl t) B T st bd m
  obtain ⟨sz,b,sub⟩ := positive_copy_cut (z:=z) (m:=m) st bd hz cp
  have F : s.FourFrom z five := by
    obtain ⟨k,h,a⟩ := H
    have C : sh t.h j ∘ sh s.v k = sh s.v (k+j) := by
      funext x
      simp only [Function.comp_apply,sh]
      split_ifs <;> omega
    refine ⟨k+j,by omega,?_⟩
    rw [aj,a,List.map_map]
    apply List.map_congr_left
    intro x _
    simp [mapRow,List.map_map,C]
  obtain ⟨u,bu,hu,pu,e⟩ := F.decompose sz b
  exact ⟨z,u,bz,bu,hu,by rw [pu]; exact sub,e,hz,vz,cp⟩

theorem four_copy (s t : EscapeSite d n) (five : Bool) (cap : t = s.fourCap five)
    (B : EntriesBounded t.pre) (T : Pat) (st : Stable (t.pre++T))
    (bd : EntriesBounded (t.pre++T)) (m : ℕ) :
    let off := ((t.pre++T).length-(t.h-1))*(2^(m+1)-1)
    ∃ (z u : EscapeSite d n), EntriesBounded z.pre ∧ EntriesBounded u.pre ∧
      u.h = s.h ∧ t.pre++T <+: u.pre ∧ z = u.fourCap five ∧
      z.h = t.h+off ∧ z.v = t.v+off ∧
      E ((t.pre++T)++[nodeRow t.h ((t.pre++T).length+1)]) (m+1)=
        some (z.pre++T.map (mapRow (sh t.h off))) := by
  subst t
  exact (s.fourCap_from five).copy B T st bd m

/-- Keep the original predecessor owner and any chosen protected prefix
through every copy in a mixed archive. -/
theorem fourCap_copyInvariant (five : Bool) (a : ℕ) (old : Pat) :
    CopyInvariant (fun z : EscapeSite d n => ∃ u : EscapeSite d n,
      EntriesBounded u.pre ∧ u.h = a ∧ old <+: u.pre ∧ z = u.fourCap five) := by
  rintro t ⟨s,_,ha,pre,e⟩ B T st bd m
  obtain ⟨z,u,bz,bu,hu,sub,cap,hz,vz,cp⟩ := s.four_copy t five e B T st bd m
  have ext : s.pre <+: t.pre := by rw [e,fourCap_pre]; exact List.prefix_append ..
  exact ⟨z,bz,⟨u,bu,hu.trans ha,pre.trans (ext.trans ((List.prefix_append ..).trans sub)),cap⟩,
    hz,vz,cp⟩

/-- The end bound alone cannot certify the predecessor. An unsuitable
row may already refer to the interior of the prospective block. -/
theorem fourSpine_unbounded_cut :
    ∃ t : EscapeSite 0 0, EntriesBounded t.pre ∧ t.FourSpine ∧
      Stable (t.pre.take (t.h-1)) ∧
      ¬ ∃ u : EscapeSite 0 0, EntriesBounded u.pre ∧
        (t = (emptyChart u).advancedSite 1 ∨ t = u.advanceAnchor 3) := by
  let s : EscapeSite 0 0 :=
    ⟨[([0,1,2],1),([5],1),([5],1)],3,4,by decide,by decide,rfl,
      by simp [Stable,suitable],.root,⟨_,rfl⟩⟩
  let t := s.advanceAnchor 3
  refine ⟨t,?_,s.pure_four,s.stable,?_⟩
  · simp [EntriesBounded,t,s,advanceAnchor,anchorPrefix,templateBlocks,templateBlock,
      templateRows,escapeLink]
  · intro H
    have b := (s.pure_four.decompose.mpr H).2
    have bad := b ([5],1) (by decide) 5 (by decide)
    exact (by decide : ¬ (5 ≤ 4)) bad

/-- Even a bounded cut may lose stability. The suitable row probes
the link itself at address four, outside the three-row predecessor. -/
theorem fourSpine_unstable_cut :
    ∃ t : EscapeSite 0 0, EntriesBounded t.pre ∧ t.FourSpine ∧
      EntriesBounded (t.pre.take (t.h-1)) ∧ ¬ Stable (t.pre.take (t.h-1)) := by
  let s : EscapeSite 0 0 :=
    ⟨[([0,1,2],1),([1],1),([1],1)],3,4,by decide,by decide,rfl,
      by simp [Stable,suitable],.root,⟨_,rfl⟩⟩
  let r : Row × ℕ := ([3,4,4,4,4],1)
  let U : Pat := [([0,1,2],1),r,([1],1)]
  have st : Stable (U++s.pureAnchorSpine) := by
    apply stable_of_local
    intro z hz hs
    simp only [U,pureAnchorSpine,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;> first | contradiction | decide
  let t : EscapeSite 0 0 :=
    ⟨U++s.pureAnchorSpine,4,8,by decide,by decide,rfl,st,.root,⟨_,rfl⟩⟩
  refine ⟨t,?_,⟨s,0,rfl,Or.inr ?_⟩,?_,?_⟩
  · simp [EntriesBounded,t,U,r,pureAnchorSpine,s,escapeAnchor,escapeLink]
  · exact (s.fourRows_shift s false 0 rfl rfl).symm
  · change EntriesBounded U
    simp [EntriesBounded,U,r]
  · change ¬Stable U
    intro H
    have h := locally_of_stable_first H ⟨_,rfl⟩ r (by decide) (by decide)
    exact (by decide : ¬Local U r) h

end EscapeSite
end LogicUnity.Lanes.AstraA6

import LogicUnity.Lanes.AstraA8.HistoryParkInteriorAndTail

/-! Insert the paid roots earlier than the target.
Passive names above the insertion cut move with it
and are not fenced out. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {H B D : Pat} {s p k : ℕ}

def OldFenceSafe (Γ : List ℕ) (s : ℕ) (D : Pat) : Prop :=
  ∀ t∈D,∀ x∈t.1,x<s → x≤2 ∨ x∈Γ

/-- For an earlier insertion at s and a later target p,
the only new Clear obligations are old references
strictly before s. Passive names between s and p
are moved above the newest dummy root. -/
theorem early_root_fence_iff (lo : 3≤s) (sp : s≤p) (positive : 0<k)
    (old : ∀ x∈Γ,x<s) :
    Clear (rootSlots (s-1) k++Γ) (p+k) (D.map (mapRow (Raw.sh s k))) ↔
      Clear Γ p D ∧ OldFenceSafe Γ s D := by
  let f := Raw.sh s k
  have ren := shift_ren lo k
  have mono : StrictMono f := fun _ _ e=>ren.lt trivial trivial e
  have fixed {x : ℕ} (a : x<s) : f x=x := if_pos a
  have high {x : ℕ} (b : s≤x) : f x=x+k := if_neg b.not_gt
  have gap {x : ℕ} : f x∉rootSlots (s-1) k := by
    intro r
    have a := rootSlots_range r
    by_cases b : x<s
    · rw [fixed b] at a
      omega
    · rw [high (by omega)] at a
      omega
  have saved_iff {x : ℕ} : f x∈rootSlots (s-1) k++Γ ↔ x∈Γ := by
    constructor
    · intro m
      have r := (List.mem_append.mp m).resolve_left gap
      have e := fixed (old _ r)
      exact (mono.injective e) ▸ r
    intro r
    rw [fixed (old _ r)]
    exact List.mem_append_right _ r
  have base_iff {x : ℕ} : f x≤2 ↔ x≤2 := by
    constructor
    · intro m
      exact m.trans' (mono.id_le x)
    · intro m
      rwa [fixed (by omega)]
  constructor
  · intro clear
    have prior (t : R) (mt : t∈D) (x : ℕ) (mx : x∈t.1) :
        f x≤2 ∨ f x∈rootSlots (s-1) k++Γ ∨ p+k≤f x ∨
          (∀ j∈rootSlots (s-1) k++Γ,j<f x) ∧ f x≠src (mapRow f t) :=
      clear _ (List.mem_map_of_mem mt) _ (List.mem_map_of_mem mx)
    refine ⟨?_,?_⟩
    · intro t mt x mx
      rcases prior t mt x mx with l|m|u|passive
      · exact .inl (base_iff.mp l)
      · exact .inr (.inl (saved_iff.mp m))
      · exact .inr (.inr (.inl (mono.le_iff_le.mp (by rwa [high sp]))))
      refine .inr (.inr (.inr ⟨fun z mz=>mono.lt_iff_lt.mp (passive.1 _ (saved_iff.mpr mz)),?_⟩))
      intro e
      have h : src (mapRow f t)=f (src t) := ren.src _ trivial
      exact passive.2 (congrArg f e |>.trans h.symm)
    intro t mt x mx early
    have e := fixed early
    rcases prior t mt x mx with l|m|u|passive
    · exact .inl (base_iff.mp l)
    · exact .inr (saved_iff.mp m)
    · rw [e] at u
      omega
    have kEq : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    obtain ⟨j,rfl⟩ := kEq
    have root : s-1+j+1∈rootSlots (s-1) (j+1)++Γ :=
      List.mem_append_left _ (by simp [rootSlots])
    have z := passive.1 _ root
    rw [e] at z
    omega
  rintro ⟨clear,safe⟩ t mt x mx
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mt
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
  change f y≤2 ∨ f y∈rootSlots (s-1) k++Γ ∨ p+k≤f y ∨
    (∀ j∈rootSlots (s-1) k++Γ,j<f y) ∧ f y≠src (mapRow f u)
  by_cases early : y<s
  · exact (safe _ mu _ my early).elim (fun e=>.inl (base_iff.mpr e)) (fun e=>.inr (.inl (saved_iff.mpr e)))
  rcases clear _ mu _ my with l|m|uLen|passive
  · exact .inl (base_iff.mpr l)
  · exact .inr (.inl (saved_iff.mpr m))
  · exact .inr (.inr (.inl (by rw [←high sp];exact mono.monotone uLen)))
  refine .inr (.inr (.inr ⟨?_,?_⟩))
  · intro j ji
    rcases List.mem_append.mp ji with root|oldName
    · have b := (rootSlots_range root).2
      rw [high (by omega)]
      omega
    rw [←fixed (old _ oldName)]
    exact mono (passive.1 _ oldName)
  have e : src (mapRow f u)=f (src u) := ren.src _ trivial
  rw [e]
  exact fun eq=>passive.2 (mono.injective eq)

/-- Paying at the earliest available gap uses a prefix
block up to the later target. The one old-name fence
then applies across both blocks. -/
theorem Real.pay_early_root_fence
    (u : Real Unbounded.Tape Γ H) (h : Unbounded.Tape H)
    (valid : Unbounded.Tape (H++B++D)) (lo : s=H.length+1) (pos : p=(H++B).length+1)
    (prep : Block Unbounded.Tape Γ s B) (prepSafe : Tight Γ s B)
    (target : Block Unbounded.Tape Γ p D) (safe : OldFenceSafe Γ s D)
    (used : D≠[]) (positive : 0<k) :
    let K := H++rootBuffer H.length k
    let Y := K++(B++D).map (mapRow (Raw.sh s k))
    Unbounded.Tape Y ∧ Real Unbounded.Tape ((p+k)::(rootSlots H.length k++Γ)) Y := by
  intro K Y
  let f := Raw.sh s k
  let Δ := rootSlots H.length k++Γ
  have hs : 3≤s := by have := h.1.base_len;omega
  have pp : s≤p := by rw [lo,pos,List.length_append];omega
  have old : ∀ x∈Γ,x<s := by intro x m;have := all_saved_bound u x m;omega
  obtain ⟨tk,uk⟩ := append_rootSlots h u k
  have kLen : K.length=H.length+k := by unfold K;simp
  have cfg : Ren H.length K.length (fun _=>True) f := by
    have F := shift_ren hs k
    have q : s-1=H.length := by omega
    rwa [q,←kLen] at F
  have pv : Unbounded.Tape (H++(B++D)) := by rwa [←List.append_assoc]
  have tY := ren_tape cfg pv tk (fun _ _ _ _=>trivial)
  let J := K++B.map (mapRow f)
  have Yeq : Y=J++D.map (mapRow f) := by
    change K++(B++D).map (mapRow f)=(K++B.map (mapRow f))++D.map (mapRow f)
    rw [List.map_append]
    exact (List.append_assoc K (B.map (mapRow f)) (D.map (mapRow f))).symm
  have tJ : Unbounded.Tape (J++D.map (mapRow f)) := Yeq ▸ tY
  have jLen : J.length+1=p+k := by unfold J;rw [List.length_append,List.length_map,kLen,pos,List.length_append];omega
  have jV : Unbounded.Tape J := by
    exact Unbounded.closed.pre tJ (List.prefix_append ..)
      (List.prefix_of_prefix_length_le tJ.1.starts (List.prefix_append ..)
        (by change 2≤J.length;unfold J;rw [List.length_append];have := tk.1.base_len;omega))
  have start := prep.map (SparseMove.total (Move.shift hs k) hs)
  have e : Γ.map f=Γ := by
    conv_rhs => rw [←List.map_id Γ]
    exact List.map_congr_left (fun _ m=>if_pos (old _ m))
  have e1 : Raw.sh s k s=s+k := if_neg (by omega)
  rw [e,e1] at start
  have c₁ := (shifted_root_fence_iff (D:=B) old positive).mpr prepSafe
  have eH : s-1=H.length := by omega
  rw [eH] at c₁
  have pf := Block.add_root_fence start c₁
  have ke : s+k=K.length+1 := by omega
  rw [ke] at pf
  have wJ : Real Unbounded.Tape Δ J := Real.extend Unbounded.policy uk pf jV
  have move : SparseMove Γ p D f := by
    refine ⟨by omega,?_,cfg.fix,?_,fun _ _ z=>cfg.lt trivial trivial z⟩
    · unfold f Raw.sh
      rw [if_neg pp.not_gt]
      omega
    · intro d
      unfold f Raw.sh
      rw [if_neg (by omega),if_neg pp.not_gt]
      omega
  have finish := target.map move
  have ep : f p=p+k := if_neg pp.not_gt
  rw [e,ep] at finish
  have c₂ := (early_root_fence_iff hs pp positive old).mpr ⟨target.1,safe⟩
  rw [eH] at c₂
  have last := Block.add_root_fence finish c₂
  rw [←jLen] at last ⊢
  rw [Yeq]
  exact ⟨tJ,Real.cons Unbounded.policy wJ jV.1.base_len last
    (by rw [List.length_map];exact List.length_pos_of_ne_nil used) tJ⟩

theorem already_fenced_old_names (clear : Clear Γ p D)
    (before : s-1∈Γ) (pos : 0<s) (ordered : s≤p) : OldFenceSafe Γ s D := by
  intro t mt x mx old
  rcases clear _ mt _ mx with a|a|a|⟨passive,_⟩
  · exact .inl a
  · exact .inr a
  · -- A name before the earlier cut cannot be internal if p≥s.
    omega
  have l := passive _ before
  omega

#print axioms early_root_fence_iff
#print axioms Real.pay_early_root_fence
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

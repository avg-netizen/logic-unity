import LogicUnity.CrossRepo.DotRankMovingHeaderRouteFrames

/-! Interface for an arbitrary finite depth of native macro aliases.
Rebasing permits a longer marked receiver stack and a moved newest
base; it does not incorrectly demand that the old third site name
map to the receiver's third site name. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open private route_stage_head from LogicUnity.CrossRepo.DotRankMovingHeaderRouteFrames

structure DotMacroClass where
  mode : Site → List ℕ → ℕ → (Row×ℕ) → Prop
  rebase : ∀ {l o:Site} {L C:List ℕ} {i:ℕ} {f:ℕ → ℕ} {r:Row×ℕ},
    mode l L i r → Prior l o f → Tail i f → L.length ≤ C.length → (stageNames l L).map f=(stageNames o C).take (L.length+2) → f (L.headD l.c)=C.headD o.c → mode o C (f i) (mapRow f r)
  allows : ∀ {l:Site} {L:List ℕ} {i:ℕ} {r:Row×ℕ},
    mode l L i r → Allows (rooted L.length) l L i [r]
  head : ∀ {l:Site} {L:List ℕ} {i:ℕ} {r:Row×ℕ},
    mode l L i r → RootHead (L.headD l.c) [r]
  clear : ∀ {l:Site} {L:List ℕ} {i:ℕ} {r:Row×ℕ} {S:Pat},
    mode l L i r → rooted L.length l L S → L.headD l.c < i → Clear (L.headD l.c) i [r]
  support : ∀ {l:Site} {L:List ℕ} {i:ℕ} {r:Row×ℕ} {S:Pat},
    mode l L i r → rooted L.length l L S → L.headD l.c < i → ∀ u∈r.1,u ≤ i+1 ∧ (u < l.h ∨ u∈columnNames l L ∨ i ≤ u)
  even : ∀ {l:Site} {L:List ℕ} {i:ℕ} {r:Row×ℕ},
    mode l L i r → suitable r.1=false

theorem DotNativePrior.rebase {X:DotNativeDonor} {l o:Site} {f:ℕ → ℕ}
    (q:DotNativePrior X l) (a:Prior l o f) :
    ∃ Y:DotNativeDonor,DotNativeDonor.Mor X Y f ∧ DotNativePrior Y o := by
  cases l with
  | start=>exact False.elim q
  | up d=>
    cases o with
    | start=>exact False.elim a
    | up e=>
      obtain ⟨y,m,v⟩:=a
      obtain ⟨z,rel,projection⟩:=(show View dotNativeWorld X d.M.world d.x from q).back m
      exact ⟨z,rel,projection.trans v⟩

def DotDirectMode (l:Site) (L:List ℕ) (i:ℕ) (r:Row×ℕ) : Prop :=
  ∃ X:DotNativeDonor,DotNativePrior X l ∧ X.older.length ≤ L.length ∧ r=dotRouteMacro X l L i

/-- Rebase a direct route macro over a wider receiver. The old source
columns are transported by the prior view and the old recipient
prefix stays a prefix even after extra older marks are inserted. -/
theorem dot_direct_rebase {l o:Site} {L C:List ℕ} {i:ℕ} {f:ℕ → ℕ} {r:Row×ℕ}
    (q:DotDirectMode l L i r) (a:Prior l o f) (t:Tail i f)
    (sz:L.length ≤ C.length)
    (names:(stageNames l L).map f=(stageNames o C).take (L.length+2))
    (base:f (L.headD l.c)=C.headD o.c) :
    DotDirectMode o C (f i) (mapRow f r) := by
  obtain ⟨X,pr,k,rfl⟩:=q
  obtain ⟨Y,m,pr'⟩:=pr.rebase a
  have s:Y.older.length ≤ C.length:=by rw [←m.older,List.length_map];omega
  refine ⟨Y,pr',s,?_⟩
  have eq:((stageNames l L).take (X.older.length+2)).map f =
      (stageNames o C).take (Y.older.length+2) := by
    rw [List.map_take,names,List.take_take,←m.older,List.length_map]
    congr 1;omega
  unfold dotRouteMacro
  have col:=List.singleton_inj.mp
    (columns_translate f (columnNames X.mark.site X.older)
      ((stageNames l L).take (X.older.length+2)++[L.headD l.c])
      [X.stop] X.source i t)
  change mapRow f (columns (columnNames X.mark.site X.older)
      ((stageNames l L).take (X.older.length+2)++[L.headD l.c])
      X.source [X.stop] i)=_ at col
  rw [columnNames_move m.stack.site,m.older,m.src,List.map_append,eq,List.map_singleton,base] at col
  simp only [List.map_cons,List.map_nil,m.dst] at col
  exact col

def dotDirectClass : DotMacroClass where
  mode := DotDirectMode
  rebase := dot_direct_rebase
  allows := by
    intro l L i r q
    obtain ⟨X,pr,size,rfl⟩:=q
    simpa [dotRouteStage,Stages.pairs] using dot_route_frames 0 X l L i pr size
  head := by
    intro l L i r q
    obtain ⟨X,pr,size,rfl⟩:=q
    simpa [dotRouteStage,Stages.pairs] using route_stage_head X l L i 0
  clear := by
    intro l L i r S q w lt
    obtain ⟨X,pr,size,rfl⟩:=q
    exact dot_route_macro_clear w pr.front lt size
  support := by
    intro l L i r S q w lt
    obtain ⟨X,pr,size,rfl⟩:=q
    intro u mu
    have front:=pr.front
    change X.mark.aims.headD X.mark.site.c < l.h at front
    have oldBase:=X.mark.base_bound
    have oldOrd:=X.mark.site.ord
    have oo:=l.ord
    have base:l.c ≤ L.headD l.c:=by
      cases L with
      | nil=>rfl
      | cons a L=>exact ((rooted_order w).2.2 _ (by simp)).le
    simp only [dotRouteMacro,columns,columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_reverse] at mu
    rcases mu with (((((rfl|rfl|rfl)|a)|rfl)|rfl)|(a|rfl))|(rfl|rfl)
    all_goals try have :=X.mark.mem_bound X.src_mem
    all_goals try have :=X.mark.mem_bound X.dst_mem
    all_goals first | (constructor <;> omega) | (have :=X.mark.mem_bound (X.older_mem a);constructor <;> omega) |
      (have mem:=List.mem_of_mem_take a;have less:=stageNames_low w _ mem;refine ⟨by omega,.inr (.inl ?_)⟩;rw [dot_column_split];simp [mem]) |
      (refine ⟨by omega,.inr (.inl ?_)⟩;rw [dot_column_split];simp)
  even := by
    intro l L i r q
    obtain ⟨X,pr,size,rfl⟩:=q
    have len:(columnNames X.mark.site X.older).length=
        ((stageNames l L).take (X.older.length+2)++[L.headD l.c]).length:=by
      simp [columnNames,List.length_take,stageNames_len,Nat.min_eq_left (by omega:X.older.length+2 ≤ L.length+2)]
    exact columns_balanced_even _ _ _ _ _ len

#print axioms dot_direct_rebase
#print axioms dotDirectClass
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

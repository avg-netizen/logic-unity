import LogicUnity.CrossRepo.WideArchiveMap
import LogicUnity.CrossRepo.WideWarmExit
import LogicUnity.CrossRepo.WideWarmPair

/-! The older prefix after a final warm pop ends at a
different caller: its last even row rereads the band
between its old head and its old parent. -/
namespace LogicUnity.CrossRepo.WideBareRibbon

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideArchiveMap WideArchive WideWarmTall WideWarmRibbon WideWarmExit
open LogicUnity.CrossRepo.WideWarmBottomSource (NamedAt)
open LogicUnity.CrossRepo.WideHeadCompletion WideNormalizationTrace WideWarmPair WideCompletionWord

structure Band (U : Pat) (u v p : ℕ) where
  earlier : Pat
  rows : Pat
  shape : U=earlier++rows
  beginAt : earlier.length+1=v+2
  endAt : v+2+rows.length=p
  entries : ∀ r∈rows,∀ x∈r.1,NamedAt u v (v+2) x ∧ x≤p
  localRows : ∀ r∈rows,suitable r.1=true → Local U r
  high : ∀ r∈rows,suitable r.1=true → v+2≤r.1.getD r.2 0

def ribbonMap (u v p a c : ℕ) : ℕ → ℕ := relocate u v [v+2,p] a c 1

theorem ribbon_order {u v p a c : ℕ} (uv : u<v) (vp : v+2<p) (pa : p<a) (ac : a<c) :
    (tall u v [v+2,p] a c 1).Pairwise (·<·) := by
  apply tall_ordered uv (by simp [vp]) _ _ (by omega) ac
  · intro z hz; simp at hz; omega
  · intro z hz; simp at hz; omega

theorem ribbon_lo (u v p a c : ℕ) :
    fromEnd (tall u v [v+2,p] a c 1) (step [v+2,p]+2)=v+2 :=
  (even_read_cuts u v [] (v+2) p a c).1

theorem ribbon_hi (u v p a c : ℕ) :
    fromEnd (tall u v [v+2,p] a c 1) (step [v+2,p]+1)=p :=
  (even_read_cuts u v [] (v+2) p a c).2

theorem ribbon_map {u v p a c r : ℕ} (uv : u<v) (vp : v+2<p) (pa : p<a) (ac : a<c)
    (cut : v+2≤r) : HeadMap (ribbonMap u v p a c) u v r a c (c+2+(r-(v+2))) := by
  let f := ribbonMap u v p a c
  have O := ribbon_order uv vp pa ac
  have edge (x : ℕ) (hx : v+2≤x) : f x=c+2+x-(v+2) := by
    unfold f ribbonMap relocate
    rw [if_neg (by omega : ¬x<u),ribbon_lo,if_neg (by omega : ¬x<v+2)]
    rw [at_own _ _ _ _ _ _ (by decide)]
    rfl
  have hu := relocate_head_at (i:=0) (by decide : (1:ℕ)≤1) O (by simp [step])
  have hv := relocate_head_at (i:=1) (by decide : (1:ℕ)≤1) O (by simp [step])
  have hw := relocate_head_at (i:=2) (by decide : (1:ℕ)≤1) O (by simp [step])
  change f u=a at hu
  change f v=c+1-1 at hv
  change f (v+1)=c+2-1 at hw
  change HeadMap f u v r a c (c+2+(r-(v+2)))
  refine ⟨fun _ h=>if_pos h,hu,by rw [hv]; omega,by rw [hw]; omega,
    by rw [edge _ le_rfl]; omega,?_⟩
  intro i
  rw [edge _ (by omega)]
  omega

theorem ribbon_monotone {u v p a c x y : ℕ} (uv : u<v) (vp : v+2<p)
    (pa : p<a) (ac : a<c) (hx : NamedAt u v (v+2) x) (hy : NamedAt u v (v+2) y)
    (xy : x≤y) : ribbonMap u v p a c x≤ribbonMap u v p a c y := by
  let f := ribbonMap u v p a c
  have H : HeadMap f u v (v+2) a c (c+2+((v+2)-(v+2))) := ribbon_map uv vp pa ac le_rfl
  have band (z : ℕ) (h : v+2≤z) : f z=c+2+(z-(v+2)) := by
    simpa only [Nat.sub_self,Nat.add_zero] using H.affine z h 0
  have chart (z : ℕ) (named : NamedAt u v (v+2) z) :
      f z=if z<u then z else if z=u then a else if z=v then c else if z=v+1 then c+1 else
        c+2+(z-(v+2)) := by
    unfold NamedAt at named
    rcases named with low|eu|ev|ev1|ev2|high
    · simp [H.fixed _ low,low]
    · rw [eu]
      simp [H.atU]
    · rw [ev]
      simp [H.atV,show ¬v<u by omega,show v≠u by omega]
    · rw [ev1]
      simp [H.atV1,show ¬v+1<u by omega,show v+1≠u by omega]
    · rw [ev2]
      simp [H.atV2,show ¬v+2<u by omega,show v+2≠u by omega]
    · simp [band _ high,show ¬z<u by omega,show z≠u by omega,show z≠v by omega,show z≠v+1 by omega]
  change f x≤f y
  rw [chart x hx,chart y hy]
  unfold NamedAt at hx hy
  split_ifs <;> omega

theorem Band.local_map {U Q : Pat} {u v p a c : ℕ} (B : Band U u v p)
    (ulo : 3<u) (uv : u<v) (vp : v+2<p) (pa : p<a) (ac : a<c)
    (stop : Q.length+1=c+2) :
    ∀ r∈B.rows.map (mapRow (ribbonMap u v p a c)),suitable r.1=true →
      Local (Q++B.rows.map (mapRow (ribbonMap u v p a c))) r := by
  let f := ribbonMap u v p a c
  have H : HeadMap f u v (v+2) a c (c+2+((v+2)-(v+2))) := ribbon_map uv vp pa ac le_rfl
  have f0 : f 0=0 := H.fixed 0 (by omega)
  have band (z : ℕ) (h : v+2≤z) : f z=c+2+(z-(v+2)) := by
    simpa only [Nat.sub_self,Nat.add_zero] using H.affine z h 0
  have named (R : Row×ℕ) (h : R∈B.rows) (i : ℕ) :
      NamedAt u v (v+2) (R.1.getD i 0) := by
    by_cases hi : i<R.1.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (B.entries R h _ (List.getElem_mem hi)).1
    · have : R.1[i]?=none := List.getElem?_eq_none (by omega)
      rw [List.getD_eq_getElem?_getD,this]
      change NamedAt u v (v+2) 0
      exact Or.inl (by omega)
  have gets (R : Row) (i : ℕ) : (R.map f).getD i 0=f (R.getD i 0) := by
    conv_lhs => enter [3]; rw [←f0]
    rw [List.getD_map]
  intro r hr fit
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have sFit : suitable s.1=true := by simpa [mapRow,suitable] using fit
  let hi := s.1.getD s.2 0
  let lo := s.1.getD (s.2-1) 0
  have ge : v+2≤hi := B.high s hs sFit
  change Local (Q++B.rows.map (mapRow f)) (mapRow f s)
  simp only [Local,mapRow,gets]
  change f hi≤f lo ∨
      (f hi-1<(Q++B.rows.map (mapRow f)).length ∧
        fromEnd ((Q++B.rows.map (mapRow f)).getD (f hi-1) ([],0)).1 3≤f lo)
  have old := B.localRows s hs sFit
  change hi≤lo ∨ (hi-1<U.length ∧ fromEnd (U.getD (hi-1) ([],0)).1 3≤lo) at old
  have loName := named s hs (s.2-1)
  rcases old with zero|⟨ix,pr⟩
  · exact Or.inl (ribbon_monotone uv vp pa ac (named s hs s.2) loName zero)
  · have eBeg := B.beginAt
    rw [B.shape,List.getD_append_right _ _ _ _ (by omega)] at pr
    rw [B.shape,List.length_append] at ix
    let j := hi-1-B.earlier.length
    have jlt : j<B.rows.length := by dsimp [j]; omega
    let r0 := B.rows.getD j ([],0)
    have rm : r0∈B.rows := by
      dsimp [r0]
      rw [List.getD_eq_getElem _ _ jlt]
      exact List.getElem_mem jlt
    have pName : NamedAt u v (v+2) (fromEnd r0.1 3) :=
      named r0 rm (r0.1.length-3)
    apply Or.inr
    constructor
    · rw [band hi ge,List.length_append,List.length_map]
      omega
    · rw [List.getD_append_right _ _ _ _ (by rw [band hi ge]; omega)]
      rw [show f hi-1-Q.length=j by rw [band hi ge]; dsimp [j]; omega]
      have d0 : mapRow f ([],0)=([],0) := rfl
      rw [←d0,List.getD_map]
      change fromEnd (r0.1.map f) 3≤f lo
      simp only [fromEnd,List.length_map,gets]
      exact ribbon_monotone uv vp pa ac pName loName pr

theorem older_ribbon_replay {U P : Pat} {u v p a c : ℕ} (B : Band U u v p)
    (older : U<+:P) (ulo : 3<u) (uv : u<v) (vp : v+2<p) (pa : p<a) (ac : a<c)
    (atP : P.length+1=c) (st : Stable P) :
    let Q := P++evens [u,v,v+1] [v+2] a c
    Replay 1 (P++evens [u,v,v+1] [v+2,p] a c)
      (Q++B.rows.map (mapRow (ribbonMap u v p a c))) := by
  let Q := P++evens [u,v,v+1] [v+2] a c
  let S : Slice := ⟨v+2,B.rows⟩
  have present : S.Present U := ⟨B.earlier,[],B.beginAt,by simp [S,B.shape]⟩
  have iq : U<+:Q := older.trans (List.prefix_append ..)
  have lo : S.start=v+2 := rfl
  have hi : S.stop=p := B.endAt
  have qLen : Q.length+1=c+2 := by simp [Q,evens_length]; omega
  have large : Q.length≠1 := by omega
  have stQ : Stable Q := stable_even_suffix st (evens_unsuitable [u,v,v+1] [v+2] a c rfl)
  have bound : ∀ r∈S.rows,∀ x∈r.1,x≤S.stop ∧
      (u≤x → x<S.start → x∈tall u v [v+2,p] a c 1) := by
    intro r hr x hx
    have e := B.entries r hr x hx
    rw [lo,hi]
    refine ⟨e.2,fun ge lt=>?_⟩
    have h := e.1
    unfold NamedAt at h
    have names : x=u ∨ x=v ∨ x=v+1 := by omega
    simp only [tall,head,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
    tauto
  have order := ribbon_order uv vp pa ac
  have c1 := tall_slice_copied Q S u v [v+2,p] a c 1 (by decide) order (present.extend iq)
    (lo.trans (ribbon_lo ..).symm) (hi.trans (ribbon_hi ..).symm) large bound
  have mv := tall_slice_M Q S u v [v+2,p] a c 1 (by decide) order (present.extend iq)
    (lo.trans (ribbon_lo ..).symm) (hi.trans (ribbon_hi ..).symm) large bound stQ
    (B.local_map ulo uv vp pa ac qLen)
  have moveCase := case_of_copy large c1
    (by simp [tallRequest,tall_length,step]) (by simp [tallRequest,tall_length,step])
  have shape : P++evens [u,v,v+1] [v+2,p] a c=Q++[tallRequest u v [v+2,p] a c 1] := by
    have ext := evens_extend_public [u,v,v+1] [v+2] p a c
    change evens [u,v,v+1] [v+2,p] a c=evens [u,v,v+1] [v+2] a c++
      [evenHead [u,v,v+1] [v+2,p] a c 2] at ext
    rw [ext,←List.append_assoc]
    rfl
  exact shape.symm ▸ Replay.transient moveCase mv (.done _)

end LogicUnity.CrossRepo.WideBareRibbon

#print axioms LogicUnity.CrossRepo.WideBareRibbon.Band.local_map
#print axioms LogicUnity.CrossRepo.WideBareRibbon.older_ribbon_replay

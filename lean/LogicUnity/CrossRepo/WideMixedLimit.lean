import LogicUnity.CrossRepo.WideWarmExit

/-! First expansion at the mixed limit. The live X row is
copied, not mistaken for an ordinary child. The last X then
reduces at the native first-row address. -/
namespace LogicUnity.CrossRepo.WideMixedLimit

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideCleanupLocal
open LogicUnity.CrossRepo.WideArchive (Slice)

def xRows (u v a c : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => xRows u v a c n++[firstRow u v a (c+n)]

theorem xRows_length (u v a c n : ℕ) : (xRows u v a c n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xRows,ih]

theorem xRows_even (u v a c n : ℕ) :
    ∀ r∈xRows u v a c n,suitable r.1=false := by
  induction n with
  | zero => simp [xRows]
  | succ n ih =>
    intro r hr
    rcases List.mem_append.mp hr with old|new
    · exact ih _ old
    · obtain rfl := List.mem_singleton.mp new
      simp [firstRow,X_head,suitable]

theorem firstRow_shift (u v a c n : ℕ) (uv : u<v) (va : v+1<a) (ac : a<c) :
    mapRow (sh c n) (firstRow u v a c)=firstRow u v a (c+n) := by
  have e (z : ℕ) (h : z<c) : sh c n z=z := by simp [sh,h]
  have e0 : sh c n c=c+n := by simp [sh]
  have e1 : sh c n (c+1)=c+n+1 := by simp [sh,show ¬c+1<c by omega]; omega
  simp [firstRow,X_head,mapRow,e u (by omega),e v (by omega),e (v+1) (by omega),e a ac,e0,e1]

private def xLayout (u v a c : ℕ) (uv : u<v) (va : v+1<a) (ac : a<c) : Layout :=
  suffixLayout c [firstRow u v a c] (by simp) (by
    intro r hr z hz
    obtain rfl := List.mem_singleton.mp hr
    change z≤c+1
    simp [firstRow,X_head] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)

private theorem layout_rows (u v a c : ℕ) (uv : u<v) (va : v+1<a) (ac : a<c) (n : ℕ) :
    (xLayout u v a c uv va ac).blocks c n=xRows u v a c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Layout.blocks,xRows,ih]
    change xRows u v a c n++[mapRow (sh c (c+1*n-c)) (firstRow u v a c)]=_
    rw [show c+1*n-c=n by omega,firstRow_shift _ _ _ _ _ uv va ac]

theorem mixed_E (P : Pat) (u v a c m : ℕ) (atC : P.length+1=c)
    (uv : u<v) (va : v+1<a) (ac : a<c) :
    E (mixedLimit P u v a c) m=some (P++xRows u v a c (2^m)) := by
  have hb : ∀ r∈[firstRow u v a c],∀ x∈r.1,x≤c+[firstRow u v a c].length := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    change x≤c+1
    simp [firstRow,X_head] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have e := E_suffix (h:=c) (U:=P) (B:=[firstRow u v a c]) atC (by omega)
    (by simp) hb (c+1) m
  change E (mixedLimit P u v a c) m=some (P++(xLayout u v a c uv va ac).blocks c (2^m)) at e
  rwa [layout_rows] at e

theorem mixed_child (P : Pat) (u v a c n : ℕ)
    (lo : 3<u) (uv : u<v) (va : v+1<a)
    (basePre : base<+:P) (st : Stable P)
    (read0 : (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present P) :
    Replay 1 (P++xRows u v a c (n+1))
      (P++xRows u v a c n++[nodeRow a (c+n)]) ∧
      case (P++xRows u v a c n++[nodeRow a (c+n)])=.limit := by
  let Q := P++xRows u v a c n
  let X := firstRow u v a (c+n)
  let R := nodeRow a (c+n)
  have incl : P<+:Q := List.prefix_append ..
  have size : Q.length≠1 := by
    have big : 2≤Q.length := (basePre.trans incl).length_le
    omega
  have adeq : a≠0 := by omega
  have cp : copied (Q++[X])=some (Q++[R]) :=
    one_copy (i:=v) rfl rfl (by change 5≤6; decide) size (read0.extend incl)
      (firstRow_map lo uv (by omega)) (by simp [R,nodeRow,adeq])
  have cs := case_of_copy size cp (by simp [X,firstRow,X_head,show u≠0 by omega])
    (by simp [X,firstRow,X_head])
  have stableQ := stable_even_suffix st (xRows_even u v a c n)
  have mv := unchanged_completion stableQ (by simp [R,nodeRow,adeq,suitable]) cp
  constructor
  · simpa only [xRows,List.append_assoc,Q,X,R] using
      (Replay.transient cs mv (.done _))
  · obtain ⟨D,h⟩ := basePre.trans incl
    change case (Q++[nodeRow a (c+n)])=.limit
    rw [←h,case_node]
    simp [adeq]

theorem mixed_rank_iff (P : Pat) (u v a c : ℕ) (addr : P.length+1=c)
    (lo : 3<u) (uv : u<v) (va : v+1<a) (ac : a<c)
    (basePre : base<+:P) (st : Stable P)
    (read0 : (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present P) :
    (∃ α, HasRankRaw (mixedLimit P u v a c) α) ↔
      ∀ m : ℕ, ∃ α, let n := 2^(m+1)-1
        HasRankRaw (P++xRows u v a c n++[nodeRow a (c+n)]) α := by
  have ma : case (mixedLimit P u v a c)=.limit := by
    obtain ⟨D,h⟩ := basePre.trans (List.prefix_append P [firstRow u v a c])
    change case ((P++[firstRow u v a c])++[nodeRow c (c+1)])=.limit
    rw [←h,case_node]
    simp [show c≠0 by omega]
  have spec (m : ℕ) :
      ∃ B, E (mixedLimit P u v a c) (m+1)=some B ∧
        Replay 1 B (P++xRows u v a c (2^(m+1)-1)++[nodeRow a (c+(2^(m+1)-1))]) := by
    let n := 2^(m+1)-1
    have h : n+1=2^(m+1) := by dsimp [n]; have := Nat.two_pow_pos (m+1); omega
    refine ⟨P++xRows u v a c (n+1),?_,(mixed_child P u v a c n lo uv va basePre st read0).1⟩
    rw [h]
    exact mixed_E P u v a c (m+1) addr uv va ac
  classical
  choose B e replay using spec
  have hr {α : Ordinal.{0}} :
      HasRankRaw (mixedLimit P u v a c) α ↔
        ∃ f : ℕ → Ordinal.{0}, (∀ m,
            HasRankRaw (P++xRows u v a c (2^(m+1)-1)++[nodeRow a (c+(2^(m+1)-1))]) (f m)) ∧
          α=⨆ m,f m :=
    limit_rank_iff_replay ma e replay
  constructor
  · rintro ⟨α,h⟩
    obtain ⟨f,hf,_⟩ := hr.mp h
    exact fun m=>⟨f m,hf m⟩
  · intro h
    choose f hf using h
    exact ⟨⨆ m,f m,hr.mpr ⟨f,hf,rfl⟩⟩

end LogicUnity.CrossRepo.WideMixedLimit

#print axioms LogicUnity.CrossRepo.WideMixedLimit.mixed_E
#print axioms LogicUnity.CrossRepo.WideMixedLimit.mixed_rank_iff

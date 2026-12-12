import LogicUnity.CrossRepo.WideCleanupLocal

/-! The last long cleanup copies the retained index-two caller.
Its width sets the next two expansion lengths. This module
separates the archival hypothesis from the numeric conclusion. -/
namespace LogicUnity.CrossRepo.WideRetainedCaller

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideCompletionRibbon WideAlternatingSeam WideLimitPair
open LogicUnity.Lanes.AstraA6.BlockAmplification

/-- The used part of the early index-two window, excluding the
final X which becomes the temporary cleanup request. -/
def archived (p₀ p₁ p₂ k : ℕ) : Pat :=
  [X p₀ p₁ p₂] ++ ribbon [p₀] p₁ (p₂+1) ++
      tape p₁ p₂ (p₂+1) (p₂+4) k ++ lastPair p₁ p₂ (p₂+1) (p₂+4+3*k)

theorem archived_length (p₀ p₁ p₂ k : ℕ) :
    (archived p₀ p₁ p₂ k).length=3*(k+2) := by
  simp [archived,ribbon_length,tape_length,lastPair]
  omega

/-- The final long cleanup renames low addresses through the
current ribbon. Remaining used addresses move affinely. -/
def redirect (p₀ p₁ p₂ u v a x : ℕ) : ℕ :=
  if x=0 then u else if x=1 then v else if x=2 then v+1
  else if x=p₀ then v+2 else if x=p₁ then v+3
  else a+x-p₂

def caller (p₀ p₁ p₂ u v a k : ℕ) : Pat :=
  (archived p₀ p₁ p₂ k).map (mapRow (redirect p₀ p₁ p₂ u v a))

theorem caller_length (p₀ p₁ p₂ u v a k : ℕ) :
    (caller p₀ p₁ p₂ u v a k).length=3*(k+2) := by
  simp [caller,archived_length]

private theorem archived_entries {p₀ p₁ p₂ : ℕ} (k : ℕ)
    (lo : 2<p₀) (lt₀ : p₀<p₁) (lt₁ : p₁<p₂) :
    ∀ r∈archived p₀ p₁ p₂ k, ∀ x∈r.1,
      x=0 ∨ x=1 ∨ x=2 ∨ x=p₀ ∨ x=p₁ ∨ (p₂≤x ∧ x≤p₂+3*(k+2)) := by
  intro r hr x hx
  simp only [archived,List.mem_append,List.mem_singleton] at hr
  rcases hr with ((rfl|rib)|tab)|pair
  · simp [X] at hx
    omega
  · rcases ribbon_entries [p₀] p₁ (p₂+1) r rib x hx with rfl|rfl|rfl|hw|rfl|⟨lo,hi⟩
    · omega
    · omega
    · omega
    · simp at hw
      omega
    · omega
    · simp only [List.length_singleton] at hi
      omega
  · rcases tape_entries p₁ p₂ (p₂+1) (p₂+4) k r tab x hx with rfl|rfl|rfl|rfl|rfl|⟨lo,hi⟩ <;> omega
  · rcases lastPair_entries p₁ p₂ (p₂+1) (p₂+4+3*k) r pair x hx with rfl|rfl|rfl|rfl|rfl|⟨lo,hi⟩ <;> omega

theorem caller_bound {p₀ p₁ p₂ u v a : ℕ} (k : ℕ)
    (lo : 2<p₀) (lt₀ : p₀<p₁) (lt₁ : p₁<p₂)
    (uv : u≤v) (va : v+3<a) :
    ∀ r∈caller p₀ p₁ p₂ u v a k, ∀ x∈r.1, x≤a+3*(k+2) := by
  intro r hr x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have h := archived_entries k lo lt₀ lt₁ s hs y hy
  unfold redirect
  split_ifs <;> omega

/-- Width of the second expansion above the short cleanup,
provided the retained caller is the actual index-two copy.
The row bounds are proved for that copy, not assumed. -/
theorem two_stage_window
    (U : Pat) {p₀ p₁ p₂ u v a : ℕ} (k m t : ℕ)
    (pre : U.length+1=a) (alt : 3≤a)
    (lo : 2<p₀) (lt₀ : p₀<p₁) (lt₁ : p₁<p₂)
    (uv : u≤v) (va : v+3<a) :
    let W := caller p₀ p₁ p₂ u v a k
    let j := a+3*(k+2)
    let original := WideLimitPair.paired (U++W) a j
    ∃ C D, E original (m+1)=some C ∧ E C t=some D ∧
      D.length+1=a+(3*(k+2)+(2^(m+1)-1))*2^t := by
  let W := caller p₀ p₁ p₂ u v a k
  let j := a+3*(k+2)
  let q := 2^(m+1)-1
  have len : W.length=3*(k+2) := caller_length _ _ _ _ _ _ _
  have al : a<j := by dsimp [j]; omega
  have hl : a+W.length=j := by simp [len,j]
  have p : (U++W).length+1=j := by simp [len,j]; omega
  have bound : ∀ r∈W,∀ x∈r.1,x≤j := caller_bound k lo lt₀ lt₁ uv va
  have child : E (WideLimitPair.paired (U++W) a j) (m+1)=some ((U++W)++children a j (q+1)) := by
    rw [first_E _ _ _ _ p al (by omega)]
    rw [show q+1=2^(m+1) by exact Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))]
  refine ⟨_,_,child,second_E U W a j q t pre alt hl al bound,?_⟩
  simp only [List.length_append,transported_length,len]
  dsimp only [q]
  omega

private theorem E_one_twice (P B : Pat) (a j : ℕ)
    (pre : P.length+1=a) (alt : 3≤a) (pos : 0<B.length)
    (bd : ∀ r∈B,∀ x∈r.1,x≤a+B.length) :
    E ((P++B)++[nodeRow a j]) 1 =
      some (P++B++B.map (mapRow (sh a B.length))) := by
  have eq0 := E_suffix pre alt pos bd j 1
  let LayoutB := suffixLayout a B pos bd
  have eq : LayoutB.blocks a 2 = B++B.map (mapRow (sh a B.length)) := by
    have idmap : B.map (mapRow (sh a 0))=B := by
      have hideq : sh a 0=id := by funext x; simp [sh]
      rw [hideq]
      have : mapRow id=id := by funext r; simp [mapRow]
      rw [this,List.map_id]
    simp [LayoutB,Layout.blocks,suffixLayout,idmap]
  change E ((P++B)++[nodeRow a j]) 1=some (P++LayoutB.blocks a 2) at eq0
  rw [eq,←List.append_assoc] at eq0
  exact eq0

/-- The minimal first choice has only one surviving ordinary
child in each copied window at the second expansion. Its
next expansion therefore replays the archived block by
itself, without bringing a sibling along. -/
theorem minimal_third_window (U W : Pat) (a j t : ℕ)
    (pre : U.length+1=a) (alt : 3≤a) (len : a+W.length=j) (ha : a<j)
    (bound : ∀ r∈W,∀ x∈r.1,x≤j) :
    let k := 2^t-1
    let d := (W.length+1)*k
    let a' := a+d
    let j' := j+d
    let L := suffixLayout a (between W a j 1)
      (between_nonempty W a j 1 len ha) (between_bound W a j 1 len ha bound)
    let U' := U++L.blocks a k
    let W' := W.map (mapRow (sh a d))
    let Q := (U'++W')++[nodeRow a' j']
    E ((U++W)++children a j 2) t = some Q ∧
      E Q 1 = some (U'++W'++W'.map (mapRow (sh a' W'.length))) := by
  let k := 2^t-1
  let d := (W.length+1)*k
  let a' := a+d
  let j' := j+d
  let L := suffixLayout a (between W a j 1)
    (between_nonempty W a j 1 len ha) (between_bound W a j 1 len ha bound)
  let U' := U++L.blocks a k
  let W' := W.map (mapRow (sh a d))
  have kt : k+1=2^t := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))
  have wid : L.width=W.length+1 := by simp [L,suffixLayout,between,children_length]
  have loc : U'.length+1=a' := by
    have hl : (L.blocks a k).length=L.width*k := L.blocks_len le_rfl k
    simp [U',hl,wid,a',d]
    omega
  have T : mapRow (sh a d) (nodeRow a j)=nodeRow a' j' := by
    simp [nodeRow,mapRow,show a≠0 by omega,
      a',j',sh,show 0<a by omega,show 1<a by omega,show 2<a by omega,
      show ¬j<a by omega,show ¬j+1<a by omega]
    omega
  have last : L.atRow (a+L.width*k)=W'++[nodeRow a' j'] := by
    change (between W a j 1).map (mapRow (sh a (a+L.width*k-a)))=_
    rw [show a+L.width*k-a=d by rw [wid]; simp [d]]
    change (W++[nodeRow a j]).map (mapRow (sh a d))=_
    simp [W',T]
  constructor
  · have eq0 := second_E U W a j 1 t pre alt len ha bound
    rw [show (1:ℕ)+1=2 by decide] at eq0
    change E ((U++W)++children a j 2) t=some (U++L.blocks a (2^t)) at eq0
    rw [←kt,Layout.blocks,last] at eq0
    simpa only [List.append_assoc] using eq0
  · have bd' : ∀ r∈W',∀ x∈r.1,x≤a'+W'.length := by
      intro r hr x hx
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hyb := bound s hs y hy
      simp only [W',List.length_map,a',sh]
      split <;> omega
    exact E_one_twice U' W' a' j' loc (by dsimp [a']; omega)
      (by simp [W']; omega) bd'

end LogicUnity.CrossRepo.WideRetainedCaller

#print axioms LogicUnity.CrossRepo.WideRetainedCaller.minimal_third_window

#print axioms LogicUnity.CrossRepo.WideRetainedCaller.two_stage_window

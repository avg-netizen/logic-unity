import LogicUnity.CrossRepo.ImageCoreCofinalLiftBeyond


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# Positive universality of roofs beyond one fixed reachable interval

If a single triple ends at D, every high finite diagram occurs
positively among roofs of one earlier pair, strictly above the same
last reachable point. Its head may be chosen arbitrarily close below
the original head, and its pivot is exactly that original head.
All positive parameters below the head can be retained, and every
prescribed bound below the next positive stage can be exceeded.
-/

open ImageCoreReachMaxAndMinimalScreen
variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg
local notation "E" => reachMax reg

theorem before_next_test (v : a < D) (q : Ω) (e : q < posNext a) :
    ∃ H : Finset Ω, (∀ x ∈ H, x < D) ∧ ∀ f, PosCopy a H f → ∃ x ∈ H, q ≤ f x := by
  have ca := (Iio_leastPosCoreI_countable reg).mono
    (show Set.Iio a ⊆ Set.Iio D from fun _ l => l.trans v)
  have no : ¬PosCovers a q := fun t =>
    e.not_ge ((posNext_spec reg ca).2.2.1 _ t)
  unfold PosCovers at no
  push Not at no
  obtain ⟨G,k⟩ := no
  obtain ⟨g,h,u⟩ := leastPosCoreI_posCoreI reg G
  have sub (x) (i : x ∈ G) := Finset.mem_image_of_mem g i
  refine ⟨G.image g,?_,?_⟩
  · intro x i
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact u _ j
  intro f t
  obtain ⟨x,i,l⟩ := k _ (posCopy_comp v.le h sub t)
  exact ⟨_,sub _ i,l⟩

def TerminalRoofs (reg : Reg Ω) (a : Ω) (F G : Finset Ω) (q : Ω) :=
  ∃ r < a, (∀ x ∈ F, x < r) ∧ Pin r a ∧ reachMax reg r = reachMax reg a ∧
    ∃ f, PosCopy a (F ∪ G) f ∧ ∀ x ∈ G, q < f x ∧ f x < (leastPosCoreI reg) ∧
      Beyond reg r a (f x) ∧ Tests F (leastPosCoreI reg) (f x)

theorem terminal_roofs (t : Fact [a,b,D] 1) (low : ∀ x ∈ F, x < a)
    (high : ∀ x ∈ G, D ≤ x) (e : q < posNext a) :
    TerminalRoofs reg a F G q := by
  obtain ⟨ab,bd⟩ := triple_shape t
  have ad := ab.trans bd
  have ed := reachMax_lt_D reg ad
  have v : Beyond reg a b D := ⟨ad,t,ed⟩
  obtain ⟨H,lH,wH⟩ := before_next_test ad q e
  let A := insert a (insert b (insert (E a) (H ∪ (F ∪ G))))
  have ia : a ∈ A := by simp [A]
  have ib : b ∈ A := by simp [A]
  have ie : E a ∈ A := by simp [A]
  have sh : H ⊆ A := by intro x i; simp [A,i]
  have sf : F ⊆ A := by intro x i; simp [A,i]
  have sg : G ⊆ A := by intro x i; simp [A,i]
  obtain ⟨g,k,s⟩ := leastPosCoreI_posCoreI reg A
  have sub (x) (i : x ∈ A) := Finset.mem_image_of_mem g i
  have below (x) (i : x ∈ A.image g) : x < D := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact s _ j
  obtain ⟨r,u,m,h,d,f,p,_,_,z,_,y⟩ := v.reflect low below
  have j := posCopy_comp ad.le k sub p
  have j' : PosCopy a (F ∪ G) (f ∘ g) := posCopy_mono_subset j (Finset.union_subset sf sg)
  obtain ⟨x,i,l⟩ := wH _ (posCopy_mono_subset j sh)
  refine ⟨r,u,m,h,d,_,j',?_⟩
  intro c o
  have dc := high c o
  have ac : Fact [a,b,c] 1 := lift_fact (xs:=[a,b])
    ⟨dc,Local.of_covers (leastPosCoreI_posCoreI reg)⟩ t
  have tr := k.2.2 [a,b,c] 1 (by simp [ia,ib,sg o]) ac
  simp only [List.map_cons,List.map_nil,k.2.1 _ ia ad,k.2.1 _ ib bd] at tr
  have ec := (k.2.1 _ ie ed).symm.trans_lt (k.1 _ ie _ (sg o) (ed.trans_le dc))
  have v' : Beyond reg a b (g c) := ⟨ad,tr,ec⟩
  have test : Tests F D c := fun _ _ b => ⟨b.1,
    lift_fact ⟨dc,Local.of_covers (leastPosCoreI_posCoreI reg)⟩ b.2⟩
  exact ⟨l.trans_lt (j.1 _ (sh i) _ (sg o) ((lH _ i).trans_le dc)),
    z _ (sub _ (sg o)),y _ (sub _ (sg o)) v',test.transfer j sf low (sg o)⟩

def Nest (reg : Reg Ω) : ℕ → Ω → Prop
  | 0, _ => True
  | n+1, a => Accum a (fun r => reachMax reg r = reachMax reg a ∧
      Wide reg r a ∧ Nest reg n r)

theorem nest_of_roofs {u : ℕ → Ω} (v : ∀ i ≤ n, Beyond reg a b (u i))
    (t : ∀ i j, i < j → j ≤ n → u i < u j) : Nest reg n a := by
  induction n generalizing u a b with
  | zero => exact True.intro
  | succ n ih =>
    rw [Nest]
    intro F low
    let G := (Finset.range (n+1)).image u
    have sub (i) (j : i ≤ n) : u i ∈ G :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have small (x) (i : x ∈ G) : x < u (n+1) := by
      obtain ⟨j,k,rfl⟩ := Finset.mem_image.mp i
      exact t _ _ (Finset.mem_range.mp k) le_rfl
    obtain ⟨r,l,m,_,e,f,p,_,_,_,_,k⟩ := (v _ le_rfl).reflect low small
    have rows (i) (j : i ≤ n) := k _ (sub _ j) (v _ (by omega))
    exact ⟨r,l,m,e,(rows 0 (by omega)).wide,ih (u:=f ∘ u) rows
      (fun i j d q => p.1 _ (sub _ (d.le.trans q)) _ (sub _ q) (t _ _ d (by omega)))⟩

theorem terminal_nest (t : Fact [a,b,D] 1) (n : ℕ) : Nest reg n a := by
  cases n with
  | zero => exact True.intro
  | succ n =>
    rw [Nest]
    intro F low
    let u := run reg D
    let G := (Finset.range (n+1)).image u
    have sub (i) (j : i ≤ n) : u i ∈ G :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have high (x) (i : x ∈ G) : D ≤ x := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp i
      exact run_ge reg _ _
    have ad := (triple_shape t).1.trans (triple_shape t).2
    obtain ⟨r,l,m,_,e,f,p,v⟩ := terminal_roofs t low high (reachMax_lt_posNext reg ad)
    have rows (i) (j : i ≤ n) := (v _ (sub _ j)).2.2.1
    exact ⟨r,l,m,e,(rows 0 (by omega)).wide,nest_of_roofs (u:=f ∘ u) rows
      (fun i j d q => p.1 _ (Finset.mem_union_right _ (sub _ (d.le.trans q)))
        _ (Finset.mem_union_right _ (sub _ q)) (run_strict reg _ d))⟩

theorem terminal_nest_cofinal (v : Contact D) (n : ℕ) : Accum D (Nest reg n) := by
  intro F low
  obtain ⟨a,b,t,m,_⟩ := v _ low
  exact ⟨a,(triple_shape t).1.trans (triple_shape t).2,m,terminal_nest t _⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.terminal_roofs
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.nest_of_roofs
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.terminal_nest
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.terminal_nest_cofinal

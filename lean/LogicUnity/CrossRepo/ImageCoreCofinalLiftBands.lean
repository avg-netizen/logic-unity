import LogicUnity.CrossRepo.ImageCoreCofinalLiftWidths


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
# Exact upper bounds on the roofs of marked predecessors

The points immediately above a head of width n cannot be pinned
by that head through offset n. Each is the roof of a triple from a
predecessor with an absolute finite bound on its widths. Pinning the
roof would transport the triple to a limit, contrary to the bound.

Every finite list of exact widths can be assigned to predecessors of
one pivot below D, in an arbitrary order, retaining all prescribed
positive terminal tests on the pivot, its finite band and the heads.
-/

variable {reg : Reg Ω}

theorem run_index (v : a < x) (u : x ≤ run reg a n) :
    ∃ i < n, run reg a (i+1) = x := by
  induction n with
  | zero => exact (v.not_ge u).elim
  | succ n ih =>
    rcases u.lt_or_eq with t|e
    · obtain ⟨i,l,w⟩ := ih (le_of_not_gt fun r => (run_cov reg a n).2 r t)
      exact ⟨i,Nat.lt_succ_of_lt l,w⟩
    exact ⟨_,Nat.lt_succ_self _,e.symm⟩

theorem run_below (reg : Reg Ω) (v : x < a) (u : ∀ y, ¬ y ⋖ a) (n : ℕ) :
    run reg x n < a := by
  by_contra! t
  obtain ⟨p,q⟩ := run_limit reg v t
  exact u _ q

theorem Width.interval (w : Width reg n a b) (v : b < z) (e : z ≤ run reg b (n+1)) :
    Fact [a,b,z] 1 := by
  obtain ⟨i,j,rfl⟩ := run_index v e
  exact (w.mono (Nat.le_of_lt_succ j)).row

/-- A cap is global in the pivot as well as in the roof. -/
def Cap (reg : Reg Ω) (n : ℕ) (r : Ω) := ∀ y, ¬Width reg (n+1) r y

theorem Cap.bound (t : Cap reg n a) (h : Fact [a,b,c] 1) : c ≤ run reg b (n+1) :=
  le_of_not_gt fun l => t _ ⟨_,l,h⟩

theorem Cap.no_limit (t : Cap reg n a) (u : ∀ y, ¬y ⋖ c) (b : Ω) :
    ¬Fact [a,b,c] 1 :=
  fun h => (run_below reg (triple_shape h).2 u _).not_ge (t.bound h)

theorem Cap.no_pin (t : Cap reg n r) (h : Fact [r,x,z] 1) (v : r < a) :
    ¬Pin a z := by
  intro k
  obtain ⟨u,w⟩ := triple_shape h
  obtain ⟨f,j,e,_⟩ := k.test (F:={r,x,z}) (by simp [w.le,(u.trans w).le])
  have q := j.2.2 [r,x,z] 1 (by simp) h
  simp only [List.map_cons,List.map_nil,e,j.2.1 _ (by simp) v] at q
  exact t.no_limit k.no_prev _ q

theorem Width.no_short_pin (w : Width reg n a b) (v : z ≤ run reg a n) :
    ¬Pin a z := by
  intro t
  cases n with
  | zero => exact t.lt.not_ge v
  | succ n =>
    obtain ⟨r,l,_,j,c⟩ := w.marker (F:=∅) (by simp)
    exact (show Cap reg n r from c).no_pin (j.interval t.lt v) l t

theorem Width.gap (w : Width reg n a b) : run reg a n < b :=
  lt_of_not_ge fun e => w.no_short_pin e w.pin

theorem Width.blank (w : Width reg n a b) (ax : a ≤ x) (u : z ≤ run reg a (n+1)) :
    ¬Fact [x,y,z] 1 := by
  intro h
  obtain ⟨xy,yz⟩ := triple_shape h
  have e := le_of_not_gt fun t => (run_cov reg a n).2 t (yz.trans_le u)
  rcases ax.eq_or_lt with rfl|l
  · exact w.no_short_pin e ⟨_,h⟩
  obtain ⟨r,k⟩ := run_limit reg l (xy.le.trans e)
  exact no_triple_succ k _ _ h

theorem Width.cover (w : Width reg n a b) : Reach a (run reg b (n+1)) := by
  refine ⟨w.lt.le.trans (run_ge reg _ _),?_⟩
  intro F low
  obtain ⟨f,u,_,t⟩ := w.test (F:=F)
    (fun _ i => le_of_not_gt fun l => (run_cov reg _ _).2 l (low _ i))
  have lim (x) (i : x ∈ F.image f) : x < b := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact (t _ j).trans_lt w.gap
  obtain ⟨g,k,v⟩ := w.pin.reach.2 _ lim
  have s (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨g ∘ f,posCopy_comp le_rfl u s k,fun _ i => v _ (s _ i)⟩

theorem width_of_many (w : Many F b d (n+1) a) :
    ∃ p, Inside F b d p ∧ Width reg n a p := by
  obtain ⟨_,p,q,e,h,k⟩ := w
  have t (i) (j : i ≤ n) : run reg p i < q i := by
    induction i with
    | zero => exact (triple_shape (h 0 (by omega)).2).2
    | succ i ih =>
      exact (le_of_not_gt fun l => (run_cov reg p i).2 (ih (by omega)) l).trans_lt
        (k i _ (by omega) (by omega))
  exact ⟨_,e,_,t _ le_rfl,(h _ (by omega)).2⟩

structure Band (reg : Reg Ω) (F G : Finset Ω) (b d : Ω) (n : ℕ) (w : Ω → ℕ)
    (a : Ω) (g : Ω → Ω) : Prop where
  wide : ∃ y, Width reg (n+1) a y
  tail : ∀ i ≤ n+1, Inside F b d (run reg a i)
  strict : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y
  width : ∀ x ∈ G, Width reg (w x) (g x) a
  cap : ∀ x ∈ G, Cap reg (w x) (g x)
  test : ∀ x ∈ G, Inside F b d (g x)

theorem Width.assign (t : Width reg (n+1) a p) (v : b < a)
    (w : Ω → ℕ) (bound : ∀ x ∈ G, w x ≤ n) :
    ∃ g : Ω → Ω, (∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y) ∧
      ∀ x ∈ G, b < g x ∧ Width reg (w x) (g x) a ∧ Cap reg (w x) (g x) := by
  classical
  induction G using Finset.induction_on_max with
  | empty => exact ⟨id,by simp,by simp⟩
  | insert x G lt ih =>
    obtain ⟨g,m,h⟩ := ih (fun _ i => bound _ (Finset.mem_insert_of_mem i))
    have small (y) (i : y ∈ insert b (G.image g)) : y < a := by
      rcases Finset.mem_insert.mp i with e|e
      · exact e.trans_lt v
      obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp e
      exact (h _ j).2.1.lt
    obtain ⟨r,_,u,d,e⟩ := (t.mono (Nat.succ_le_succ (bound x (Finset.mem_insert_self _ _)))).marker small
    let f (y) := if y = x then r else g y
    have eq (y) (i : y ∈ G) : f y = g y := if_neg (lt _ i).ne
    have fx : f x = r := if_pos rfl
    refine ⟨f,?_,?_⟩
    · intro y i z j l
      have iy : y ∈ G := (Finset.mem_insert.mp i).resolve_left fun w =>
        (w.symm.trans_lt l).not_ge ((Finset.mem_insert.mp j).elim Eq.le (fun s => (lt _ s).le))
      rw [eq y iy]
      rcases Finset.mem_insert.mp j with rfl|j
      · rw [fx]; exact u _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ iy))
      rw [eq z j]; exact m _ iy _ j l
    intro z i
    rcases Finset.mem_insert.mp i with rfl|j
    · rw [fx]; exact ⟨u _ (Finset.mem_insert_self _ _),d,e⟩
    rw [eq z j]; exact h z j

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem exists_band (low : ∀ x ∈ F, x ≤ b) (v : b < D)
    (w : Ω → ℕ) (bound : ∀ x ∈ G, w x ≤ n) :
    ∃ a g, Band reg F G b D n w a g := by
  obtain ⟨a,m⟩ := exists_earliest reg (n+2) (fun _ i => (low _ i).trans_lt v) v
  obtain ⟨p,u,t⟩ := width_of_many (reg:=reg) m.1
  have first := m.1.1
  obtain ⟨g,e,s⟩ := t.assign first.1 w bound
  refine ⟨a,g,⟨p,t⟩,?_,e,fun _ i => (s _ i).2.1,fun _ i => (s _ i).2.2,?_⟩
  · intro j l
    have ap := ((run_strict reg a).monotone l).trans t.gap.le
    have reach := t.pin.reach.trim (run_ge reg a _) ap
    exact ⟨first.1.trans_le (run_ge reg _ _),ap.trans_lt u.2.1,
      fun _ _ q => ⟨q.1,lift_fact reach (first.2.2 _ _ q).2⟩⟩
  intro x i
  obtain ⟨r,d,_⟩ := s _ i
  exact ⟨r,d.lt.trans first.2.1,fun _ _ q =>
    d.pin.terminal (fun _ j => (low _ j).trans_lt r) (first.2.2 _ _ q)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.no_short_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.blank
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.cover
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.exists_band

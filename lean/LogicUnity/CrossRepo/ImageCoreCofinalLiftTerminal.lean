import LogicUnity.CrossRepo.ImageCoreCofinalLiftFans
import LogicUnity.CrossRepo.ImageCoreCofinalLiftPins

/-!
# Positive copying with the last point prescribed

For a fixed pivot b above D, a pin b ↦ D is an assertion about all
positive diagrams in the closed segment through b. At a proper positive
limit the parameters disappear and only diagrams in [D,b] need tests.
For the second successor, even the full test with parameters reduces
to two points witnessing a single triple ending at D.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

theorem pos_paste (s : Stopped d) (lo : ∀ x ∈ F, x < d) (hi : ∀ y ∈ G, d ≤ y)
    (u : ∀ x ∈ F, ∀ y ∈ G, x < g y) (k : PosCopy d G g)
    (w : ∀ y ∈ G, ∀ xs l, TerminalType F y xs l → TerminalType F (g y) xs l) :
    PosCopy d (F ∪ G) (fun x => if x < d then x else g x) := by
  let h (x) := if x < d then x else g x
  have left (x) (j : x ∈ F) : h x = x := if_pos (lo _ j)
  have right (x) (j : x ∈ G) : h x = g x := if_neg (hi _ j).not_gt
  have mono : ∀ x ∈ F ∪ G, ∀ y ∈ F ∪ G, x < y → h x < h y := by
    intro x hx y hy t
    rcases Finset.mem_union.mp hx with i|i <;> rcases Finset.mem_union.mp hy with j|j
    · rw [left _ i,left _ j]; exact t
    · rw [left _ i,right _ j]; exact u _ i _ j
    · exact ((lo _ j).trans_le (hi _ i)).not_gt t |>.elim
    rw [right _ i,right _ j]; exact k.1 _ i _ j t
  refine ⟨mono,fun _ _ t => if_pos t,?_⟩
  intro ys l onFG v
  change Fact (ys.map h) l
  by_cases all : ∀ y ∈ ys, y ∈ G
  · rw [List.map_congr_left (g:=g) (fun y j => right _ (all _ j))]
    exact k.2.2 _ _ all v
  rcases lt_or_ge ys.length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
      ((shape_map_iff_of_strictMonoOn mono onFG).mp (fact_shape v))
  push Not at all
  obtain ⟨y,j,e⟩ := all
  have pre := Stopped.below s v n ⟨y,j,lo y ((Finset.mem_union.mp (onFG _ j)).resolve_right e)⟩
  have ne : ys ≠ [] := by intro t; simp [t] at n
  have sub (z) (i : z ∈ ys.dropLast) : z ∈ F :=
    (Finset.mem_union.mp (onFG _ (List.mem_of_mem_dropLast i))).resolve_right
      (fun q => (pre _ i).not_ge (hi _ q))
  have eq : ys.dropLast.map h = ys.dropLast :=
    (List.map_congr_left (g:=id) (fun z i => left _ (sub z i))).trans (List.map_id _)
  rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
  rcases Finset.mem_union.mp (onFG _ (List.getLast_mem ne)) with q|q
  · rw [left _ q,List.dropLast_append_getLast ne]; exact v
  rw [right _ q]
  exact (w _ q _ _ ⟨sub,by rw [List.dropLast_append_getLast ne]; exact v⟩).2

theorem low_type (s : Stopped d) (lo : ∀ x ∈ F, x < d)
    (t : Reach d b) (v : d ≤ y) (w : y ≤ b) :
    TerminalType F y = TerminalType F d := by
  funext xs l
  apply propext
  apply and_congr_right
  intro hx
  cases xs with
  | nil =>
    have no (z : Ω) : ¬ Fact ([] ++ [z]) l := by
      intro k
      have := (fact_shape k).2
      simp at this
      omega
    exact iff_of_false (no _) (no _)
  | cons p zs =>
    have pd := lo _ (hx _ List.mem_cons_self)
    exact t.interval v w (safe_of_stop pd.le (s p pd)) rfl (fun _ i => lo _ (hx _ i))

/-- The last point is prescribed, the image of the lower part is
required to lie above every given bound. -/
def AtTop (d b : Ω) : Prop :=
  ∀ G : Finset Ω, b ∈ G → (∀ y ∈ G, d ≤ y ∧ y ≤ b) → ∀ q < d,
    ∃ g, PosCopy d G g ∧ g b = d ∧ ∀ y ∈ G, q < g y

theorem Pin.coherent (h : Pin d b) (lo : ∀ x ∈ F, x < d) (_hb : b ∈ G)
    (hi : ∀ y ∈ G, d ≤ y ∧ y ≤ b) :
    ∃ g, PosCopy d G g ∧ g b = d ∧ (∀ x ∈ F, ∀ y ∈ G, x < g y) ∧
      ∀ y ∈ G, ∀ xs l, TerminalType F y xs l → TerminalType F (g y) xs l := by
  have lim (x) (i : x ∈ F ∪ G) : x ≤ b := by
    rcases Finset.mem_union.mp i with j|j
    exacts [(lo _ j).le.trans h.lt.le,(hi _ j).2]
  obtain ⟨g,u,v,_⟩ := h.test lim
  have sub : F ⊆ F ∪ G := Finset.subset_union_left
  have sub' : G ⊆ F ∪ G := Finset.subset_union_right
  refine ⟨g,posCopy_mono_subset u sub',v,?_,?_⟩
  · exact fun _ i _ j => (u.2.1 _ (sub i) (lo _ i)).symm.trans_lt
      (u.1 _ (sub i) _ (sub' j) ((lo _ i).trans_le (hi _ j).1))
  exact fun _ j _ _ w => ⟨w.1,positive_type lo u sub (sub' j) _ _ w.1 w.2⟩

theorem Pin.atTop (h : Pin d b) : AtTop d b := by
  intro G hb hi q l
  obtain ⟨g,k,e,u,_⟩ := h.coherent (F:={q}) (by simpa) hb hi
  exact ⟨g,k,e,u q (Finset.mem_singleton_self _)⟩

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

include reg in
theorem pin_iff (s : Stopped d) (v : d < b) : Pin d b ↔
    ∀ F G : Finset Ω, (∀ x ∈ F, x < d) → b ∈ G → (∀ y ∈ G, d ≤ y ∧ y ≤ b) →
      ∃ g, PosCopy d G g ∧ g b = d ∧ (∀ x ∈ F, ∀ y ∈ G, x < g y) ∧
        ∀ y ∈ G, ∀ xs l, TerminalType F y xs l → TerminalType F (g y) xs l := by
  constructor
  · exact fun h _ _ lo hb hi => h.coherent lo hb hi
  intro t
  have e := cov_step reg b
  refine ⟨_,(triple_iff v e.1).mpr ?_⟩
  intro H hb w
  let F := H.filter (· < d)
  let G := H.filter (d ≤ ·)
  have eq : F ∪ G = H := by
    ext x
    simp only [F,G,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun a => a.elim And.left And.left,fun i =>
      (lt_or_ge x d).imp (And.intro i) (And.intro i)⟩
  have up (x) (i : x ∈ H) : x ≤ b := le_of_not_gt fun q => e.2 q (w _ i)
  have lo (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ G) : d ≤ x ∧ x ≤ b :=
    ⟨(Finset.mem_filter.mp i).2,up _ (Finset.mem_filter.mp i).1⟩
  obtain ⟨g,k,m,u,j⟩ := t F G lo (Finset.mem_filter.mpr ⟨hb,v.le⟩) hi
  let f (x) := if x < d then x else g x
  have cf : PosCopy d H f := eq ▸ pos_paste s lo (fun _ i => (hi _ i).1) u k j
  have fb : f b = d := (if_neg v.not_gt).trans m
  refine ⟨f,cf,fb,?_⟩
  intro x hx
  rcases (up x hx).lt_or_eq with l|rfl
  · exact ((cf.1 _ hx _ hb l).trans_eq fb).trans (v.trans e.1)
  exact fb.trans_lt (v.trans e.1)

theorem proper_limit_pin (lim : ∀ n, positive reg n < D) (v : D < b) :
    Pin D b ↔ AtTop D b := by
  refine ⟨Pin.atTop,?_⟩
  intro t
  refine (pin_iff reg ((least_blocks reg).stopped reg) v).mpr ?_
  intro F G lo hb hi
  have e := (botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)
  let A := insert (botI reg) F
  have ne : A.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have m : A.max' ne < D := (Finset.mem_insert.mp (A.max'_mem ne)).elim
    (fun j => j.trans_lt e) (lo _)
  obtain ⟨n,w⟩ := cofinal reg m
  have bound (x) (i : x ∈ F) : x < positive reg n :=
    (A.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt w
  obtain ⟨g,k,j,u⟩ := t G hb hi _ (lim (n+1))
  refine ⟨g,k,j,fun x i y m => (bound x i).trans
    (((positive_mono reg (Nat.le_succ n)).trans_lt (u y m))),?_⟩
  exact fun y m xs l z => ⟨z.1,(positive_tops reg (l:=l) (fun _ i => bound _ (z.1 _ i))
    ((lim (n+1)).le.trans (hi y m).1) (u y m).le).mp z.2⟩


def Contact (d : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < d) →
    ∃ x y, Fact [x,y,d] 1 ∧ (∀ t ∈ F, t < x) ∧
      ∀ xs l, TerminalType F d xs l → TerminalType F x xs l ∧ TerminalType F y xs l

theorem contact_of_pair (s : Stopped d) (v : Fact [d,b,c] 1) (w : Pin d c) :
    Contact d := by
  intro F low
  obtain ⟨db,bc⟩ := triple_shape v
  let G : Finset Ω := {d,b,c}
  have hd : d ∈ G := by simp [G]
  have hb : b ∈ G := by simp [G]
  have hc : c ∈ G := by simp [G]
  have hi (x) (i : x ∈ G) : d ≤ x ∧ x ≤ c := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with m|m|m <;> rw [m]
    exacts [⟨le_rfl,w.lt.le⟩,⟨db.le,bc.le⟩,⟨w.lt.le,le_rfl⟩]
  obtain ⟨g,k,e,t,q⟩ := w.coherent low hc hi
  have j := k.2.2 [d,b,c] 1 (by simp [hd,hb,hc]) v
  simp only [List.map_cons,List.map_nil,e] at j
  refine ⟨g d,g b,j,fun _ i => t _ i _ hd,fun xs l u => ⟨q _ hd _ _ u,?_⟩⟩
  exact q _ hb _ _ (by rw [low_type s low w.reach db.le bc.le]; exact u)

theorem full_triple (h : Fact [x,y,z] 1) : Full ({x,y,z} : Finset Ω) := by
  intro xs m v s
  rcases lt_or_ge xs.length (m+2) with w|w
  · exact (fact_iff_shape_of_len_lt w).mpr s
  have sub : xs.Sublist [x,y,z] :=
    List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (s.1.imp ne_of_lt) (fun q i => by simpa using v q i))
      s.1 (fact_shape h).1
  have le := sub.length_le
  have ml := s.2.1
  have e : xs = [x,y,z] := sub.eq_of_length (by simp at le ⊢; omega)
  have m1 : m = 1 := by simp at le; omega
  rwa [e,m1]

/-- Any one triple ending at d suffices to receive the first three
successive coordinates, with the top sent to d. -/
theorem three_map (e : d ⋖ a) (j : a ⋖ b) (v : Fact [x,y,d] 1)
    (hi : ∀ t ∈ G, d ≤ t ∧ t ≤ b) :
    ∃ g, PosCopy d G g ∧ g b = d ∧ (∀ t ∈ G, g t = x ∨ g t = y ∨ g t = d) := by
  let g (t : Ω) := if t = d then x else if t = a then y else d
  have gd : g d = x := by simp [g]
  have ga : g a = y := by simp [g,e.1.ne']
  have gb : g b = d := by simp [g,j.1.ne',(e.1.trans j.1).ne']
  have cases' (t) (i : t ∈ G) : t = d ∨ t = a ∨ t = b := by
    rcases (hi t i).1.eq_or_lt with eq|dt
    · exact .inl eq.symm
    rcases (le_of_not_gt (fun w => e.2 dt w) : a ≤ t).eq_or_lt with eq|at'
    · exact .inr (.inl eq.symm)
    exact .inr (.inr ((hi _ i).2.eq_of_not_lt (fun u => j.2 at' u)))
  obtain ⟨xy,yd⟩ := triple_shape v
  have mono (t) (i : t ∈ G) (z) (q : z ∈ G) (l : t < z) : g t < g z := by
    rcases cases' _ i with q'|q'|q' <;> rcases cases' _ q with l'|l'|l' <;>
      rw [q',l'] at l ⊢ <;> simp only [gd,ga,gb]
    all_goals
      first
      | exact xy
      | exact yd
      | exact xy.trans yd
      | exact (l.false).elim
      | exact (e.1.not_gt l).elim
      | exact (j.1.not_gt l).elim
      | exact ((e.1.trans j.1).not_gt l).elim
  have rng (t) (i : t ∈ G) : g t = x ∨ g t = y ∨ g t = d := by
    rcases cases' _ i with q|q|q <;> rw [q] <;> simp [gd,ga,gb]
  refine ⟨g,⟨mono,fun _ i l => (l.not_ge (hi _ i).1).elim,?_⟩,gb,rng⟩
  intro zs l sub h
  apply full_triple v _ _ _ ((shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape h))
  intro t m
  obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
  simpa using rng r (sub _ k)

theorem mark_one (s : Stopped d) (k : Reach d (run reg d 1)) : Mark reg d 1 := by
  have t : d ⋖ run reg d 1 := run_cov reg d 0
  refine triple_at_next s t.1 (run_cov reg d 1) k ?_
  intro x dx y v
  obtain ⟨xy,yz⟩ := triple_shape v
  exact t.2 (dx.trans_lt xy) yz

theorem mark_two_of_contact (s : Stopped d) (q : Reach d (run reg d 2))
    (k : Contact d) : Mark reg d 2 := by
  have u : d < run reg d 2 := (run_strict reg d) (show 0 < 2 by decide)
  suffices v : Pin d (run reg d 2) from v.at_succ (run_cov reg d 2)
  refine (pin_iff reg s u).mpr ?_
  intro F G lo _ hi
  obtain ⟨x,y,m,t,j⟩ := k F lo
  obtain ⟨g,cg,e,w⟩ := three_map (run_cov reg d 0) (run_cov reg d 1) m hi
  obtain ⟨xy,yd⟩ := triple_shape m
  refine ⟨g,cg,e,?_,?_⟩
  · intro z i a h
    rcases w _ h with y'|y'|y' <;> rw [y']
    exacts [t _ i,(t _ i).trans xy,lo _ i]
  intro z hz xs l a
  rw [low_type s lo q (hi _ hz).1 (hi _ hz).2] at a
  rcases w _ hz with y'|y'|y' <;> rw [y']
  exacts [(j _ _ a).1,(j _ _ a).2,a]

/-- Anywhere in the component, two marks meeting at an endpoint
force the canonical second mark, and conversely. -/
theorem mark_two_iff_pair (s : Stopped d) :
    Mark reg d 2 ↔ ∃ b c, Fact [d,b,c] 1 ∧ Pin d c := by
  constructor
  · intro m
    have t := triple (show Fact [d,run reg d 2,run reg d 3] 1 from m)
    exact ⟨_,_,mark_one reg s (t.trim (run_ge reg d 1)
      (run_cov reg d 1).1.le),_,m⟩
  rintro ⟨b,c,v,w⟩
  obtain ⟨db,bc⟩ := triple_shape v
  have e : run reg d 1 ≤ b := le_of_not_gt fun x => (run_cov reg d 0).2 db x
  have j : run reg d 2 ≤ c := le_of_not_gt fun x => (run_cov reg d 1).2 (e.trans_lt bc) x
  exact mark_two_of_contact reg s (w.reach.trim (run_ge reg d _) j) (contact_of_pair s v w)

theorem mark_two_iff_contact : Mark reg D 2 ↔ Contact D := by
  have s := (least_blocks reg).stopped reg
  refine ⟨fun h => ?_,mark_two_of_contact reg s
    ⟨run_ge reg D _,Local.of_covers (leastPosCoreI_posCoreI reg)⟩⟩
  obtain ⟨_,_,u,v⟩ := (mark_two_iff_pair reg s).mp h
  exact contact_of_pair s u v

theorem proper_limit_mark_two (lim : ∀ n, positive reg n < D) :
    Mark reg D 2 ↔ ∀ q < D, ∃ x y, q < x ∧ Fact [x,y,D] 1 := by
  constructor
  · intro h q v
    obtain ⟨x,y,m,k,_⟩ := (mark_two_iff_contact reg).mp h {q} (by simpa)
    exact ⟨x,y,k q (Finset.mem_singleton_self _),m⟩
  intro h
  have u : D < run reg D 2 := (run_strict reg D) (show 0 < 2 by decide)
  suffices v : Pin D (run reg D 2) from v.at_succ (run_cov reg D 2)
  refine (proper_limit_pin reg lim u).mpr ?_
  intro G _ hi q v
  obtain ⟨x,y,qx,t⟩ := h q v
  obtain ⟨g,k,e,m⟩ := three_map (run_cov reg D 0) (run_cov reg D 1) t hi
  obtain ⟨xy,yd⟩ := triple_shape t
  refine ⟨g,k,e,?_⟩
  intro z hz
  rcases m _ hz with i|i|i <;> rw [i]
  exacts [qx,qx.trans xy,v]

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pin_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.proper_limit_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.mark_two_iff_pair
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.mark_two_iff_contact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.proper_limit_mark_two

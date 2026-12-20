import LogicUnity.CrossRepo.JointPinsClosureRestartPrepare

/-!
# Removing the exceptional interval from the child

The child has no exceptional roofs. An input through its
reach interval is already above the parent's restart cut.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {F U : Finset Ω} {f : Ω → Ω} {r w : Ω}

theorem RestartChild.terminal (H : RestartChild q w d a t c) (J : Exterior q t c U)
    (e : E n x y) (b : y n < c) (X : x n = d) (Y : d < y n)
    (G : PosCopy r d F f) (M : On F n x y)
    (Z : insert q U ⊆ F) (D : d ∈ F) (k : d ≤ f d) (v : f d ≤ a) :
    (∀ i < n, y i < d) ∧ At n x y d (f (y n)) := by
  classical
  rcases lt_or_ge a (y n) with l|l
  · obtain ⟨_,h,W⟩ := H.outer.cross J H.level H.sub e b (H.low.trans_eq X.symm)
      (X.le.trans H.high.le) l (H.past.trans H.high).le
    have V : PosCopy r q F f :=
      ⟨G.mono,fun _ m l => G.fix _ m (l.trans H.low),G.bound,G.keep⟩
    have Q := Z (Finset.mem_insert_self _ _)
    have g := k.trans (G.mono _ D _ (M _ le_rfl).2 Y).le
    have R := W _ _ _ (fun _ m => Z (Finset.mem_insert_of_mem m)) M V Q
      (G.fix _ Q H.low) (X.le.trans g)
    rw [X] at R
    exact ⟨fun _ j => (h _ j).trans H.low,R⟩
  have L (i) (j : i < n) : y i < d := by
    have s := (e.shape.left _ _ j le_rfl).trans_eq X
    exact lt_of_not_ge fun h => s.not_ge (H.pass e b j h
      ((e.shape.right _ _ j le_rfl).le.trans l))
  have V : Reach (f d) (f (y n)) :=
    G.keep _ _ _ (Reach.lower H.top.1 Y.le l) (fun _ _ => ⟨D,(M _ le_rfl).2⟩)
  have R : Reach d (f (y n)) := E.comp (Reach.lower H.top.1 k v) V
  refine ⟨L,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|j
  · exact R.congr (by intro i j; interval_cases i; simp)
      (by intro i j; interval_cases i; simp)
  have W := G.keep _ _ _ e M
  have A : d ≤ (f ∘ x) n := by simpa [X] using k
  have B (i) (j : i < n) : (f ∘ y) i < d :=
    (G.fix _ (M _ j.le).2 (L i j)).trans_lt (L i j)
  have E' := shorten_terminal W j R A B le_rfl (A.trans (W.shape.le _ le_rfl)) le_rfl
  refine E.congr E' ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
  · simp
  · simp [h.ne,G.fix _ (M _ h.le).1 ((e.shape.le _ h.le).trans_lt (L _ h))]
  · simp
  simp [h.ne,G.fix _ (M _ h.le).2 (L _ h)]

include hreg in
theorem RestartChild.keep (H : RestartChild q w d a t c) (J : Exterior q t c U)
    (e : E n x y) (b : y n < c) (m : On F n x y)
    (G : PosCopy r d F f) (Z : insert q U ⊆ F) (z : d ∈ F)
    (v : d ≤ f d) (g : f d ≤ a)
    (D : Ready d a n (f ∘ x) (f ∘ y)) :
    E n (Function.update f d d ∘ x) (Function.update f d d ∘ y) := by
  classical
  have W := G.keep _ _ _ e m
  rcases v.eq_or_lt with h|h
  · have U : Function.update f d d = f := by
      convert Function.update_eq_self d f using 1
      exact congrArg (Function.update f d) h
    rwa [U]
  by_cases L : ∃ i < n, y i = d
  · obtain ⟨i,j,r⟩ := L
    have X := (H.fixed_iff hreg e b j).mpr r
    have P := D.lower W j (by simpa [r] using h) (by simpa [r] using g)
      (by simp [r,X]) (by
        intro s k
        have l := (e.shape.right _ _ k j.le).trans_eq r
        exact (G.fix _ (m _ (k.le.trans j.le)).2 l).trans_lt l)
    exact P.congr (fun _ k => update_at_unique e.shape.left j.le X k)
      (fun _ k => update_at_unique e.shape.right j.le r k)
  have Y (i) (j : i < n) : y i ≠ d := fun e => L ⟨i,j,e⟩
  have X (i) (j : i < n) : x i ≠ d :=
    fun h => Y i j ((H.fixed_iff hreg e b j).mp h)
  have fix (r) (j : r ∈ F) (k : r ≤ d) : Function.update f d d r = r := by
    rcases k.eq_or_lt with rfl|l
    · simp
    rw [Function.update_of_ne l.ne]; exact G.fix _ j l
  by_cases l : y n = d
  · have U (i) (j : i ≤ n) : y i ≤ d := by
      rcases j.eq_or_lt with rfl|l'
      exacts [l.le,(e.shape.right _ _ l' le_rfl).le.trans l.le]
    exact e.congr (fun _ j => (fix _ (m _ j).1 ((e.shape.le _ j).trans (U _ j))).symm)
      (fun _ j => (fix _ (m _ j).2 (U _ j)).symm)
  by_cases B : x n = d
  · have b' := (B.ge.trans (e.shape.le _ le_rfl)).lt_of_ne (Ne.symm l)
    obtain ⟨K,P⟩ := H.terminal J e b B b' G m Z z h.le g
    refine E.congr P ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · simp [B]
    · rw [Function.update_of_ne j.ne]
      exact (fix _ (m _ j.le).1 ((e.shape.le _ j.le).trans (K _ j).le)).symm
    · simp [l]
    rw [Function.update_of_ne j.ne]
    exact (fix _ (m _ j.le).2 (K _ j).le).symm
  refine W.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [B]
  · simp [X _ j]
  · simp [l]
  simp [Y _ j]

include hreg in
theorem RestartChild.child (H : RestartChild q w d a t c) : Region d a c := by
  classical
  obtain ⟨U,J⟩ := H.outer.out
  refine ⟨H.high,H.sub.trans_lt H.outer.bound,H.top,
    fun _ _ _ e b _ j => H.proper e b j,?_,⟨_,H.exterior J⟩⟩
  suffices main : ∀ r ≤ c, ∀ n (x y : ℕ → Ω), E n x y → y n < r →
      ∀ i < n, d ≤ y i → y i ≤ a → FixThrough d n x y from main _ le_rfl
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro h n x y e b i j l v F low
    have z := b.trans_le h
    have o' := l.trans_lt (e.shape.right _ _ j le_rfl)
    let B := insert d (insert q (U ∪ F))
    have Z : insert q U ⊆ B := by
      intro x m
      rcases Finset.mem_insert.mp m with rfl|m
      · simp [B]
      simp [B,m]
    have D : d ∈ B := Finset.mem_insert_self _ _
    have M : F ⊆ B := fun _ m => by simp [B,m]
    obtain ⟨f,V,g,k,G⟩ := H.prepare hreg e z j l v (F:=B) (by
      intro u m
      simp only [B,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|m|m
      exacts [o',H.low.trans o',(J.1 _ m).trans_lt (H.low.trans o'),low _ m])
    have I := update_lower G D g
    refine ⟨Function.update f d d,⟨fun _ l _ h => I _ (M l) _ (M h),?_,?_,?_,?_⟩,?_⟩
    · intro u m l
      by_cases t : u = d
      · simp [t]
      rw [Function.update_of_ne t]
      exact V.fix _ (M m) l
    · intro s m w
      by_cases t : y s = d
      · have j' := m.lt_of_ne (fun l => (lt_irrefl _) (low _ (l ▸ w : y n ∈ F)))
        rw [t,Function.update_self,(H.fixed_iff hreg e z j').mpr t]
      rw [Function.update_of_ne t]
      exact V.pin _ m (M w)
    · intro u m
      by_cases t : u = d
      · rw [t,Function.update_self]; exact g.trans_lt (V.bound _ D)
      rw [Function.update_of_ne t]
      exact V.bound _ (M m)
    · intro m X Y e' mem
      have W : On B m X Y := fun _ j => ⟨M (mem _ j).1,M (mem _ j).2⟩
      have A := (V.bound _ (W _ le_rfl).2).trans_le (e.shape.le _ le_rfl)
      refine H.keep hreg J e' ((low _ (mem _ le_rfl).2).trans z) W G Z D g k ?_
      intro i j u v
      have E' := V.keep _ _ _ e' W
      exact fun _ l => (ih _ b z.le m _ _ E' A i j u.le v).response
        (u.trans (E'.shape.right _ _ j le_rfl)) l
    intro u m r
    rcases r.eq_or_lt with m'|m'
    · simp [m']
    rw [Function.update_of_ne m'.ne]
    exact G.fix _ (M m) m'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartChild.child


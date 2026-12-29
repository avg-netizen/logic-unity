import LogicUnity.CrossRepo.CodexEGuardGap
import LogicUnity.CrossRepo.JointPinsClosureFirstMove

/-!
# Consequences of a strict gap for finite spacing and pointwise minima

A gap supplies a common roof and arbitrarily long chains. A failed
right-roof extension forces the image of its predecessor to be large.
The resulting motion has room on each side of the moved target, so
a single reach reflects that configuration below the limit of walls.

The two realizations in `gap_minimum` have the same five-place demand.
Their pointwise minimum fails the demand. This leaves open the existence
of a different pointwise-least realization.
-/
namespace LogicUnity.CrossRepo.CodexEClosureMinimum

open JointPins JointPinsRoom JointPinsStageOne JointPinsCoreLocation
open RoadELeast RoadClosureETwoPins CodexEGuard
open JointPinsStageOneParamThreshold
open JointPinsFiniteGapRigidity
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {l h x z a b c d p q t : Ω} {n k : ℕ}

/-- The immediate successor, iterated a finite number of times. -/
noncomputable def successor (v : Ω) : Ω := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  exact Classical.choose (exists_covBy_of_noMaxOrder v)

theorem next_cov (v : Ω) : v ⋖ successor hreg v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  exact Classical.choose_spec (exists_covBy_of_noMaxOrder v)

noncomputable def advance (v : Ω) : ℕ → Ω
  | 0 => v
  | i+1 => successor hreg (advance v i)

theorem step (v : Ω) (i : ℕ) : advance hreg v i ⋖ advance hreg v (i+1) :=
  next_cov hreg _

theorem increasing (v : Ω) : StrictMono (advance hreg v) :=
  strictMono_nat_of_lt_succ fun i => (step hreg v i).lt

theorem base_le (v : Ω) (i : ℕ) : v ≤ advance hreg v i :=
  (increasing hreg v).monotone (Nat.zero_le i)

noncomputable def marks (v : Ω) (i : ℕ) : Finset Ω :=
  (Finset.range (i+1)).image (advance hreg v)

theorem mem_marks (v : Ω) (kn : k ≤ n) : advance hreg v k ∈ marks hreg v n :=
  Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le kn),rfl⟩

theorem marks_le (ht : t ∈ marks hreg a n) : t ≤ advance hreg a n := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  exact (increasing hreg a).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem marks_map {F : Finset Ω} {f : Ω → Ω} (P : PosMap F f)
    (A : marks hreg a n ⊆ F) : advance hreg (f a) n ≤ f (advance hreg a n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have sub : marks hreg a n ⊆ F := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact A (mem_marks hreg a (Nat.le_of_lt (Finset.mem_range.mp hi)))
    exact (step hreg (f a) n).ge_of_gt ((ih sub).trans_lt
      (P.mono _ (sub (mem_marks hreg a le_rfl)) _ (A (mem_marks hreg a le_rfl))
        (step hreg a n).lt))

/-- The last n+1 edges of a chain give a single motion with the same roof. -/
theorem jump (H : Long hreg l h (k+(n+1)) z) :
    ∃ v, Long hreg l h k v ∧ Motion (o) h v z ∧ advance hreg v n < z := by
  induction n generalizing z with
  | zero =>
    cases H with
    | next M G => exact ⟨_,G,M,M.1⟩
  | succ n ih =>
    cases H with
    | next M G =>
      obtain ⟨v,V,D,lt⟩ := ih G
      exact ⟨v,V,⟨D.1.trans M.1,D.2.comp M.2⟩,(step hreg v n).ge_of_gt lt |>.trans_lt M.1⟩

theorem spaced_chain (M : Move l h x z) (n : ℕ) :
    ∃ v w, l < v ∧ Motion (o) h v w ∧ advance hreg v n < w ∧ advance hreg w n < h := by
  have T := M.long hreg M.left M.inside (0+(n+1)+(n+1))
  obtain ⟨w,U,_,d⟩ := jump hreg (k := 0+(n+1)) (n := n) T
  obtain ⟨v,V,D,e⟩ := jump hreg (k := 0) (n := n) U
  exact ⟨v,w,(V.bounds hreg).1,D,e,d.trans (M.step.trans M.high)⟩

/-- One common row type for both finite descent and the five coordinates. -/
abbrev Pair (a b x c : Ω) : Prop :=
  E 2 (triple (o) a b) (triple (o) x c)

theorem relax (e : Pair hreg a b x c) (bd : b ≤ d) (dc : d ≤ c) :
    Pair hreg a d x c := by
  have g := e.weaken (e := d) (c := c) bd dc le_rfl
    (fun i hi => e.shape.right i 2 hi le_rfl) (.inl (by decide))
  refine g.congr ?_ ?_ <;> intro i hi <;> interval_cases i <;>
    simp [Function.update, triple, cons]

theorem pair_map {F : Finset Ω} {f : Ω → Ω} (P : PosMap F f)
    (e : Pair hreg a b x c) (fo : f (o) = (o))
    (O : (o) ∈ F) (A : a ∈ F) (B : b ∈ F) (X : x ∈ F) (C : c ∈ F) :
    Pair hreg (f a) (f b) (f x) (f c) := by
  have g := P.keep _ _ _ e (by
    intro i hi
    interval_cases i
    exacts [⟨O,O⟩,⟨A,X⟩,⟨B,C⟩])
  refine g.congr ?_ ?_ <;> intro i hi <;> interval_cases i <;> first | rfl | exact fo

theorem at_unit (M : Motion (o) h x z) :
    Pair hreg x (advance hreg x 1) z (advance hreg z 1) :=
  M.cover (step hreg z 0) (step hreg x 0)

theorem last_true (R : ℕ → Prop) (one : R 1) (hn : 1 ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ R j ∧ (j = n ∨ ¬R (j+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases r : R (n+1)
    · exact ⟨_,hn,le_rfl,r,.inl rfl⟩
    have k : 1 ≤ n := by
      by_contra! t
      obtain rfl : n = 0 := by omega
      exact r one
    obtain ⟨j,u,v,w,h⟩ := ih k
    exact ⟨j,u,v.trans (Nat.le_succ _),w,.inr (h.elim (fun e => e.symm ▸ r) id)⟩

/-- Failure at the next right roof is witnessed by a single finite test. -/
theorem failed (ox : (o) < x) (xb : x < b) (bz : b < z) (zt : z < t)
    (bad : ¬Pair hreg x b z t) :
    ∃ F : Finset Ω, (∀ v ∈ F, v < t) ∧
      ∀ f, PosMap F f → f (o) = (o) → f z = x → ∃ v ∈ F, b ≤ f v := by
  by_contra! H
  apply bad
  refine unfold_E.mpr ⟨⟨(trip_shape ox le_rfl xb).left,
    (trip_shape (ox.trans (xb.trans bz)) le_rfl zt).left,?_⟩,?_⟩
  · intro i hi
    interval_cases i
    exacts [le_rfl,(xb.trans bz).le,(bz.trans zt).le]
  intro F low
  obtain ⟨f,P,fo,fz,m⟩ := H F low
  refine ⟨f,P.mono,?_,?_,m,P.keep⟩
  · intro p _ hp
    exact (hp.not_ge (botElem_le hreg p)).elim
  intro i hi mem
  interval_cases i
  exacts [fo,fz,(lt_irrefl _ (low _ mem)).elim]

/-- Transfer a row after testing the last successful right roof. -/
theorem descend (hn : 1 ≤ n) (lx : l < x) (M : Motion (o) h x z)
    (xz : advance hreg x n < z) (zh : advance hreg z n < h)
    (up : ∀ {F : Finset Ω} {f : Ω → Ω}, PosMap F f → l ∈ F → z ∈ F → f z = x → l ≤ f l) :
    ∃ a b c, l < a ∧ advance hreg a n ≤ b ∧ b < x ∧ advance hreg x n ≤ c ∧
      c < h ∧ Pair hreg a b x c := by
  classical
  have one := relax hreg (at_unit hreg M) ((increasing hreg x).monotone hn)
    (xz.le.trans (base_le hreg z 1))
  obtain ⟨j,pos,le,e,last⟩ := last_true
    (fun i => Pair hreg x (advance hreg x n) z (advance hreg z i)) one hn
  have xb : x < advance hreg x n := increasing hreg x (show 0 < n from hn)
  have below := ((increasing hreg z).monotone le).trans_lt zh
  obtain ⟨D,bound,force⟩ : ∃ D : Finset Ω, (∀ v ∈ D, v ≤ advance hreg z j) ∧
      ∀ f, PosMap D f → f (o) = (o) → f z = x →
        j = n ∨ ∃ v ∈ D, advance hreg x n ≤ f v := by
    rcases last with eq|bad
    · exact ⟨∅,by simp,fun _ _ _ _ => .inl eq⟩
    obtain ⟨D,lo,H⟩ := failed hreg M.lo xb xz
      ((base_le hreg z j).trans_lt (step hreg z j).lt) bad
    exact ⟨D,fun v m => (step hreg z j).le_of_lt (lo v m),
      fun f P fo fz => .inr (H f P fo fz)⟩
  let F := insert (o) (insert l (D ∪ (marks hreg x n ∪ marks hreg z n)))
  have dF : D ⊆ F := by intro v hv; simp [F,hv]
  have X : marks hreg x n ⊆ F := by intro v hv; simp [F,hv]
  have Z : marks hreg z n ⊆ F := by intro v hv; simp [F,hv]
  have O : (o) ∈ F := by simp [F]
  have L : l ∈ F := by simp [F]
  have xx : x ∈ F := X (mem_marks hreg x (Nat.zero_le n))
  have zz : z ∈ F := Z (mem_marks hreg z (Nat.zero_le n))
  have B := X (mem_marks hreg x (le_refl n))
  have C := Z (mem_marks hreg z le)
  obtain ⟨f,r⟩ := M.2.respond F (by
    intro v hv
    simp only [F,Finset.mem_insert,Finset.mem_union] at hv
    rcases hv with rfl|rfl|hv|(hv|hv)
    exacts [M.lo.trans (M.1.trans M.hi),lx.trans (M.1.trans M.hi),
      (bound _ hv).trans_lt below,(marks_le hreg hv).trans_lt (xz.trans M.hi),
      (marks_le hreg hv).trans_lt zh])
  have P := posMap_of_response r
  have fo : f (o) = (o) := r.pin 0 (by decide) O
  have fz : f z = x := r.pin 1 (by decide) zz
  have g := pair_map hreg P e fo O xx B zz C
  rw [fz] at g
  refine ⟨_,_,_,(up P L zz fz).trans_lt (P.mono _ L _ xx lx),marks_map hreg P X,
    (P.mono _ B _ zz xz).trans_eq fz,?_,r.bound _ C,g⟩
  rcases force f (P.sub dF) fo fz with rfl|⟨v,hv,bv⟩
  · have u := marks_map hreg P Z
    rwa [fz] at u
  rcases (bound v hv).eq_or_lt with rfl|lt
  · exact bv
  exact bv.trans (P.mono _ (dF hv) _ C lt).le

theorem reflect_below (R : Reach l h) (ql : q < l)
    (la : l < a) (M : Motion (o) c a x) (ax : advance hreg a n < x)
    (xc : advance hreg x n ≤ c) (ch : c < h) :
    ∃ a' x' c', q < a' ∧ advance hreg a' n < x' ∧
      advance hreg x' n ≤ c' ∧ c' < l ∧ Motion (o) c' a' x' := by
  classical
  let F := insert (o) (insert q (insert c (marks hreg a n ∪ marks hreg x n)))
  have A : marks hreg a n ⊆ F := by intro v hv; simp [F,hv]
  have X : marks hreg x n ⊆ F := by intro v hv; simp [F,hv]
  have O : (o) ∈ F := by simp [F]
  have Q : q ∈ F := by simp [F]
  have C : c ∈ F := by simp [F]
  have aa : a ∈ F := A (mem_marks hreg a (Nat.zero_le n))
  have xx : x ∈ F := X (mem_marks hreg x (Nat.zero_le n))
  have ah := M.1.trans (M.hi.trans ch)
  obtain ⟨f,r⟩ := R.respond F (by
    intro v hv
    simp only [F,Finset.mem_insert,Finset.mem_union] at hv
    rcases hv with rfl|rfl|rfl|hv|hv
    exacts [M.lo.trans ah,ql.trans (la.trans ah),ch,
      (marks_le hreg hv).trans_lt (ax.trans (M.hi.trans ch)),
      (marks_le hreg hv).trans_lt (xc.trans_lt ch)])
  have P := posMap_of_response r
  have fo : f (o) = (o) := r.fix _ O ((botElem_le hreg q).trans_lt ql)
  have fq : f q = q := r.fix _ Q ql
  refine ⟨f a,f x,f c,fq.symm.trans_lt (P.mono _ Q _ aa (ql.trans la)),
    (marks_map hreg P A).trans_lt (P.mono _ (A (mem_marks hreg a le_rfl)) _ xx ax),
    (marks_map hreg P X).trans ?_,r.bound _ C,
    P.mono _ aa _ xx M.1,pair_map hreg P M.2 fo O aa C xx C⟩
  rcases xc.eq_or_lt with eq|lt
  · exact (congrArg f eq).le
  exact (P.mono _ (X (mem_marks hreg x le_rfl)) _ C lt).le

/-- Any prescribed positive finite spacing occurs cofinally below the limit of walls. -/
theorem spacing (H : Failure hreg l h a b x z) (hn : 1 ≤ n) (ql : q < l) :
    ∃ a' x' c', q < a' ∧ advance hreg a' n < x' ∧
      advance hreg x' n ≤ c' ∧ c' < l ∧ Motion (o) c' a' x' := by
  obtain ⟨v,w,lv,M,vw,wh⟩ := spaced_chain hreg H.move n
  obtain ⟨s,t,u,ls,st,tv,vu,uh,e⟩ := descend hreg hn lv M vw wh (by
    intro F f P L W fw
    have im : Reach (f l) (f w) := P.keep _ _ _
      (H.move.reach.lower (lv.trans M.1).le M.hi.le) fun _ _ => ⟨L,W⟩
    by_contra! low
    obtain ⟨r,fr,rl,G⟩ := H.walls _ low
    exact ((G.split im (rl.trans (lv.trans_eq fw.symm))).1).not_ge fr)
  have su := (base_le hreg s n).trans_lt (st.trans_lt tv)
  exact reflect_below hreg H.move.reach ql ls
    ⟨su,relax hreg e (tv.le.trans ((base_le hreg v n).trans vu)) le_rfl⟩
      (st.trans_lt tv) vu uh

/-- The sole row uses indices (0,1,2) on the left and (0,3,4) on the right. -/
def row : RowReq 5 := ⟨2,![0,1,2],![0,3,4]⟩

def demand : PosDemand 5 := {row}

noncomputable def values (a b x c : Ω) : Fin 5 → Ω := ![(o),a,b,x,c]

theorem realize (e : Pair hreg a b x c) (bx : b < x) :
    Realizes demand (values hreg a b x c) := by
  constructor
  · have oa : (o) < a := e.shape.left 0 1 (by decide) (by decide)
    have ab : a < b := e.shape.left 1 2 (by decide) le_rfl
    have xc : x < c := e.shape.right 1 2 (by decide) le_rfl
    have ob := oa.trans ab
    have ox := ob.trans bx
    have ax := ab.trans bx
    intro i j ij
    fin_cases i <;> fin_cases j <;>
      first | exact oa | exact ob | exact ox | exact ox.trans xc
            | exact ab | exact ax | exact ax.trans xc
            | exact bx | exact bx.trans xc | exact xc | exact absurd ij (by decide)
  intro r hr
  obtain rfl := Finset.mem_singleton.mp hr
  refine e.congr ?_ ?_ <;> intro i hi <;> interval_cases i <;> rfl

/-- A motion with two spare positions on each side of its target suffices. -/
theorem minimum_fails (M : Motion (o) h x z)
    (xz : advance hreg x 2 < z) (zh : advance hreg z 2 < h) :
    ∃ v w : Fin 5 → Ω, Realizes demand v ∧ Realizes demand w ∧
      v 0 = (o) ∧ w 0 = (o) ∧ v 4 < h ∧ w 4 < h ∧
      ¬Realizes demand (fun i => min (v i) (w i)) := by
  obtain ⟨a,b,c,oa,ab,bx,xc,ch,V⟩ := descend hreg (n := 2) (by decide) M.lo M xz zh
    (by intro F f _ _ _ _; exact botElem_le hreg _)
  have ax := (base_le hreg a 2).trans_lt (ab.trans_lt bx)
  have L : Motion (o) c a x :=
    ⟨ax,relax hreg V (bx.le.trans ((base_le hreg x 2).trans xc)) le_rfl⟩
  have W := (at_unit hreg L).comp (at_unit hreg M)
  have ub := (step hreg a 1).lt.trans_le ab
  have uz := (step hreg x 1).lt.trans xz
  refine ⟨_,_,realize hreg V bx,realize hreg W (ub.trans (bx.trans M.1)),rfl,rfl,ch,
    (step hreg z 1).lt.trans zh,?_⟩
  intro ok
  have bad : Pair hreg a (advance hreg a 1) x (min c (advance hreg z 1)) := by
    have e := ok.2 row (Finset.mem_singleton_self _)
    refine e.congr ?_ ?_
    · intro i hi
      change i ≤ 2 at hi
      interval_cases i
      exacts [min_self (o),min_self a,min_eq_right ub.le]
    intro i hi
    change i ≤ 2 at hi
    interval_cases i
    exacts [min_self (o),min_eq_left M.1.le,rfl]
  have gap : x ⋖ min c (advance hreg z 1) :=
    covBy_target_of_covBy_source bad (j := 1) (by decide) (step hreg a 0)
  exact gap.2 (step hreg x 0).lt
    (lt_min ((step hreg x 1).lt.trans_le xc) (uz.trans_le (base_le hreg z 1)))

/-- Both realizations lie strictly below the same limit witnessing the spacing conclusion. -/
theorem gap_minimum (bad : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ l h a b x z, Failure hreg l h a b x z ∧
      (∀ q < l, ∀ n : ℕ, 1 ≤ n → ∃ s t u, q < s ∧ advance hreg s n < t ∧
        advance hreg t n ≤ u ∧ u < l ∧ Motion (o) u s t) ∧
      ∃ v w : Fin 5 → Ω, Realizes demand v ∧ Realizes demand w ∧
        v 0 = (o) ∧ w 0 = (o) ∧ v 4 < l ∧ w 4 < l ∧
        ¬Realizes demand (fun i => min (v i) (w i)) := by
  obtain ⟨l,h,a,b,x,z,H⟩ := CodexEGuard.gap hreg bad
  have lh := H.move.inside.trans (H.move.step.trans H.move.high)
  obtain ⟨f,r⟩ := H.move.reach.respond {l} (by simp [lh])
  have ol := (botElem_le hreg _).trans_lt (show f l < l from r.bound l (by simp))
  obtain ⟨s,t,u,_,st,tu,ul,M⟩ := spacing hreg H (n := 3) (by decide) ol
  obtain ⟨v,w,V,W,vo,wo,vl,wl,no⟩ := minimum_fails hreg M
    ((step hreg s 2).lt.trans st) ((step hreg t 2).lt.trans_le tu)
  exact ⟨l,h,a,b,x,z,H,fun _ ql _ hn => spacing hreg H hn ql,
    v,w,V,W,vo,wo,vl.trans ul,wl.trans ul,no⟩

end LogicUnity.CrossRepo.CodexEClosureMinimum

#print axioms LogicUnity.CrossRepo.CodexEClosureMinimum.spacing
#print axioms LogicUnity.CrossRepo.CodexEClosureMinimum.minimum_fails
#print axioms LogicUnity.CrossRepo.CodexEClosureMinimum.gap_minimum


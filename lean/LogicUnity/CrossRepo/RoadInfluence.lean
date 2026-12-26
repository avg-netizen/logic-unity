import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Data.List.Infix
/-!
# How much one letter must know of the earlier ones

L is any set of words. After each beginning p the possible next letters a are ordered by `t p a`, ordinals below τ; the order may depend on p. Words are compared at the first difference, a beginning comes before its prolongations (`Below`).

`Leave w v`: w prolongs v, and its last letter is not the greatest one possible at its place.

* `lower`: if L is well-ordered (monotone into the ordinals), `Leave` is well-founded, and its rank ρ is at most the length of L.
* **`upper`**: if ρ falls along `Leave`, for example its rank, the words of L above v are embedded, in order, into ((1+τ)·ω)^(ρ(v)+1).
* `influence`: let λ be closed under a, b ↦ ((1+a)·ω)^(b+1). If τ < λ and ρ < λ, then L is shorter than λ. ε-numbers are closed in this sense (`eps_closed`).
* `closed_iff`: the ordinals below λ > 2 are closed under a ↦ a^ω and products exactly if λ = ω^ω^δ with δ a limit.
-/
namespace LogicUnity.CrossRepo.RoadInfluence
open Ordinal Order
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {A : Type} (t : List A → A → O) (L : Set (List A))

def Node (w : List A) : Prop := ∃ x ∈ L, w <+: x
def Below (x y : List A) : Prop := (∃ s, s ≠ [] ∧ y = x++s) ∨ ∃ u a b r s, x = u++a::r ∧ y = u++b::s ∧ t u a < t u b
def Leave (w v : List A) : Prop := ∃ r b a, w = v++r++[b] ∧ Node L w ∧ Node L (v++r++[a]) ∧ t (v++r) b < t (v++r) a

variable {t L}

/-! ## The rank is at most the length -/

/-- The least bound of the values above v. -/
noncomputable def top (L : Set (List A)) (g : List A → O) (v : List A) : O := ⨆ x : {x // x ∈ L ∧ v <+: x}, succ (g x)
theorem top_lt {g : List A → O} (mono : ∀ x ∈ L, ∀ y ∈ L, Below t x y → g x < g y) {w v : List A} (h : Leave t L w v) : top L g w < top L g v := by
  obtain ⟨r,b,a,rfl,_,⟨y,hy,q⟩,l⟩ := h
  obtain ⟨s,rfl⟩ := q
  have le : top L g (v++r++[b]) ≤ g (v++r++[a]++s) := Ordinal.iSup_le fun x => by
    obtain ⟨x,hx,s',rfl⟩ := x
    exact succ_le_of_lt (mono _ hx _ hy (.inr ⟨v++r,b,a,s',s,by simp,by simp,l⟩))
  exact (le.trans_lt (lt_succ _)).trans_le (Ordinal.le_iSup (fun x : {x // x ∈ L ∧ v <+: x} => succ (g x)) ⟨_,hy,by simp [List.append_assoc]⟩)
theorem leave_wf {g : List A → O} (mono : ∀ x ∈ L, ∀ y ∈ L, Below t x y → g x < g y) : WellFounded (Leave t L) :=
  Subrelation.wf (fun h => top_lt mono h) (InvImage.wf (top L g) Ordinal.lt_wf)
/-- **Lower bound.** -/
theorem lower {g : List A → O} (mono : ∀ x ∈ L, ∀ y ∈ L, Below t x y → g x < g y) [wf : IsWellFounded _ (Leave t L)] (v : List A) : IsWellFounded.rank (Leave t L) v ≤ top L g v := by
  induction v using wf.wf.induction with
  | h v ih =>
    rw [IsWellFounded.rank_eq]
    exact Ordinal.iSup_le fun w => succ_le_of_lt ((ih w w.2).trans_lt (top_lt mono w.2))

/-! ## The length is at most exponential in the rank -/

/-- Place i of x, counted after v, is left: a greater letter was possible. -/
def Left (t : List A → A → O) (L : Set (List A)) (v x : List A) (i : ℕ) : Prop := ∃ b s a, x = x.take i++b::s ∧ (x.take i).length = i ∧ Node L (v++x.take i++[a]) ∧ t (v++x.take i) b < t (v++x.take i) a

theorem base (τ : O) : 1 < (1+τ)*ω := by
  calc (1:O) < ω := one_lt_omega0
    _ = 1*ω := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left le_self_add _
theorem code_lt {τ c : O} (n : ℕ) (h : c < 1+τ) : (1+τ)*n+c < (1+τ)*ω := by
  calc (1+τ)*n+c < (1+τ)*n+(1+τ) := (add_lt_add_iff_left _).mpr h
    _ = (1+τ)*((n+1 : ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
    _ ≤ _ := mul_le_mul_right (natCast_lt_omega0 _).le _
theorem code_mono {M c d : O} {n m : ℕ} (h : c < M) (l : n < m ∨ n = m ∧ c < d) : M*n+c < M*m+d := by
  rcases l with l | ⟨rfl,l⟩
  · calc M*n+c < M*n+M := (add_lt_add_iff_left _).mpr h
      _ = M*((n+1 : ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
      _ ≤ M*m := mul_le_mul_right (by exact_mod_cast l) _
      _ ≤ _ := le_self_add
  · exact (add_lt_add_iff_left _).mpr l
theorem pair_lt {P c d e f : O} (h : c < d) (he : e < P) : P*c+e < P*d+f :=
  calc P*c+e < P*c+P := (add_lt_add_iff_left _).mpr he
    _ = P*(succ c) := (mul_succ _ _).symm
    _ ≤ P*d := mul_le_mul_right (succ_le_of_lt h) _
    _ ≤ _ := le_self_add

/-- **Upper bound.** ρ is any function that falls along `Leave`, for example its rank. -/
theorem upper {τ : O} (ht : ∀ p a, t p a < τ) {ρ : List A → O} (hρ : ∀ w v, Leave t L w v → ρ w < ρ v) (v : List A) :
    ∃ g : List A → O, (∀ x, v++x ∈ L → g x < ((1+τ)*ω)^(succ (ρ v))) ∧ ∀ x y, v++x ∈ L → v++y ∈ L → Below (fun p => t (v++p)) x y → g x < g y := by
  classical
  have wf : WellFounded (Leave t L) := Subrelation.wf (fun h => hρ _ _ h) (InvImage.wf ρ Ordinal.lt_wf)
  induction v using wf.induction with
  | h v ih =>
    choose! G G1 G2 using ih
    set κ := (1+τ)*ω with hκ
    set P := κ^(ρ v) with hP
    have κ0 : 0 < κ := zero_lt_one.trans (base τ)
    have P0 : 0 < P := Ordinal.opow_pos _ κ0
    -- the first place that is left, or the length
    let pl : List A → ℕ := fun x => if h : ∃ i, Left t L v x i then Nat.find h else x.length
    let cd : List A → O := fun x => if h : ∃ i, Left t L v x i then 1+t (v++x.take (Nat.find h)) ((Nat.find_spec h).choose) else 0
    let rs : List A → O := fun x => if h : ∃ i, Left t L v x i then G (v++x.take (Nat.find h)++[(Nat.find_spec h).choose]) ((Nat.find_spec h).choose_spec.choose) else 0
    -- what they are at a first place
    have first {x r s : List A} {b : A} (e : x = r++b::s) (l : Left t L v x r.length) (m : ∀ i < r.length, ¬ Left t L v x i) :
        pl x = r.length ∧ cd x = 1+t (v++r) b ∧ rs x = G (v++r++[b]) s := by
      have h : ∃ i, Left t L v x i := ⟨_,l⟩
      have f : Nat.find h = r.length := (Nat.find_eq_iff h).mpr ⟨l,m⟩
      have tk : x.take (Nat.find h) = r := by rw [f,e]; simp
      have sp := (Nat.find_spec h).choose_spec.choose_spec.choose_spec.1
      have q := e.symm.trans (sp.trans (congrArg (· ++ (_ :: _)) tk))
      simp only [List.append_cancel_left_eq,List.cons.injEq] at q
      refine ⟨by simp only [pl,dif_pos h,f],?_,?_⟩
      · simp only [cd,dif_pos h]; exact congrArg (1+·) (congrArg₂ (fun p a => t (v++p) a) tk q.1.symm)
      · simp only [rs,dif_pos h]; exact congr (congrArg G (congrArg₂ (fun p a => v++p++[a]) tk q.1.symm)) q.2.symm
    have none {x : List A} (h : ¬ ∃ i, Left t L v x i) : pl x = x.length ∧ cd x = 0 ∧ rs x = 0 := by simp only [pl,cd,rs,dif_neg h,and_self]
    have cases (x : List A) : (¬ ∃ i, Left t L v x i) ∨ ∃ r b s, x = r++b::s ∧ Left t L v x r.length ∧ ∀ i < r.length, ¬ Left t L v x i := by
      by_cases h : ∃ i, Left t L v x i
      · obtain ⟨b,s,a,e,k,_⟩ := Nat.find_spec h
        refine .inr ⟨_,b,s,e,by rw [k]; exact Nat.find_spec h,fun i hi => ?_⟩
        rw [k] at hi; exact Nat.find_min h hi
      · exact .inl h
    have child {x r s : List A} {b : A} (hx : v++x ∈ L) (e : x = r++b::s) (l : Left t L v x r.length) : Leave t L (v++r++[b]) v := by
      obtain ⟨b',s',a,e',_,n,q⟩ := l
      have tk : x.take r.length = r := by rw [e]; simp
      rw [tk] at e' n q
      have k := e.symm.trans e'
      simp only [List.append_cancel_left_eq,List.cons.injEq] at k
      rw [← k.1] at q
      exact ⟨r,b,a,rfl,⟨_,hx,s,by rw [e]; simp⟩,n,q⟩
    have rsl {x : List A} (hx : v++x ∈ L) : rs x < P := by
      rcases cases x with h | ⟨r,b,s,e,l,m⟩
      · rw [(none h).2.2]; exact P0
      · rw [(first e l m).2.2]
        have c := child hx e l
        refine (G1 _ c s (by rw [e] at hx; simpa using hx)).trans_le ?_
        exact opow_le_opow_right κ0 (succ_le_of_lt (hρ _ _ c))
    have cdl (x : List A) : cd x < 1+τ := by
      rcases cases x with h | ⟨r,b,s,e,l,m⟩
      · rw [(none h).2.1]; exact zero_lt_one.trans_le le_self_add
      · rw [(first e l m).2.1]; exact (add_lt_add_iff_left _).mpr (ht _ _)
    -- the same beginning has the same places
    have same {x y u r : List A} {b : A} {s s' : List A} (ex : x = r++b::s) (ey : y = r++b::s') {i : ℕ} (hi : i ≤ r.length) : Left t L v x i ↔ Left t L v y i := by
      have go {x y s s' : List A} (ex : x = r++b::s) (ey : y = r++b::s') (h : Left t L v x i) : Left t L v y i := by
        obtain ⟨c,q,a,e,k,n,l⟩ := h
        have tk : x.take i = y.take i := by rw [ex,ey,List.take_append_of_le_length hi,List.take_append_of_le_length hi]
        have gx : x[i]? = some c := by rw [e]; simp [k]
        have gy : y[i]? = some c := by
          rw [← gx,ex,ey]
          rcases hi.lt_or_eq with j | j
          · rw [List.getElem?_append_left j,List.getElem?_append_left j]
          · subst j; simp
        rw [tk] at k n l
        obtain ⟨hl,gy⟩ := List.getElem?_eq_some_iff.mp gy
        refine ⟨c,y.drop (i+1),a,?_,k,n,l⟩
        rw [← gy,List.getElem_cons_drop,List.take_append_drop]
      exact ⟨go ex ey,go ey ex⟩
    refine ⟨fun x => P*((1+τ)*(pl x)+cd x)+rs x,fun x hx => ?_,fun x y hx hy h => ?_⟩
    · rw [opow_succ]
      calc P*((1+τ)*(pl x)+cd x)+rs x < P*((1+τ)*(pl x)+cd x)+P := (add_lt_add_iff_left _).mpr (rsl hx)
        _ = P*succ ((1+τ)*(pl x)+cd x) := (mul_succ _ _).symm
        _ ≤ P*κ := mul_le_mul_right (succ_le_of_lt (code_lt _ (cdl x))) _
    · -- both leave at the same place with the same letter
      have eq {r s s' : List A} {b : A} (ex : x = r++b::s) (ey : y = r++b::s') (l : Left t L v x r.length) (m : ∀ i < r.length, ¬ Left t L v x i) :
          P*((1+τ)*(pl x)+cd x)+rs x < P*((1+τ)*(pl y)+cd y)+rs y := by
        have l' : Left t L v y r.length := (same (u := r) ex ey le_rfl).mp l
        have m' : ∀ i < r.length, ¬ Left t L v y i := fun i hi k => m i hi ((same (u := r) ex ey hi.le).mpr k)
        obtain ⟨a1,a2,a3⟩ := first ex l m
        obtain ⟨b1,b2,b3⟩ := first ey l' m'
        rw [a1,a2,a3,b1,b2,b3]
        refine (add_lt_add_iff_left _).mpr (G2 _ (child hx ex l) s s' (by rw [ex] at hx; simpa using hx) (by rw [ey] at hy; simpa using hy) ?_)
        rw [ex,ey] at h
        rcases h with ⟨q,q0,e⟩ | ⟨u,a,c,p,q,e1,e2,jj⟩
        · exact .inl ⟨q,q0,by simpa using e⟩
        · -- the difference comes after b
          rcases List.append_eq_append_iff.mp e1 with ⟨k,rfl,e1⟩ | ⟨k,rfl,e1⟩
          · cases k with
            | nil =>
              simp only [List.append_nil,List.nil_append,List.cons.injEq,List.append_cancel_left_eq] at e1 e2
              rw [← e1.1,← e2.1] at jj; exact absurd jj (lt_irrefl _)
            | cons k0 k =>
              simp only [List.append_assoc,List.cons_append,List.append_cancel_left_eq,List.cons.injEq] at e1 e2
              refine .inr ⟨k,a,c,p,q,e1.2,e2.2,?_⟩
              rw [← e1.1] at jj
              simpa using jj
          · cases k with
            | nil =>
              simp only [List.append_nil,List.nil_append,List.cons.injEq,List.append_cancel_left_eq] at e1 e2
              rw [← e1.1,← e2.1] at jj; exact absurd jj (lt_irrefl _)
            | cons k0 k =>
              simp only [List.append_assoc,List.cons_append,List.append_cancel_left_eq,List.cons.injEq] at e1 e2
              rw [← e1.1,← e2.1] at jj; exact absurd jj (lt_irrefl _)
      rcases cases x with nx | ⟨r,b,s,ex,l,m⟩
      · obtain ⟨a1,a2,a3⟩ := none nx
        rcases h with ⟨q,q0,e⟩ | ⟨u,a,c,p,q,e1,e2,j⟩
        · refine pair_lt (code_mono (cdl x) ?_) (rsl hx)
          rcases cases y with ny | ⟨r,b,s,ey,l',m'⟩
          · obtain ⟨b1,b2,b3⟩ := none ny
            rw [a1,b1,e]; exact .inl (by simp [List.length_pos_iff,q0])
          · obtain ⟨b1,b2,b3⟩ := first ey l' m'
            rw [a1,a2,b1,b2]
            by_cases z : r.length < x.length
            · -- then x leaves too
              exfalso
              rcases List.append_eq_append_iff.mp (e.symm.trans ey) with ⟨k,rfl,e1⟩ | ⟨k,rfl,e1⟩
              · simp at z
              · cases k with
                | nil => simp at z
                | cons k0 k =>
                  simp only [List.cons_append,List.cons.injEq] at e1
                  rw [e1.1] at ey
                  exact nx ⟨_,(same (u := r) (x := r++k0::k) (y := y) (s := k) (s' := s) rfl ey le_rfl).mpr l'⟩
            · rcases (not_lt.mp z).lt_or_eq with z | z
              · exact .inl z
              · exact .inr ⟨z,zero_lt_one.trans_le le_self_add⟩
        · have tk : x.take u.length = u := by rw [e1]; simp
          exact absurd ⟨u.length,a,p,c,by rw [tk]; exact e1,by rw [tk],⟨_,hy,q,by rw [tk,e2]; simp⟩,by rw [tk]; exact j⟩ nx
      · obtain ⟨a1,a2,a3⟩ := first ex l m
        rcases h with ⟨q,q0,e⟩ | ⟨u,a,c,p,q,e1,e2,j⟩
        · exact eq (s' := s++q) ex (by rw [e,ex]; simp) l m
        · -- x leaves at the difference at the latest
          have tk : x.take u.length = u := by rw [e1]; simp
          have lu : Left t L v x u.length := ⟨a,p,c,by rw [tk]; exact e1,by rw [tk],⟨_,hy,q,by rw [tk,e2]; simp⟩,by rw [tk]; exact j⟩
          have le : r.length ≤ u.length := not_lt.mp fun k => m _ k lu
          obtain ⟨k,rfl,e3⟩ : ∃ k, u = r++k ∧ b::s = k++a::p := by
            rcases List.append_eq_append_iff.mp (ex.symm.trans e1) with h | ⟨k,rfl,e3⟩
            · exact h
            · have : k = [] := by simpa using le
              subst this; exact ⟨[],by simp,by simpa using e3.symm⟩
          · cases k with
            | cons k0 k =>
              simp only [List.cons_append,List.cons.injEq] at e3
              exact eq (s' := k++c::q) ex (by rw [e2,e3.1]; simp) l m
            | nil =>
              simp only [List.nil_append,List.cons.injEq] at e3
              simp only [List.append_nil] at e2 j e1
              refine pair_lt (code_mono (cdl x) ?_) (rsl hx)
              rw [a1,a2]
              have early : ∀ i < r.length, ¬ Left t L v y i := fun i hi k => by
                obtain ⟨c',q',a',e',k1,n1,l1⟩ := k
                have tk : x.take i = y.take i := by rw [ex,e2,List.take_append_of_le_length hi.le,List.take_append_of_le_length hi.le]
                have gy : y[i]? = some c' := by rw [e']; simp [k1]
                have gx : x[i]? = some c' := by rw [← gy,ex,e2,List.getElem?_append_left hi,List.getElem?_append_left hi]
                rw [← tk] at k1 n1 l1
                obtain ⟨hl,gx⟩ := List.getElem?_eq_some_iff.mp gx
                exact m i hi ⟨c',x.drop (i+1),a',by rw [← gx,List.getElem_cons_drop,List.take_append_drop],k1,n1,l1⟩
              rcases cases y with ny | ⟨r',b',s',ey,l',m'⟩
              · rw [(none ny).1,e2]; exact .inl (by simp)
              · obtain ⟨b1,b2,b3⟩ := first ey l' m'
                rw [b1,b2]
                rcases (not_lt.mp fun k => early _ k l' : r.length ≤ r'.length).lt_or_eq with z | z
                · exact .inl z
                · have q := List.append_inj (e2.symm.trans ey) z
                  obtain ⟨rfl,q⟩ := q
                  simp only [List.cons.injEq] at q
                  refine .inr ⟨rfl,(add_lt_add_iff_left _).mpr ?_⟩
                  rw [e3.1,← q.1]; exact j

/-- **Influence.** If λ is closed under a, b ↦ ((1+a)·ω)^(b+1), then with fewer than λ letters at each place and a rank below λ the words are shorter than λ. -/
theorem influence {τ l : O} (hl : ∀ a < l, ∀ b < l, ((1+a)*ω)^(succ b) < l) (ht : ∀ p a, t p a < τ) (hτ : τ < l) {ρ : List A → O} (hρ : ∀ w v, Leave t L w v → ρ w < ρ v) (h : ρ [] < l) :
    ∃ β < l, ∃ g : List A → O, (∀ x ∈ L, g x < β) ∧ ∀ x ∈ L, ∀ y ∈ L, Below t x y → g x < g y := by
  obtain ⟨g,h1,h2⟩ := upper ht hρ []
  exact ⟨_,hl τ hτ _ h,g,h1,fun x hx y hy => h2 x y hx hy⟩

/-- An ε-number is closed in this sense. -/
theorem eps_closed {l : O} (h : ω^l = l) : ∀ a < l, ∀ b < l, ((1+a)*ω)^(succ b) < l := by
  have z : l ≠ 0 := by rintro rfl; simp at h
  have p : IsPrincipal (· * ·) l := by
    have := isPrincipal_mul_omega0_opow_opow l
    rwa [h,h] at this
  have one : 1 < l := by
    rcases (one_le_iff_ne_zero.mpr z).lt_or_eq with q | q
    · exact q
    · rw [← q,opow_one] at h; exact absurd h one_lt_omega0.ne'
  have om : ω < l := by
    have : ω^(1:O) < ω^l := (opow_lt_opow_iff_right one_lt_omega0).mpr one
    rwa [opow_one,h] at this
  have ll : IsSuccLimit l := isSuccLimit_of_isPrincipal_mul ((Ordinal.natCast_lt_omega0 2).trans om) p
  have pa : IsPrincipal (· + ·) l := by rw [← h]; exact isPrincipal_add_omega0_opow l
  intro a ha b hb
  have q : (1+a)*ω < ω^l := by rw [h]; exact p (pa one ha) om
  obtain ⟨c,hc,q⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero ll).mp q
  calc ((1+a)*ω)^(succ b) ≤ (ω^c)^(succ b) := opow_le_opow_left _ q.le
    _ = ω^(c*succ b) := (opow_mul _ _ _).symm
    _ < ω^l := (opow_lt_opow_iff_right one_lt_omega0).mpr (p hc (ll.succ_lt hb))
    _ = l := h

/-- **Closed ordinals.** The ordinals below l > 2 are closed under products and ω-th powers exactly if l = ω^ω^δ with δ a limit. -/
theorem closed_iff {l : O} (h : 2 < l) : ((∀ a < l, ∀ b < l, a*b < l) ∧ ∀ a < l, a^ω < l) ↔ ∃ d : O, IsSuccLimit d ∧ l = ω^ω^d := by
  constructor
  · rintro ⟨hm,hp⟩
    rcases isPrincipal_mul_iff_le_two_or_omega0_opow_opow.mp (fun a b ha hb => hm a ha b hb) with q | ⟨d,rfl⟩
    · exact absurd h q.not_gt
    refine ⟨d,?_,rfl⟩
    rcases zero_or_succ_or_isSuccLimit d with rfl | ⟨e,rfl⟩ | q
    · have := hp 2 h
      simp only [opow_zero,opow_one] at this
      have k : (2:O)^ω = ω := by exact_mod_cast natCast_opow_omega0 (one_lt_two : 1 < 2)
      rw [k] at this; exact absurd this (lt_irrefl _)
    · have := hp (ω^ω^e) ((opow_lt_opow_iff_right one_lt_omega0).mpr ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_succ e)))
      rw [← opow_mul,← opow_succ] at this; exact absurd this (lt_irrefl _)
    · exact q
  · rintro ⟨d,hd,rfl⟩
    refine ⟨fun a ha b hb => isPrincipal_mul_omega0_opow_opow d ha hb,fun a ha => ?_⟩
    obtain ⟨b,hb,q⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero (isSuccLimit_opow one_lt_omega0 hd)).mp ha
    obtain ⟨c,hc,r⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hd).mp hb
    calc a^ω ≤ (ω^b)^ω := opow_le_opow_left _ q.le
      _ = ω^(b*ω) := (opow_mul _ _ _).symm
      _ ≤ ω^(ω^c*ω) := opow_le_opow_right omega0_pos (mul_le_mul_left r.le _)
      _ = ω^ω^(succ c) := by rw [opow_succ]
      _ < _ := (opow_lt_opow_iff_right one_lt_omega0).mpr ((opow_lt_opow_iff_right one_lt_omega0).mpr (hd.succ_lt hc))

#print axioms lower
#print axioms upper
#print axioms influence
#print axioms eps_closed
#print axioms closed_iff
end LogicUnity.CrossRepo.RoadInfluence

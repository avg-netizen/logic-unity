import LogicUnity.CrossRepo.ReflectionLeastSelectors
import LogicUnity.CrossRepo.ReflectionExactTerminalCover

/-! Signed soundness of a greedy chart, separated from placement.
A spare pin with a finite positive offset cannot create a new row. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastSignedSupport

open Ordinal Order TwoScaleCore TwoScaleExact LeastSelectors
open TransfiniteWaveInduction (rho cutoff D H D_mono)
open ExactTerminalCover (Pair)
abbrev O := Ordinal.{0}

private theorem two_pos : (0:O) < 2 := by exact_mod_cast (show (0:ℕ) < 2 by decide)

private theorem odd_not_even (j k : O) : 2*j+1≠2*k := by
  intro eq
  have h := congrArg (fun x : O => x%2) eq
  rw [mul_add_mod_self,mul_mod,mod_eq_of_lt (by exact_mod_cast (show (1:ℕ) < 2 by decide) : (1:O) < 2)] at h
  exact one_ne_zero h

private theorem odd_injective {j k : O} (eq : 2*j+1=2*k+1) : j=k := by
  rw [←succ_eq_add_one,←succ_eq_add_one] at eq
  have h : 2*j=2*k := le_antisymm (succ_le_succ_iff.mp eq.le) (succ_le_succ_iff.mp eq.ge)
  exact (isNormal_mul_right two_pos).strictMono.injective h

private theorem stepped_not_limit {a b : O} (lim : IsSuccLimit b) : a+1≠b := by
  intro eq
  have h := lim.isSuccPrelimit.succ_lt (show a < b from eq ▸ lt_add_one a)
  rw [succ_eq_add_one,eq] at h
  exact (lt_irrefl _) h

private theorem long_roof_as_limit (k : O) : G (k+1)=rho*stop k := by
  change D (D (k+1))=_
  rw [D,double_D]
  rfl

theorem head_chooses_roof {a c d : O} (f : Ends a c) (g : Ends a d) : c=d := by
  rcases f with ⟨j,jc,ja⟩|⟨j,jc,ja⟩ <;> rcases g with ⟨k,kd,ka⟩|⟨k,kd,ka⟩
  · have eq := ja.symm.trans ka
    rw [ordinary_head,ordinary_head] at eq
    have jk := odd_injective ((isNormal_mul_right WaveGeometry.rho_pos).strictMono.injective eq)
    subst k
    exact jc.trans kd.symm
  · have eq := ja.symm.trans ka
    rw [ordinary_head,long_head_as_limit] at eq
    exact ((stepped_not_limit (center_lim k))
      ((isNormal_mul_right WaveGeometry.rho_pos).strictMono.injective eq)).elim
  · have eq := ka.symm.trans ja
    rw [ordinary_head,long_head_as_limit] at eq
    exact ((stepped_not_limit (center_lim j))
      ((isNormal_mul_right WaveGeometry.rho_pos).strictMono.injective eq)).elim
  · have eq := ja.symm.trans ka
    rw [long_head,long_head] at eq
    have jk := odd_injective ((isNormal_mul_right FirstLongWave.cutoff_pos).strictMono.injective eq)
    subst k
    exact jc.trans kd.symm

theorem roof_is_not_head {a b c : O} (f : Ends a b) (g : Ends b c) : False := by
  rcases f with ⟨j,jb,_⟩|⟨j,jb,_⟩ <;> rcases g with ⟨k,_,kb⟩|⟨k,_,kb⟩
  · have eq := kb.symm.trans jb
    rw [ordinary_head,D] at eq
    exact odd_not_even _ _ ((isNormal_mul_right WaveGeometry.rho_pos).strictMono.injective eq)
  · have eq := jb.symm.trans kb
    rw [LeastSelectors.ordinary_roof,long_head_as_limit] at eq
    have q := (isNormal_mul_right WaveGeometry.rho_pos).strictMono.injective eq
    rw [show (2:O)=1+1 by norm_num,←add_assoc] at q
    exact stepped_not_limit (center_lim k) q
  · have eq := kb.symm.trans jb
    rw [ordinary_head,long_roof_as_limit] at eq
    exact stepped_not_limit (stop_lim j) ((isNormal_mul_right WaveGeometry.rho_pos).strictMono.injective eq)
  · have eq := kb.symm.trans jb
    rw [long_head,macro_grid] at eq
    exact odd_not_even _ _ ((isNormal_mul_right FirstLongWave.cutoff_pos).strictMono.injective eq)

theorem head_multiple {a c : O} (h : Ends a c) : rho∣a := by
  rcases h with ⟨j,_,e⟩|⟨j,_,e⟩
  · exact ⟨2*j+1,e.trans (ordinary_head j)⟩
  · exact ⟨center j,e.trans (long_head_as_limit j)⟩

theorem head_positive {a c : O} (h : Ends a c) : 0 < a := by
  rcases h with ⟨j,_,e⟩|⟨j,_,e⟩
  · rw [e]
    exact WaveGeometry.rho_pos.trans_le le_add_self
  · rw [e,long_head_as_limit]
    have pos : 0 < center j := WaveGeometry.rho_pos.trans_le le_add_self
    exact (mul_pos WaveGeometry.rho_pos pos)

theorem finite_passive_not_multiple (q : O) {n : ℕ} (np : 0 < n) :
    ¬ rho∣rho*q+(n:O) := by
  rintro ⟨r,h⟩
  exact WaveGeometry.passive_not_multiple q r np h

def Forced {n : ℕ} (req : Set (Pair n)) (xs : List (Fin n)) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2 ≤ l ∧
    ∃ a c, xs.head?=some a ∧ xs.getLast?=some c ∧ (a,c)∈req

structure Chart (n : ℕ) where
  points : Fin n → O
  inc : StrictMono points
  cap : ∀ i, points i ≤ G rho

theorem forced_is_true {n : ℕ} (C : Chart n) {req : Set (Pair n)}
    (kept : ∀ a c, (a,c)∈req → Ends (C.points a) (C.points c))
    {xs : List (Fin n)} {l : ℕ} (h : Forced req xs l) : Fact (xs.map C.points) l := by
  obtain ⟨inc,len,step,a,c,head,last,e⟩ := h
  have hl : (xs.map C.points).getLast?=some (C.points c) := by rw [List.getLast?_map,last]; rfl
  apply (exact_two_scale _ (C.cap c) _ _ hl).mpr
  exact ⟨List.pairwise_map.mpr (inc.imp (fun h => C.inc h)),by simpa using len,step,
    C.points a,by rw [List.head?_map,head]; rfl,kept a c e⟩

theorem no_extra_truth {n : ℕ} (C : Chart n) {req : Set (Pair n)}
    (kept : ∀ a c, (a,c)∈req → Ends (C.points a) (C.points c))
    (pin : ∀ i, (∃ c, (i,c)∈req) ∨ (∃ a, (a,i)∈req) ∨
      C.points i=0 ∨ ¬ rho∣C.points i)
    {xs : List (Fin n)} {l : ℕ} (f : Fact (xs.map C.points) l) :
    Forced req xs l := by
  cases xs with
  | nil => simp [Fact] at f
  | cons a as =>
    let xs := a::as
    obtain ⟨c,lc⟩ : ∃ c, xs.getLast?=some c := Option.isSome_iff_exists.mp (by simp [xs])
    have last : (xs.map C.points).getLast?=some (C.points c) := by rw [List.getLast?_map,lc]; rfl
    have cx : xs.head?=some a := rfl
    obtain ⟨inc,len,step,u,hh,e⟩ := (exact_two_scale (C.points c) (C.cap c) _ _ last).mp f
    have uh : C.points a=u := by simpa [xs] using hh
    rw [←uh] at e
    have yes : (a,c)∈req := by
      rcases pin a with ⟨d,hd⟩|⟨d,hd⟩|zero|passive
      · have eq := C.inc.injective (head_chooses_roof (kept _ _ hd) e)
        exact eq ▸ hd
      · exact (roof_is_not_head (kept _ _ hd) e).elim
      · exact ((ne_of_gt (head_positive e)) zero).elim
      · exact (passive (head_multiple e)).elim
    change Forced req xs l
    exact ⟨(List.pairwise_map.mp inc).imp C.inc.lt_iff_lt.mp,by simpa only [List.length_map] using len,step,a,c,cx,lc,yes⟩

/-- If a greedy chart violates a negative row, that row is forced
in every realization of the required positive pairs in this region. -/
theorem negative_rejection_complete {n : ℕ} {A B : Chart n} {req : Set (Pair n)}
    (keptA : ∀ a c, (a,c)∈req → Ends (A.points a) (A.points c))
    (keptB : ∀ a c, (a,c)∈req → Ends (B.points a) (B.points c))
    (pin : ∀ i, (∃ c, (i,c)∈req) ∨ (∃ a, (a,i)∈req) ∨
      A.points i=0 ∨ ¬ rho∣A.points i)
    {xs : List (Fin n)} {l : ℕ} (f : Fact (xs.map A.points) l) :
    Fact (xs.map B.points) l :=
  forced_is_true B keptB (no_extra_truth A keptA pin f)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastSignedSupport

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastSignedSupport.negative_rejection_complete

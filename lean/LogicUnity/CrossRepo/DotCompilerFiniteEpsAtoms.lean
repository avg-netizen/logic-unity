import LogicUnity.CrossRepo.DotCompilerEpsilonAlphabet
import LogicUnity.CrossRepo.Wilken2021W60CarlsonEpsilonOmegaIndex
import LogicUnity.CrossRepo.RnSigmaExactUnconditional

/-! The finite-index epsilon atoms have uniform original codes:
nested proper row-two pairs, with the row-one consequences recorded. -/
namespace LogicUnity.CrossRepo.DotCompilerFiniteEpsAtoms

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCoreHierarchy RnDepthTwo RnCanonicalValueLimit RnKappaIndex RnKappaRecursion
open RnSerialCalibration RnCodedMinima DotCompilerSerialAll
open DotCompilerEpsilonAlphabet EffectiveSelfIndexedEpsilon
open scoped Ordinal

abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

def len (n : ℕ) := 2*n+2

def nestBits (n k i j : ℕ) : Bool :=
  decide (i ≤ j ∧ (i=j ∨ if k = 1 then i+j ≤ len n-1 else i+j = len n-1))

def atomCode (n : ℕ) : ℕ := encodeMatrix 2 (len n) (nestBits n)

theorem atom_size (n : ℕ) : size (atomCode n) = len n := size_encodeMatrix _ _ _

theorem atom_rel1 {n i j : ℕ} (hi : i < len n) (hj : j < len n) :
    rel (atomCode n) 1 i j ↔ i ≤ j ∧ (i=j ∨ i+j ≤ len n-1) := by
  rw [atomCode,rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp [nestBits]

theorem atom_rel2 {n i j : ℕ} (hi : i < len n) (hj : j < len n) :
    rel (atomCode n) 2 i j ↔ i ≤ j ∧ (i=j ∨ i+j = len n-1) := by
  rw [atomCode,rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp [nestBits]

theorem atom_pattern (n : ℕ) : pattern 2 (atomCode n) := by
  refine ⟨by rw [atom_size]; simp [len],?_⟩
  intro k hk i hi j hj l hl
  rw [atom_size] at hi hj hl
  rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
  · have zr (a b : ℕ) : rel (atomCode n) 0 a b ↔ a ≤ b := by simp [rel]
    simp only [zero_add,zr,atom_rel1 hi hi,atom_rel1 hi hj,atom_rel1 hj hl,atom_rel1 hi hl]
    refine ⟨⟨le_rfl,Or.inl trivial⟩,?_,?_,?_⟩ <;> intros <;> omega
  · have e {i j : ℕ} (hi : i < len n) (hj : j < len n) :
        rel (atomCode n) (1+1) i j ↔ i ≤ j ∧ (i=j ∨ i+j = len n-1) :=
      atom_rel2 hi hj
    simp only [e hi hi,e hi hj,e hj hl,e hi hl,atom_rel1 hi hj,atom_rel1 hj hl]
    refine ⟨⟨le_rfl,Or.inl trivial⟩,?_,?_,?_⟩ <;> intros <;> omega

private abbrev Slot (n : ℕ) := Fin (size (atomCode n))

def first (n : ℕ) : Slot n := ⟨0, (atom_pattern n).1⟩
def last (n : ℕ) : Slot n := ⟨len n-1, by rw [atom_size]; unfold len; omega⟩
def inset (n : ℕ) (i : Slot n) : Slot (n+1) :=
  ⟨i.val+1,by
    have hi : i.val < len n := by simpa only [atom_size] using i.isLt
    have h : i.val+1 < len (n+1) := by unfold len at *;omega
    simpa only [atom_size] using h⟩

private theorem copy_rel {n k : ℕ} (hk : k ≤ 2) (i j : Slot n) :
    rel (atomCode n) k i j ↔ rel (atomCode (n+1)) k (inset n i) (inset n j) := by
  have hi : i.val < len n := by simpa only [atom_size] using i.isLt
  have hj : j.val < len n := by simpa only [atom_size] using j.isLt
  have gi : i.val+1 < len (n+1) := by unfold len at *; omega
  have gj : j.val+1 < len (n+1) := by unfold len at *; omega
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
  · simp [rel,inset]
  · change rel (atomCode n) 1 i j ↔ rel (atomCode (n+1)) 1 (i.val+1) (j.val+1)
    rw [atom_rel1 hi hj,atom_rel1 gi gj]; unfold len; omega
  · change rel (atomCode n) 2 i j ↔ rel (atomCode (n+1)) 2 (i.val+1) (j.val+1)
    rw [atom_rel2 hi hj,atom_rel2 gi gj]; unfold len; omega

theorem cover_nest : ∀ n (f : Slot n → O), covers rows 2 (atomCode n) f →
    Pr rows n (f (first n)) (f (last n)) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    exact ⟨hf.1 (show (0 : ℕ) < len 0-1 by decide),hf.2 2 le_rfl _ _
      ((atom_rel2 (by decide) (by decide)).2 (by decide))⟩
  | succ n ih =>
    intro f hf
    let g := f ∘ inset n
    have cov : covers rows 2 (atomCode n) g := by
      refine ⟨fun i j h => hf.1 (Nat.add_lt_add_right h 1), ?_⟩
      exact fun k hk i j h => hf.2 k hk (inset n i) (inset n j) ((copy_rel hk i j).1 h)
    have span : rel (atomCode (n+1)) 2 (first (n+1)) (last (n+1)) := by
      change rel (atomCode (n+1)) 2 0 (len (n+1)-1)
      exact (atom_rel2 (by unfold len;omega) (by unfold len;omega)).2 ⟨Nat.zero_le _,Or.inr (Nat.zero_add _)⟩
    exact ⟨⟨g (last n),⟨g (first n),hf.1 (by change (0 : ℕ) < 0+1;decide),ih g cov⟩,
      hf.1 (by change len n-1+1 < len (n+1)-1;unfold len;omega)⟩,
      hf.2 2 le_rfl _ _ span⟩

theorem realizes_nest : ∀ n {a b : O}, Pr rows n a b →
    ∃ f : Slot n → O, covers rows 2 (atomCode n) f ∧ f (first n)=a ∧ f (last n)=b := by
  intro n
  induction n with
  | zero =>
    intro a b h
    let f (t : Slot 0) := if t.val=0 then a else b
    have bound (t : Slot 0) : t.val < 2 := by simpa only [atom_size,len] using t.isLt
    have mono : StrictMono f := by
      intro i j hj
      have bi := bound i
      have bj := bound j
      have hh : i.val < j.val := hj
      simp only [f,if_pos (show i.val=0 by omega),if_neg (show j.val ≠ 0 by omega)]
      exact h.lt
    refine ⟨f,⟨mono,?_⟩,rfl,rfl⟩
    intro k hk i j e
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact mono.monotone (show i ≤ j from e)
    have le := pattern_rel_le (atom_pattern 0) k hk i.isLt j.isLt e
    rcases le.lt_or_eq with l | eq
    · have bi := bound i
      have bj := bound j
      simp only [f,if_pos (show i.val=0 by omega),if_neg (show j.val ≠ 0 by omega)]
      exact presented_row_down hR hk le_rfl hk h.two
    · obtain rfl : i=j := Fin.ext eq
      exact row_reflexive hR hp hk _
  | succ n ih =>
    intro a b h
    obtain ⟨⟨y,⟨x,hax,hxy⟩,hyb⟩,hab⟩ := h
    obtain ⟨g,hg,hga,hgb⟩ := ih hxy
    let f (t : Slot (n+1)) :=
      if t.val=0 then a else if h : t.val-1 < len n then
        g ⟨t.val-1,(atom_size n).symm ▸ h⟩ else b
    have f0 : f (first (n+1)) = a := rfl
    have fN : f (last (n+1)) = b := by
      simp only [f,last,if_neg (by unfold len;omega : len (n+1)-1 ≠ 0),
        dif_neg (by unfold len;omega : ¬ len (n+1)-1-1 < len n)]
    have fin (i : Slot n) : f (inset n i) = g i := by
      have h' : i.val < len n := by simpa only [atom_size] using i.isLt
      simp only [f,inset,if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel,dif_pos h']
    have cutCases (i : Slot (n+1)) : i = first (n+1) ∨ (∃ t, i=inset n t) ∨ i=last (n+1) := by
      have b : i.val < len (n+1) := by simpa only [atom_size] using i.isLt
      by_cases h0 : i.val=0
      · exact Or.inl (Fin.ext h0)
      · by_cases hmid : i.val-1<len n
        · refine Or.inr (Or.inl ⟨⟨i.val-1,(atom_size n).symm ▸ hmid⟩,Fin.ext ?_⟩)
          change i.val=i.val-1+1
          omega
        · refine Or.inr (Or.inr (Fin.ext ?_))
          change i.val=len (n+1)-1
          unfold len at *; omega
    have mid_lo (i : Slot n) : a < g i := by
      have le : g (first n) ≤ g i := hg.1.monotone (Nat.zero_le _)
      rw [hga] at le
      exact hax.trans_le le
    have mid_hi (i : Slot n) : g i < b := by
      have bd : i.val < len n := by simpa only [atom_size] using i.isLt
      have le : g i ≤ g (last n) := hg.1.monotone (show i.val ≤ len n-1 by omega)
      rw [hgb] at le
      exact le.trans_lt hyb
    have ab : a < b := hax.trans (hxy.lt.trans hyb)
    have mono : StrictMono f := by
      intro i j hlt
      rcases cutCases i with rfl | ⟨u,rfl⟩ | rfl <;>
        rcases cutCases j with rfl | ⟨v,rfl⟩ | rfl <;>
        simp only [f0,fN,fin]
      · exact (lt_irrefl _ hlt).elim
      · exact mid_lo _
      · exact ab
      · exact (Nat.not_lt_zero _ hlt).elim
      · exact hg.1 (show u < v from Nat.lt_of_add_lt_add_right hlt)
      · exact mid_hi _
      · have hh : len (n+1)-1 < 0 := hlt
        omega
      · have hh : len (n+1)-1 < v.val+1 := hlt
        have bd : v.val < len n := by simpa only [atom_size] using v.isLt
        unfold len at *; omega
      · exact (lt_irrefl _ hlt).elim
    refine ⟨f,⟨mono,?_⟩,f0,fN⟩
    intro k hk i j e
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · exact mono.monotone (show i ≤ j from e)
    have i_le_j := pattern_rel_le (atom_pattern (n+1)) k hk i.isLt j.isLt e
    rcases i_le_j.lt_or_eq with l | eq
    · rcases cutCases i with rfl | ⟨u,rfl⟩ | rfl <;>
        rcases cutCases j with rfl | ⟨v,rfl⟩ | rfl <;>
        simp only [f0,fN,fin]
      · omega
      · rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
        · exact (laws hR).between (rows2_rows1 hR hab) (mid_lo v).le (mid_hi v).le
        · have ep := (atom_rel2 (n:=n+1) (i:=0) (j:=v.val+1)
            (by unfold len;omega) (by have bd : v.val < len n := (by simpa only [atom_size] using v.isLt); unfold len at *;omega)).1 e
          have bd : v.val < len n := by simpa only [atom_size] using v.isLt
          unfold len at *; omega
      · exact presented_row_down hR hk le_rfl hk hab
      · have hh : u.val+1 < 0 := l
        omega
      · exact hg.2 k hk u v ((copy_rel hk u v).2 e)
      · have bu : u.val < len n := by simpa only [atom_size] using u.isLt
        have b1 : u.val+1 < len (n+1) := by unfold len at *;omega
        have b2 : len (n+1)-1 < len (n+1) := by unfold len;omega
        rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
        · have ep := (atom_rel1 b1 b2).1 e
          unfold len at *;omega
        · have ep := (atom_rel2 b1 b2).1 e
          unfold len at *;omega
      · have hh : len (n+1)-1 < 0 := l
        omega
      · have hh : len (n+1)-1 < v.val+1 := l
        have bd : v.val < len n := by simpa only [atom_size] using v.isLt
        unfold len at *;omega
      · omega
    · obtain rfl : i=j := Fin.ext eq
      exact row_reflexive hR kp hk _

private theorem value_spec {c : ℕ} (hc : pattern 2 c) :
    valueIs rows 2 c (canonicalValue 2 c) := by
  rw [← codeValue_eq_canonical hR hc]
  exact codeValue_valueIs hR hc

theorem epsOmega_admitted : ε_ ω < canonicalAnswer 2 := by
  have h : (ω : O) < ω^ω := by
    conv_lhs => rw [←opow_one (ω : O)]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
  exact ((veblen_right_strictMono 1) h).trans RnIndexOmegaOmega.epsilon_omega_omega_lt_canonicalAnswer

theorem finite_eps_admitted (n : ℕ) : ε_ (n : O) < canonicalAnswer 2 :=
  ((veblen_right_strictMono 1) (natCast_lt_omega0 n)).trans epsOmega_admitted

private theorem reach_omega_block {E : O} (D : RnUpperWitness.Roots rows E) :
    rows 1 E (E*ω) := by
  have stages : ∀ n : ℕ, rows 1 E (E * ((n+1 : ℕ) : O)) := by
    intro n
    induction n with
    | zero => simpa using (row_reflexive hR (by decide) (by decide) E)
    | succ n ih =>
      have next := RnUpperWitness.reach_closed_block hR D.lim D.pos
        (fun v hv => D.blk (n+1) (by omega) v hv)
      rw [←mul_add_one,←Nat.cast_succ] at next
      exact (laws hR).trans ih next
  apply rows1_closed hR (Ordinal.le_mul_left E omega0_pos)
  intro a ha
  have sup : (⨆ n : ℕ, E * ((n+1 : ℕ) : O)) = E*ω := by
    rw [←iSup_mul_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n : ℕ => E * (n : O)) (m+1)
    · exact Ordinal.iSup_le fun m => (mul_le_mul_right
        (by exact_mod_cast (Nat.le_succ m)) E).trans (Ordinal.le_iSup _ m)
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 (sup.symm ▸ ha)
  exact ⟨_, hn, (isNormal_mul_right D.pos).strictMono (natCast_lt_omega0 (n+1)), stages n⟩

theorem finite_eps_top_upper (n : ℕ) :
    ε_ (n : O) * (ω+1) ≤ lhVal (ε_ (n : O)) := by
  have h := (laws hR).trans (reach_omega_block (RnLimitAtoms.roots_eps_nat hR n))
    (rows2_rows1 hR (RnLimitAtoms.pair_eps_nat hR n))
  have eq := Wilken2021W60CarlsonEpsilonOmegaIndex.kappaVal_epsilon_fin hR n
  exact (kappaVal_spec hR (finite_eps_admitted n)).2.1.2 (eq.symm ▸ h)

theorem atom_index (n : ℕ) : valueIndex (asValue (atomCode n) (atom_pattern n)) = ε_ (n : O) := by
  let α := valueIndex (asValue (atomCode n) (atom_pattern n))
  let E : O := ε_ (n : O)
  have eind : E < canonicalAnswer 2 := finite_eps_admitted n
  have lh : lhVal α = canonicalValue 2 (atomCode n) := lhVal_valueIndex _
  obtain ⟨⟨f,hf,hft⟩,_⟩ := value_spec (atom_pattern n)
  have lower := RnDepthTwo.epsilon_le_source hR (cover_nest n f hf)
  have ge : E ≤ α := by
    by_contra! lt
    have close := lhVal_lt_kappaVal_of_lt hR lt eind
    rw [Wilken2021W60CarlsonEpsilonOmegaIndex.kappaVal_epsilon_fin hR n,lh] at close
    exact close.not_ge (lower.trans (hft.2 ⟨_,rfl⟩))
  obtain ⟨g,hg,_,ht⟩ := realizes_nest n (RnLimitAtoms.pr_eps_nat hR n)
  have gtop : IsGreatest (Set.range g) (E*(ω+1)) := by
    refine ⟨⟨last n,ht⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    rw [←ht]
    exact hg.1.monotone (show x.val ≤ len n-1 by
      have b : x.val < len n := by simpa only [atom_size] using x.isLt
      omega)
  have le : lhVal α ≤ lhVal E := by
    rw [lh]
    exact ((value_spec (atom_pattern n)).2 ⟨g,hg,gtop⟩).trans (finite_eps_top_upper n)
  have up : α ≤ E := by
    by_contra! h
    exact (lhVal_strictMono h (valueIndex_lt_answer _)).not_ge le
  exact le_antisymm up ge

def natSyntax (n : ℕ) : Code := if n=0 then .zero else .node .zero n .zero

theorem natSyntax_eval (n : ℕ) : eval (natSyntax n) = (n : O) := by
  unfold natSyntax
  split <;> simp_all [eval]

theorem natSyntax_good (n : ℕ) : (natSyntax n).Good := by
  unfold natSyntax
  split
  · trivial
  · next h =>
    change True ∧ True ∧ 0<n ∧ (0 : O) < (ω : O)^0 ∧ ¬(False ∧ n=1 ∧ Code.zero=.zero)
    simp [Nat.pos_of_ne_zero h]

def finiteAlphabet : Code → ℕ
  | .node .zero n .zero => atomCode n
  | _ => atomCode 0

theorem finiteAlphabet_eq (n : ℕ) : finiteAlphabet (natSyntax n) = atomCode n := by
  unfold natSyntax
  split <;> simp_all [finiteAlphabet]

theorem finite_alphabet_below_epsOmega : ∀ t : Code, t.Good → eval t < ε_ ω →
    HasAlphabet finiteAlphabet t := by
  intro t
  induction t with
  | zero => exact fun _ _ => trivial
  | eps i _ =>
    intro hg hlt
    have li : eval i < (ω : O) := (isNormal_veblen 1).strictMono.lt_iff_lt.1 hlt
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.1 li
    have eq : i = natSyntax n := (semantic_lt_and_eq i (natSyntax n) hg (natSyntax_good n)).2.1
      (hn.trans (natSyntax_eval n).symm)
    subst i
    change ∃ h : pattern 2 (finiteAlphabet (natSyntax n)),
      valueIndex (asValue (finiteAlphabet (natSyntax n)) h) = eval (.eps (natSyntax n))
    rw [finiteAlphabet_eq,eval,natSyntax_eval]
    exact ⟨atom_pattern n,atom_index n⟩
  | node e n r ie ir =>
    intro hG hlt
    obtain ⟨he,hr,hp,_,_⟩ := hG
    have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hp
    have hpw : (ω : O)^eval e ≤ eval (.node e n r) :=
      ((mul_one _).symm.trans_le (mul_le_mul_right h1 _)).trans le_self_add
    exact ⟨ie he ((Ordinal.right_le_opow (eval e) Ordinal.one_lt_omega0).trans_lt
      (hpw.trans_lt hlt)), ir hr (le_add_self.trans_lt hlt)⟩

theorem compile_below_epsOmega {t : Code} (hg : t.Good) (hlt : eval t < ε_ ω) :
    ∃ h : pattern 2 (compile finiteAlphabet t),
      valueIndex (asValue (compile finiteAlphabet t) h) = eval t :=
  compile_correct finiteAlphabet t hg (finite_alphabet_below_epsOmega t hg hlt)
    (hlt.trans epsOmega_admitted)

theorem covers_below_epsOmega {x : O} (hx : x < ε_ ω) :
    ∃ t : Code, t.Good ∧ eval t=x ∧
      ∃ h : pattern 2 (compile finiteAlphabet t),
        valueIndex (asValue (compile finiteAlphabet t) h) = x := by
  have seg : ε_ (ω : O) < segmentTop := by
    have w : (ω : O) < segmentTop := by
      obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
      exact (omega0_lt_epsilon a).trans_eq ea
    exact ((isNormal_veblen 1).strictMono w).trans_eq top_epsilon_fixed
  obtain ⟨t,hg,e⟩ := represent_below_top x (hx.trans seg)
  exact ⟨t,hg,e,e ▸ compile_below_epsOmega hg (e.symm ▸ hx)⟩

def omegaSyntax : Code := .node (natSyntax 1) 1 .zero

theorem omegaSyntax_eval : eval omegaSyntax = ω := by simp [omegaSyntax,eval,natSyntax_eval]

theorem omegaSyntax_good : omegaSyntax.Good := by
  refine ⟨natSyntax_good 1,trivial,by decide,?_,?_⟩
  · simp [eval,natSyntax_eval]
  · simp [natSyntax,Code.IsAtom]

def omegaPlusAlphabet (t : Code) : ℕ :=
  if t = omegaSyntax then RnLimitRowCode.siblingCode 1 else finiteAlphabet t

theorem omega_atom_index :
    valueIndex (asValue (RnLimitRowCode.siblingCode 1) (RnLimitRowCode.siblingCode_pattern 1)) =
      ε_ ω := by
  simpa [asValue,B,RnLimitRowCode.value] using
    (RnSigmaExactUnconditional.exact_B_index hR 1 le_rfl).1

private theorem omegaPlus_atoms {i : Code} (hg : i.Good) (h : eval i < ω+1) :
    ∃ hi : pattern 2 (omegaPlusAlphabet i),
      valueIndex (asValue (omegaPlusAlphabet i) hi) = eval (.eps i) := by
  have le : eval i ≤ ω := by simpa only [←Order.succ_eq_add_one,Order.lt_succ_iff] using h
  rcases le.lt_or_eq with lt | eq
  · have ne : i ≠ omegaSyntax := by
      rintro rfl
      exact lt.ne omegaSyntax_eval
    have es : eval (.eps i) < ε_ ω := (veblen_right_strictMono 1) lt
    have a := finite_alphabet_below_epsOmega (.eps i) hg es
    simpa only [HasAlphabet,omegaPlusAlphabet,if_neg ne] using a
  · have ie : i = omegaSyntax := (semantic_lt_and_eq i omegaSyntax hg omegaSyntax_good).2.1
      (eq.trans omegaSyntax_eval.symm)
    subst i
    have a := omega_atom_index
    simp only [omegaPlusAlphabet,if_true]
    exact ⟨RnLimitRowCode.siblingCode_pattern 1,by rwa [eval,omegaSyntax_eval]⟩

theorem omegaPlus_admitted : ε_ (ω+1) < canonicalAnswer 2 := by
  have w : (ω : O)+1 < ω^ω := by
    have w2 : (ω : O)+1 < ω*2 := by
      rw [show (2 : O)=1+1 by norm_num,mul_add,mul_one]
      exact (add_lt_add_iff_left _).2 one_lt_omega0
    have le : (ω : O)*2 ≤ ω^((1 : O)+1) := by
      rw [opow_add_one,opow_one]
      exact mul_le_mul_right (by simpa using (natCast_lt_omega0 2).le) _
    exact (w2.trans_le le).trans
      ((isNormal_opow one_lt_omega0).strictMono (by
        rw [←show (2 : O)=1+1 by norm_num]
        exact natCast_lt_omega0 2))
  exact ((veblen_right_strictMono 1) w).trans RnIndexOmegaOmega.epsilon_omega_omega_lt_canonicalAnswer

theorem alphabet_omegaPlus : ∀ t : Code, t.Good → eval t < ε_ (ω+1) →
    HasAlphabet omegaPlusAlphabet t := by
  intro t
  induction t with
  | zero => exact fun _ _ => trivial
  | eps i _ =>
    intro hg h
    exact omegaPlus_atoms hg ((veblen_right_strictMono 1).lt_iff_lt.1 h)
  | node e n r ie ir =>
    intro hG hlt
    obtain ⟨he,hr,hp,_,_⟩ := hG
    have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hp
    have hpow : (ω : O)^eval e ≤ eval (.node e n r) :=
      ((mul_one _).symm.trans_le (mul_le_mul_right h1 _)).trans le_self_add
    exact ⟨ie he ((Ordinal.right_le_opow (eval e) Ordinal.one_lt_omega0).trans_lt
      (hpow.trans_lt hlt)), ir hr (le_add_self.trans_lt hlt)⟩

theorem compile_below_epsOmegaSucc {t : Code} (hg : t.Good) (hlt : eval t < ε_ (ω+1)) :
    ∃ h : pattern 2 (compile omegaPlusAlphabet t),
      valueIndex (asValue (compile omegaPlusAlphabet t) h) = eval t :=
  compile_correct omegaPlusAlphabet t hg (alphabet_omegaPlus t hg hlt)
    (hlt.trans omegaPlus_admitted)

theorem covers_below_epsOmegaSucc {x : O} (hx : x < ε_ (ω+1)) :
    ∃ t : Code, t.Good ∧ eval t=x ∧
      ∃ h : pattern 2 (compile omegaPlusAlphabet t),
        valueIndex (asValue (compile omegaPlusAlphabet t) h) = x := by
  have seg : ε_ ((ω : O)+1) < segmentTop := by
    have w : (ω : O)+1 < segmentTop := by
      obtain ⟨a,ea⟩ := epsilon_in_range top_power_fixed
      -- The epsilon is a limit, so a successor cannot be its first point above ω.
      have lim : Order.IsSuccLimit (ε_ a) := by
        rw [←omega0_opow_epsilon]
        exact RnCarlsonRecurrence.isSuccLimit_omega0_opow (Ordinal.epsilon_pos _)
      exact (lim.add_one_lt (omega0_lt_epsilon a)).trans_eq ea
    exact ((isNormal_veblen 1).strictMono w).trans_eq top_epsilon_fixed
  obtain ⟨t,hg,e⟩ := represent_below_top x (hx.trans seg)
  exact ⟨t,hg,e,e ▸ compile_below_epsOmegaSucc hg (e.symm ▸ hx)⟩

#print axioms cover_nest
#print axioms realizes_nest
#print axioms finite_eps_top_upper
#print axioms atom_index
#print axioms compile_below_epsOmega
#print axioms covers_below_epsOmega
#print axioms omega_atom_index
#print axioms compile_below_epsOmegaSucc
#print axioms covers_below_epsOmegaSucc
end LogicUnity.CrossRepo.DotCompilerFiniteEpsAtoms

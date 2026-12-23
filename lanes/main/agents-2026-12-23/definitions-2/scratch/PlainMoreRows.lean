import LogicUnity.CrossRepo.RoadCrossRootOpsHighRank
import LogicUnity.CrossRepo.RoadCrossRootOpsHighWqo
import PlainMore
import LogicUnity.CrossRepo.RoadCrossRootPlainMainProof
import LogicUnity.CrossRepo.RoadCrossRootWqoGapCone

/-! # Agreement: the tree theorem, and the order read from the rows

`tree_iff` (the trees and maps are those of the gap theorem), `goal_tape`, `kind_tape`, `level_tape`, `embeds_iff` (on the tapes reached from the chain `Embeds` is `LiftEmb`),
`noV_iff`; `treeTheorem`, `embedsRank`, `embedsNeedsNoV`, `embedsWqo`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore

open PlainMain
open LogicUnity.TrackA.Raw (Pat HasRankRaw)
open LogicUnity.CrossRepo.RawLiteralReach (Reaches)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape (Kd Good tape pt lvl kno kle kdAt Chn Law NestL LiftEmb Lawful cone_lawful tape_length pt_lt)
open Shape.Kd
open Alexander313.Carlson (coreBound)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
variable {P Q : Tape} {x y : O} {g h : ℕ → Kd} {n m i j k : ℕ}

/-! ## The tree theorem -/

/-- The first node has number 2 in the library. -/
theorem treeTheorem : TreeTheorem := by
  intro e l n T
  have sh : ∀ t z i, 2 ≤ z → (Nest.Up (fun i => e t (i-2)) z i ↔ Ancestor (e t) (z-2) (i-2) ∧ 2 ≤ i) := fun t z i a => by
    constructor
    · rintro ⟨b,c⟩
      refine ⟨⟨by omega,fun r p q => ?_⟩,by omega⟩
      have := c (r+2) (by omega) (by omega)
      simpa using this
    · rintro ⟨⟨b,c⟩,d⟩
      exact ⟨by omega,fun r p q => c (r-2) (by omega) (by omega)⟩
  obtain ⟨s,t,f,st,M⟩ := WqoGap.gap_thm (fun t i => e t (i-2)) (fun t i => l t (i-2)) (fun t => n t+2) fun t =>
    ⟨fun i a b => (T t).root (i-2) (by omega) (by omega),fun i a b => by
      have := (T t).one (i-2) (by omega)
      rw [show i+1-2 = i-2+1 by omega]; exact this⟩
  have two : ∀ i, i ≤ n s → 2 ≤ f (i+2) := fun i a => by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact M.two.ge
    · have := M.mono 2 (i+2) le_rfl (by omega) (by omega)
      rw [M.two] at this; omega
  have par : ∀ {z i}, Parent (e s) z i → Nest.Par (fun i => e s (i-2)) (z+2) (i+2) := fun {z i} ⟨⟨a,b⟩,c⟩ =>
    ⟨by omega,by simpa using c,fun r p q => by have := b (r-2) (by omega) (by omega); simpa using this⟩
  refine ⟨s,t,fun i => f (i+2)-2,st,by simp [M.two],fun i j a b => ?_,fun i a => ?_,fun z i a p => ?_,fun i a b => ?_,fun z i a p r q u => ?_⟩
  · have := M.mono (i+2) (j+2) (by omega) (by omega) (by omega)
    have := two i (by omega)
    omega
  · have := M.le (i+2) (by omega) (by omega)
    omega
  · have hz : z < i := p.1.1
    exact ((sh t _ _ (two z (by omega))).mp (M.anc (z+2) (i+2) (by omega) (by omega) (par p))).1
  · have := M.num (i+2) (by omega) (by omega)
    simpa using this
  · have hz : z < i := p.1.1
    have a1 := two z (by omega)
    have a2 := two i a
    have := M.gap (z+2) (i+2) (by omega) (by omega) (par p) (r+2) (by omega) ((sh t _ _ (by omega)).mpr ⟨by simpa using u,a2⟩)
    simpa using this

/-! ## The rows -/

theorem row_tape (a : 1 ≤ i) (b : i ≤ n) : row (tape g n) i = Shape.row g i := by
  unfold row
  rw [Shape.tape_getD (by omega)]; congr 1; omega
theorem goal_tape (a : 3 ≤ i) (b : i ≤ n) (L : Law g i) : goal (tape g n) i = pt g i := by
  unfold goal; rw [row_tape (by omega) b]
  cases c : g i with
  | B => have := (Shape.law_B c).mp L; omega
  | R => rw [Shape.row_R c,Shape.pt_R c]; rfl
  | N z => rw [Shape.row_N c,Shape.pt_N c]; rfl
  | K z => rw [Shape.row_K c,Shape.pt_K c]; rfl
  | F z => rw [Shape.row_F c,Shape.pt_F c]; rfl
  | S t z => rw [Shape.row_S c,Shape.pt_S c]; rfl
  | V => rw [Shape.row_V c,Shape.pt_V c]; rfl
theorem kind_tape (a : 3 ≤ i) (b : i ≤ n) (L : Law g i) : kind (tape g n) i = (kno g i).1 := by
  unfold kind kno; rw [row_tape (by omega) b]
  cases c : g i with
  | B => have := (Shape.law_B c).mp L; omega
  | R => rw [Shape.row_R c]; simp
  | N z => rw [Shape.row_N c]; simp
  | K z => rw [Shape.row_K c]; simp
  | F z => have := (Shape.law_F c).mp L; rw [Shape.row_F c]; simp; omega
  | S t z => rw [Shape.row_S c]; simp
  | V => rw [Shape.row_V c]; simp
theorem level_tape (G : Good g (n+1)) : ∀ i, 3 ≤ i → i ≤ n → level (tape g n) i = (kno g i).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro a b
  have L := G i (by omega) (by omega)
  have kd := kind_tape a b L
  have rw' := row_tape (g:=g) (n:=n) (i:=i) (by omega) b
  unfold level
  rw [kd,rw']
  unfold kno
  cases c : g i with
  | B => have := (Shape.law_B c).mp L; omega
  | R => rw [Shape.row_R c]; simp
  | N z => rw [Shape.row_N c]; simp
  | K z => simp
  | F z => simp
  | V => simp
  | S t z =>
    obtain ⟨t3,tz,zi,⟨w,kt,nf⟩,_⟩ := (Shape.law_S c).mp L
    have Lt := G t (by omega) (by omega)
    obtain ⟨w3,wt,nfs,_⟩ := (Shape.law_K kt).mp Lt
    rw [Shape.row_S c]
    have e : goal (tape g n) t = w := by rw [goal_tape t3 (by omega) Lt,Shape.pt_K kt]
    have wi : w < i := by omega
    simp only [ne_eq,not_true_eq_false,false_or,List.getD_cons_succ,List.getD_cons_zero]
    rw [if_neg (by simp),if_neg (by omega),dif_pos (by rw [e]; exact wi),e,ih w wi w3 (by omega)]
    congr 1
    rw [Shape.lvl]
    unfold kno
    simp only [kt]
    cases d : g w with
    | S s u =>
      obtain ⟨_,su,uw,_⟩ := (Shape.law_S d).mp (G w (by omega) (by omega))
      simp only []
      rw [dif_pos (by omega)]
    | N u => rfl
    | F u => exact absurd d (nf u)
    | B => rw [d] at nfs; exact nfs.elim
    | R => rw [d] at nfs; exact nfs.elim
    | K u => rw [d] at nfs; exact nfs.elim
    | V => rw [d] at nfs; exact nfs.elim
theorem form_tape (G : Good g (n+1)) (H : Good h (m+1)) (a : 3 ≤ i) (b : i ≤ n) (c : 3 ≤ j) (d : j ≤ m) :
    FormLe (tape g n) i (tape h m) j ↔ kle (kno g i) (kno h j) := by
  unfold FormLe kle
  rw [kind_tape a b (G i (by omega) (by omega)),kind_tape c d (H j (by omega) (by omega)),level_tape G i a b,level_tape H j c d]

theorem two_pt (G : Good g (n+1)) (a : 3 ≤ i) (b : i ≤ n) : 2 ≤ pt g i := by
  have L := G i (by omega) (by omega)
  cases c : g i with
  | B => have := (Shape.law_B c).mp L; omega
  | R => rw [Shape.pt_R c]
  | N z => have := (Shape.law_N c).mp L; rw [Shape.pt_N c]; omega
  | K z => have := (Shape.law_K c).mp L; rw [Shape.pt_K c]; omega
  | F z => have := (Shape.law_F c).mp L; rw [Shape.pt_F c]; omega
  | S t z => have := (Shape.law_S c).mp L; rw [Shape.pt_S c]; omega
  | V => rw [Shape.pt_V c]; omega

/-- The steps from row to row, as long as they stay at rows from 3 on. -/
theorem iter_tape (H : Good h (m+1)) (a : 3 ≤ i) (b : i ≤ m) : ∀ k, (∀ j < k, 1 ≤ j → 3 ≤ (pt h)^[j] i) →
    (goal (tape h m))^[k] i = (pt h)^[k] i ∧ (pt h)^[k] i + k ≤ i
  | 0,_ => ⟨rfl,le_rfl⟩
  | k+1,q => by
    obtain ⟨e,l⟩ := iter_tape H a b k fun j u v => q j (by omega) v
    have t : 3 ≤ (pt h)^[k] i := by
      rcases Nat.eq_zero_or_pos k with rfl|p
      · exact a
      · exact q k (by omega) p
    have L := H ((pt h)^[k] i) (by omega) (by omega)
    have := pt_lt L (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',e,goal_tape t (by omega) L]
    exact ⟨rfl,by omega⟩
theorem iter_back (H : Good h (m+1)) (a : 3 ≤ i) (b : i ≤ m) : ∀ k, (∀ j < k, 1 ≤ j → 3 ≤ (goal (tape h m))^[j] i) → ∀ j < k, 1 ≤ j → 3 ≤ (pt h)^[j] i
  | 0,_,j,l,_ => by omega
  | k+1,q,j,l,p => by
    have ih := iter_back H a b k fun j u v => q j (by omega) v
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · exact ih j l p
    · rw [← (iter_tape H a b _ ih).1]; exact q _ (by omega) p

/-- **On lawful tapes `Embeds` is `LiftEmb`.** -/
theorem embeds_tape (G : Good g (n+1)) (H : Good h (m+1)) : Embeds (tape g n) (tape h m) ↔ LiftEmb (tape g n) (tape h m) := by
  rw [Shape.lift_iff G H]
  unfold Embeds
  rw [tape_length,tape_length]
  refine exists_congr fun f => ?_
  have three : f 2 = 2 → (∀ i j, 2 ≤ i → i < j → j ≤ n → f i < f j) → ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun t mo i a b => by
    have := mo 2 i le_rfl (by omega) b; omega
  constructor
  · rintro ⟨t,mo,le,q⟩
    have f3 := three t mo
    refine ⟨t,fun j a i b c => mo i j c b (by omega),fun i a b => le i b (by omega),fun i a b => ?_,fun i a b => ?_⟩
    · exact (form_tape G H b (by omega) (f3 i b (by omega)) (le i (by omega) (by omega))).mp (q i b (by omega)).1
    · obtain ⟨_,k,k1,ke,kj⟩ := q i b (by omega)
      have L := G i (by omega) (by omega)
      have F := f3 i b (by omega)
      have Fm := le i (by omega) (by omega)
      have s3 := iter_back H F Fm k fun j u v => (kj j v u).1
      obtain ⟨e,l⟩ := iter_tape H F Fm k s3
      refine ⟨two_pt G b (by omega),pt_lt L (by omega),k,by omega,k1,by rw [← e,ke,goal_tape b (by omega) L],fun j u v => ⟨s3 j u v,?_⟩⟩
      obtain ⟨e',l'⟩ := iter_tape H F Fm j fun j' u' v' => s3 j' (by omega) v'
      have := (kj j v u).2
      rw [e'] at this
      exact (form_tape G H b (by omega) (s3 j u v) (by omega)).mp this
  · intro M
    have mo : ∀ i j, 2 ≤ i → i < j → j ≤ n → f i < f j := fun i j a b c => M.mono j (by omega) i b a
    have f3 := three M.two mo
    refine ⟨M.two,mo,fun i a b => M.le i (by omega) a,fun i a b => ?_⟩
    have F := f3 i a b
    have Fm := M.le i (by omega) (by omega)
    refine ⟨(form_tape G H a b F Fm).mpr (M.kind i (by omega) a),?_⟩
    obtain ⟨_,_,k,_,k1,ke,kj⟩ := M.ref i (by omega) a
    have s3 := fun j u v => (kj j u v).1
    refine ⟨k,k1,by rw [(iter_tape H F Fm k s3).1,ke,goal_tape a b (G i (by omega) (by omega))],fun j u v => ?_⟩
    obtain ⟨e',l'⟩ := iter_tape H F Fm j fun j' u' v' => s3 j' (by omega) v'
    rw [e']
    exact ⟨s3 j v u,(form_tape G H a b (s3 j v u) (by omega)).mpr (kj j v u).2⟩

theorem lawful_chain (h : InChain P) : Lawful P := by
  obtain ⟨n,w⟩ := inChain_iff.mp h
  exact cone_lawful w
theorem embeds_iff (hP : InChain P) (hQ : InChain Q) : Embeds P Q ↔ LiftEmb P Q := by
  obtain ⟨g,n,rfl,G⟩ := lawful_chain hP
  obtain ⟨h,m,rfl,H⟩ := lawful_chain hQ
  exact embeds_tape G H
theorem noV_iff (hP : InChain P) : NoV P ↔ Shape.NoV P := by
  obtain ⟨g,n,rfl,G⟩ := lawful_chain hP
  unfold NoV Shape.NoV
  rw [tape_length]
  have q : ∀ i, 3 ≤ i → i ≤ n → (kind (tape g n) i ≠ 2 ↔ kdAt (tape g n) i ≠ V) := fun i a b => by
    rw [kind_tape a b (G i (by omega) (by omega)),Shape.kdAt_tape G (by omega) b]
    unfold kno
    cases g i <;> simp
  exact ⟨fun k i a b => (q i b (by omega)).mp (k i b (by omega)),fun k i a b => (q i a b).mpr (k i (by omega) a)⟩

/-! ## The theorems -/

theorem chain_valid (h : InChain P) : RawBLPWellFormed.Valid P := by
  obtain ⟨n,w⟩ := inChain_iff.mp h
  exact ((rootAt BOPath.Above.Product.epsilon_jump n).1.reached w).valid
theorem chain_rank (h : InChain P) : PlainRank P x ↔ HasRankRaw P x := rank_iff (chain_valid h)

theorem embedsRank : EmbedsRank := by
  intro P Q x y hP hQ rx ry l v e
  rw [C_eq] at l
  have a := inChain_iff.mp hP; have b := inChain_iff.mp hQ
  have rx := (chain_rank hP).mp rx; have ry := (chain_rank hQ).mp ry; have e := (embeds_iff hP hQ).mp e
  rcases v with v|v
  · exact lift_rank_noV a b rx ry l ((noV_iff hP).mp v) e
  · exact lift_rank a b rx ry l ((noV_iff hQ).mp v) e
theorem embedsNeedsNoV : EmbedsNeedsNoV := by
  obtain ⟨a,b,⟨x,y,rx,ry,l,lc⟩,e⟩ := noV_needed
  have hP := inChain_iff.mpr a
  have hQ := inChain_iff.mpr b
  exact ⟨topU,topV,x,y,hP,hQ,(chain_rank hP).mpr rx,(chain_rank hQ).mpr ry,by rw [C_eq]; exact lc,(embeds_iff hP hQ).mpr e,l⟩
theorem embedsWqo : EmbedsWqo := by
  intro P h
  obtain ⟨i,j,l,e⟩ := lift_wqo_all P fun i => inChain_iff.mp (h i)
  exact ⟨i,j,l,(embeds_iff (h i) (h j)).mpr e⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.treeTheorem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.embedsRank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.embedsNeedsNoV
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.embedsWqo

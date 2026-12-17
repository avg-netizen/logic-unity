import LogicUnity.CrossRepo.Wilken2021UpsilonInf
import LogicUnity.CrossRepo.Wilken2021TS

namespace LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open Ordinal Order
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
noncomputable section

abbrev O := Ordinal.{0}

inductive Code
  | hole (p : O)
  | sum (l r : Code)
  | theta (base : O) (level : ℕ) (arg : Code)

def val : Code → O
  | .hole p => p
  | .sum l r => val l + val r
  | .theta t k c => thetaLim (baseΩ t) k (val c)

def peak : Code → O
  | .hole p => p
  | .sum l r => max (peak l) (peak r)
  | .theta _ _ c => peak c

def Valid : Code → Prop
  | .hole _ => True
  | .sum l r => Valid l ∧ Valid r
  | .theta t k c => IsE1 t ∧ val c < baseΩ t (k+2) ∧ Valid c

def AtBase (t : O) : Code → Prop
  | .hole p => p<t
  | .sum l r => AtBase t l ∧ AtBase t r
  | .theta b _ c => b=t ∧ AtBase t c

theorem atBase_peak {t : O} {c : Code} (h : AtBase t c) : peak c<t := by
  induction c with
  | hole p => exact h
  | sum l r il ir => exact max_lt (il h.1) (ir h.2)
  | theta b k c ih => exact ih h.2

private theorem parse : ∀ {t x : O} {m : ℕ}, IsE1 t → TLim (baseΩ t) m x →
      ∃ c, Valid c ∧ val c=x ∧ peak c<baseΩ t m ∧
        (m=0 → AtBase t c) := by
  intro t x m ht h
  induction h with
  | @lowΩ y hy =>
    exact ⟨.hole y,trivial,rfl,hy,fun h => by simpa [AtBase,h] using hy⟩
  | @add y z hy hz iy iz =>
    obtain ⟨a,va,ea,pa,ba⟩ := iy
    obtain ⟨b,vb,eb,pb,bb⟩ := iz
    exact ⟨.sum a b,⟨va,vb⟩,by simp [val,ea,eb],max_lt pa pb,fun h => ⟨ba h,bb h⟩⟩
  | @high k y hk hd hy ih =>
    obtain ⟨c,vc,ec,pc,bc⟩ := ih
    exact ⟨.theta t k c,⟨ht,ec.symm ▸ hd,vc⟩,by simp [val,ec],pc,fun h => ⟨rfl,bc h⟩⟩


theorem parseAt {t x : O} (ht : IsE1 t) (hx : x< infOp t) :
    ∃ c, Valid c ∧ AtBase t c ∧ val c=x := by
  have L := baseLadder ht
  have hc : x < baseΩ t 1 := hx.trans (infOp_lt_baseΩ_one ht)
  have hi : x < oneInf (baseΩ t) := hx
  have h := (TLim_zero_iff_lt_oneInf L hc).2 hi
  obtain ⟨c, v, e, _, b⟩ := parse ht h
  exact ⟨c,v,b rfl,e⟩

/-- The left endpoint of the unique υ segment, with initial base 1. -/
def floorBase (p : O) : O :=
  let s := upsilonSeg p
  max (upsilon (s.1+s.2)) 1

theorem floorBase_IsE1 (p : O) : IsE1 (floorBase p) := isE1_max (upsilon_zero_or_eps _)

theorem floorBase_le {p : O} (h : 0<p) : floorBase p≤p :=
  max_le (upsilonSeg_spec p).2.1 (Order.one_le_iff_pos.2 h)

theorem floorBase_cover (p : O) : p< infOp (floorBase p) := by
  unfold floorBase
  rw [←upsilon_add_one]
  exact (upsilonSeg_spec p).2.2

/-- The paragraph in Definition 3.40 asking for the first segment containing
the finite parameter set can be decided by its greatest parameter. -/
theorem floor_segment_minimal {p j : O} (h : p<upsilon (j+1)) :
    (upsilonSeg p).1+(upsilonSeg p).2≤j := by
  have h' := (upsilonSeg_spec p).2.1.trans_lt h
  exact Order.le_of_lt_succ (upsilon_strictMono.lt_iff_lt.mp h')

def subst (f : O → Code) : Code → Code
  | .hole p => f p
  | .sum l r => .sum (subst f l) (subst f r)
  | .theta t k c => .theta t k (subst f c)

theorem subst_preserves {f : O → Code} (v : ∀ p, val (f p)=p) (vf : ∀ p, Valid (f p)) (c : Code) :
    val (subst f c)=val c ∧ (Valid c → Valid (subst f c)) := by
  induction c with
  | hole p => exact ⟨v p,fun _ => vf p⟩
  | sum l r il ir =>
    exact ⟨by simp [subst,val,il.1,ir.1],fun h => ⟨il.2 h.1,ir.2 h.2⟩⟩
  | theta t k c ih =>
    exact ⟨by simp [subst,val,ih.1],fun h => ⟨h.1,ih.1.symm ▸ h.2.1,ih.2 h.2.2⟩⟩

/-- Choose one actual T_τ term for every parameter in [τ,τ^∞). -/
def replacements (t : O) : O → Code := fun p =>
  if h : t≤p ∧ p< infOp t ∧ IsE1 t then Classical.choose (parseAt h.2.2 h.2.1) else .hole p

theorem replace_value (t p : O) : val (replacements t p)=p := by
  unfold replacements
  split
  · rename_i h
    exact (Classical.choose_spec (parseAt h.2.2 h.2.1)).2.2
  · rfl

theorem replace_valid (t p : O) : Valid (replacements t p) := by
  unfold replacements
  split
  · rename_i h
    exact (Classical.choose_spec (parseAt h.2.2 h.2.1)).1
  · trivial

theorem replace_peak {t p : O} (ht : IsE1 t) (hi : p< infOp t) :
    peak (replacements t p)<t := by
  unfold replacements
  split
  · rename_i h
    exact atBase_peak (Classical.choose_spec (parseAt h.2.2 h.2.1)).2.1
  · rename_i h
    exact not_le.mp fun h' => h ⟨h',hi,ht⟩

private theorem subst_peak {f : O → Code} {c : Code} {top bound : O} (h : peak c≤top)
    (a : ∀ p≤top, peak (f p)<bound) : peak (subst f c)<bound := by
  induction c with
  | hole p => exact a p h
  | sum l r il ir => exact max_lt (il ((le_max_left _ _).trans h)) (ir ((le_max_right _ _).trans h))
  | theta t k c ih => exact ih h

def greedyStep (c : Code) : Code := subst (replacements (floorBase (peak c))) c

theorem step_preserves (c : Code) :
    val (greedyStep c)=val c ∧ (Valid c → Valid (greedyStep c)) :=
  subst_preserves (replace_value _) (replace_valid _) c

theorem step_below_base (c : Code) : peak (greedyStep c)<floorBase (peak c) :=
  subst_peak le_rfl fun _ h => replace_peak (floorBase_IsE1 _) (h.trans_lt (floorBase_cover _))

theorem greedy_decreases {c : Code} (h : 0<peak c) : peak (greedyStep c)<peak c :=
  (step_below_base c).trans_le (floorBase_le h)

/-- A finite run records bases in descending order of processing.
A zero peak means all parameter leaves have value zero. -/
inductive Resolves : Code → List O → Code → Prop
  | done {c : Code} : peak c=0 → Resolves c [] c
  | more {c d : Code} {l : List O} : 0<peak c → Resolves (greedyStep c) l d →
      Resolves c (floorBase (peak c)::l) d

theorem finite_resolving_run (c : Code) : ∃ bases d, Resolves c bases d := by
  suffices h : ∀ a : O, ∀ c : Code, peak c=a → ∃ bases d, Resolves c bases d by exact h _ c rfl
  intro a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    intro c eq
    rcases eq_zero_or_pos (peak c) with z | h
    · exact ⟨[],c,.done z⟩
    · obtain ⟨l,d,r⟩ := ih _ ((greedy_decreases h).trans_eq eq) _ rfl
      exact ⟨_,d,.more h r⟩

theorem run_preserves {c d : Code} {bases : List O} (r : Resolves c bases d) :
    peak d=0 ∧ val d=val c ∧ (Valid c → Valid d) := by
  induction r with
  | done h => exact ⟨h,rfl,id⟩
  | @more c d l z r ih =>
    have s := step_preserves c
    exact ⟨ih.1,ih.2.1.trans s.1,fun h => ih.2.2 (s.2 h)⟩

theorem run_bases {c d : Code} {bases : List O} (r : Resolves c bases d) :
    bases.Pairwise (· > ·) ∧ ∀ b∈bases, IsE1 b ∧ b≤peak c := by
  induction r with
  | done h => simp
  | @more c d l hp r ih =>
    have h₁ := floorBase_le hp
    have h₂ := step_below_base c
    refine ⟨List.pairwise_cons.2 ⟨fun b hb => (ih.2 b hb).2.trans_lt h₂,ih.1⟩,?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hl
    · exact ⟨floorBase_IsE1 _,h₁⟩
    · exact ⟨(ih.2 b hl).1,((ih.2 b hl).2.trans_lt h₂).le.trans h₁⟩

/-- The literal Definition 3.41 size on a represented (not necessarily ANF) tree. -/
def termLength : Code → ℕ
  | .hole _ => 0
  | .sum l r => termLength l + termLength r
  | .theta _ _ c => if val c=0 then 1 else termLength c+4

theorem has_closed_representation (x : O) :
    ∃ c : Code, Valid c ∧ peak c=0 ∧ val c=x := by
  obtain ⟨c,v,_,e⟩ := parseAt (floorBase_IsE1 x) (floorBase_cover x)
  obtain ⟨bs,d,r⟩ := finite_resolving_run c
  have h := run_preserves r
  exact ⟨d,h.2.2 v,h.1,h.2.1.trans e⟩


def OnlyZeroHoles : Code → Prop
  | .hole p => p=0
  | .sum l r => OnlyZeroHoles l ∧ OnlyZeroHoles r
  | .theta _ _ c => OnlyZeroHoles c

theorem peak_zero_iff (c : Code) : peak c=0 ↔ OnlyZeroHoles c := by
  induction c with
  | hole p => rfl
  | sum l r il ir =>
    change max (peak l) (peak r)=0 ↔ OnlyZeroHoles l ∧ OnlyZeroHoles r
    rw [←il,←ir]
    constructor
    · intro h
      exact ⟨le_antisymm ((le_max_left _ _).trans_eq h) zero_le,
        le_antisymm ((le_max_right _ _).trans_eq h) zero_le⟩
    · rintro ⟨l0,r0⟩
      simp [l0,r0]
  | theta b k c ih => exact ih

theorem run_unique {c d e : Code} {l m : List O}
    (a : Resolves c l d) (b : Resolves c m e) : l=m ∧ d=e := by
  induction a generalizing m e with
  | done z =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | more p _ => exact ((ne_of_gt p) z).elim
  | @more c d l p r ih =>
    cases b with
    | done z => exact ((ne_of_gt p) z).elim
    | more _ r' =>
      obtain ⟨rfl,rfl⟩ := ih r'
      exact ⟨rfl,rfl⟩

end
end LogicUnity.CrossRepo.Wilken2021W31GreedyResolution

#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.parseAt
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.floor_segment_minimal
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.step_preserves
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.greedy_decreases
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.finite_resolving_run
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.run_preserves
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.run_bases
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.has_closed_representation
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.peak_zero_iff
#print axioms LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.run_unique

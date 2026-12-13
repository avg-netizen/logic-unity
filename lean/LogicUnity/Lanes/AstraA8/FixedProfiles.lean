import LogicUnity.Lanes.AstraA8.HistoryCuts

/-! Fixed cuts have only finitely many external row signatures. The
renaming can vary without bound at at most one external address. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {x y z : Checked}

def Checked.profile (x : Checked) : Finset (ℕ × ℕ × Stamp) :=
  (x.arg.toFinset.filter (fun t=>src t≤x.op.H.length)).image (fun t=>(src t,hd t,stamp t))

theorem mem_profile {p b : ℕ} {s : Stamp} :
    (p,b,s)∈x.profile ↔
    ∃ t∈x.arg, src t≤x.op.H.length ∧ src t=p ∧ hd t=b ∧ stamp t=s := by
  simp [Checked.profile,and_assoc]

def rowsUpTo (n : ℕ) : ℕ → Finset Row
  | 0 => {[]}
  | j+1 => insert [] ((Finset.range (n+1)).biUnion
      (fun i=>(rowsUpTo n j).image (List.cons i)))

theorem rowsUpTo_mem {n j : ℕ} {l : Row} (len : l.length≤j) (bd : ∀ i∈l,i≤n) :
    l∈rowsUpTo n j := by
  induction j generalizing l with
  | zero => simp_all [rowsUpTo]
  | succ j ih =>
    cases l with
    | nil => simp [rowsUpTo]
    | cons a l =>
      rw [rowsUpTo]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (bd _ (by simp))),
        Finset.mem_image.mpr ⟨l,ih (by simpa using len)
          (fun i m=>bd i (by simp [m])),rfl⟩⟩)

def signatures (n : ℕ) : Finset (ℕ × ℕ × Stamp) :=
  Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range 7 ×ˢ Finset.range 7 ×ˢ rowsUpTo n 6

theorem Checked.profile_bound (x : Checked) : x.profile ⊆ signatures x.op.H.length := by
  rintro ⟨p,b,s⟩ m
  obtain ⟨t,mt,le,rfl,rfl,rfl⟩ := mem_profile.mp m
  have u := (row_mem x.test.valid (List.mem_append_right _ mt)).choose_spec
  have w : t.1.length≤6 := by
    simpa [mapRow] using x.six.2.2 (mapRow x.op.f t)
      (List.mem_append_right _ (List.mem_map_of_mem mt))
  have f := u.step_fits
  simp only [signatures,stamp,Finset.mem_product,Finset.mem_range]
  refine ⟨by omega,by have := hd_src u;omega,by omega,by omega,
    rowsUpTo_mem ((List.length_filter_le ..).trans w) ?_⟩
  intro i mi
  exact (of_decide_eq_true (List.mem_filter.mp mi).2).trans le

theorem FixedCut.trans (d : FixedCut z y) (e : FixedCut y x) : FixedCut z x :=
  ⟨d.1.trans e.1,e.2.1,d.2.2.1,e.2.2.2.1.trans d.2.2.2.1,e.2.2.2.2.trans d.2.2.2.2⟩

theorem FixedCut.sub (e : FixedCut y x) : x.profile⊆y.profile := by
  rintro ⟨p,b,s⟩ m
  obtain ⟨t,mt,le,rfl,rfl,rfl⟩ := mem_profile.mp m
  exact mem_profile.mpr ⟨t,e.2.2.2.2.subset mt,by rwa [←e.2.2.2.1],rfl,rfl,rfl⟩

/-- Only one external address can be sent above the lower cut,
including when the actual interval has been cropped. -/
def SingleLate (x : Checked) :=
  ∀ i j, i≤x.op.H.length → j≤x.op.H.length →
    x.op.H.length+1<x.op.f i → x.op.H.length+1<x.op.f j → i=j

theorem Switch.singleLate (e : Switch y x) : SingleLate y := by
  obtain ⟨z,_,⟨t,W,q,a,B,Z,l,part,v,_,_,_,_,cases⟩,nd⟩ := e
  obtain ⟨h,_,f,_⟩ := cases.resolve_left (fun r=>nd r.1)
  have six : Six (W++[q]) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,_⟩ := l
    exact Below.six z.six d
  unfold SingleLate
  rw [h,f]
  cases part with
  | rep lo eq =>
    intro i j li _ hi _
    change _<sh (_+1) _ i at hi
    rw [sh,if_pos (by exact Nat.lt_succ_of_le li)] at hi;omega
  | copy hi =>
    have u := rowAt_last six.1
    have low : 3≤cutLo q := hi.trans (head_le_cut u.increasing u.step_fits)
    have bd := cuts u
    have len : (copyOp W q).H.length=cutLo q-1 := by
      change (W.take _).length=_;rw [List.length_take];omega
    rw [len,show cutLo q-1+1=cutLo q by omega]
    intro i j li lj ai aj
    change cutLo q<act q i at ai
    change cutLo q<act q j at aj
    have dom (k) (a : cutLo q<act q k) : Dom q k := by
      intro l
      unfold act at a
      rw [if_pos l] at a
      cases eq : apEntry q.1 q.2 k with
      | none => rw [eq] at a;exact False.elim (Nat.not_lt_zero _ a)
      | some w => exact ⟨w,rfl⟩
    have di := dom i ai
    have dj := dom j aj
    have w := six.2.2 q (by simp)
    have nic := six.2.1 q (by simp) (by rw [u.own];omega)
    have ns : suitable q.1=false := by
      rcases nic with ⟨_,_,e⟩|⟨_,_,_,_,e⟩|a
      · rw [e] at hi;contradiction
      · rw [e] at hi;contradiction
      exact a.2
    have sz : q.1.length=6 := by
      by_contra n
      have sm : q.1.length≤4 := by
        by_contra! more
        simp [suitable,show q.1.length=5 by omega] at ns
      exact ai.not_ge (Five.short_image u sm di (by omega))
    obtain ⟨p,one⟩ := six_only u sz
    have eq := (one i di (by omega) ai).trans (one j dj (by omega) aj).symm
    have F := act_ren u hi
    rcases lt_trichotomy i j with l|e|l
    · exact ((F.lt di dj l).ne eq).elim
    · exact e
    exact ((F.lt dj di l).ne eq.symm).elim

theorem Growth.singleLate (e : Growth y x) : SingleLate y := by
  have chain := e.1
  clear e
  induction chain with
  | single h => exact h.singleLate
  | tail _ _ ih => exact ih

#print axioms mem_profile
#print axioms rowsUpTo_mem
#print axioms Checked.profile_bound
#print axioms FixedCut.trans
#print axioms FixedCut.sub
#print axioms Switch.singleLate
#print axioms Growth.singleLate
end LogicUnity.Lanes.AstraA8.Transform

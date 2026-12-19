import LogicUnity.CrossRepo.JointPinsApplicationTest

/-!
# All finite application instances are equivalent to split rows

The low portion is moved by j. The high portion, on the second
image, is fixed. Points of a finite test subject to neither of
the prescribed actions are included in the response problem.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}

open JointPinsSlidingDichotomy JointPinsParamClosureEquiv JointPinsStageOneParamThreshold
open JointPinsLaneTwoSidedPin


variable {j : Ω → Ω}

theorem pin_list (h : Mover j p) (F : Finset Ω) (v : p < t) (i : InPins j p t)
    (s : ∀ x ∈ F, x < t) :
    ∃ n x, Pins j p n x ∧ x n = t ∧
      ∀ z ∈ F, p ≤ z → InPins j p z → ∃ i < n, x i = z := by
  classical
  let H := insert p (insert t (F.filter (fun y => p ≤ y ∧ InPins j p y)))
  have b : ∀ y ∈ H, p ≤ y ∧ y ≤ t ∧ InPins j p y := by
    intro y r
    simp only [H,Finset.mem_insert,Finset.mem_filter] at r
    rcases r with rfl|rfl|⟨a,k,e⟩
    exacts [⟨le_rfl,v.le,.inl h.moves⟩,⟨v.le,le_rfl,i⟩,⟨k,(s _ a).le,e⟩]
  obtain ⟨n,w,D,e,r,_⟩ := diagram (show H.Nonempty from ⟨p,Finset.mem_insert_self _ _⟩)
  have inH (k) : w k ∈ H := by
    change w k ∈ (H : Set Ω)
    rw [←e]
    exact Set.mem_range_self _
  have idx (z) (m : z ∈ H) : ∃ k, w k = z := by
    change z ∈ Set.range w
    rwa [e]
  obtain ⟨l,q⟩ := idx p (Finset.mem_insert_self _ _)
  obtain ⟨k,z⟩ := idx t (by simp [H])
  have a : w 0 = p := le_antisymm
    ((r.1.monotone (Fin.zero_le l)).trans_eq q) (b _ (inH _)).1
  have c : w (Fin.last n) = t := le_antisymm (b _ (inH _)).2.1
    (z.symm.trans_le (r.1.monotone (Fin.le_last k)))
  refine ⟨n,extend w,⟨a,?_,?_⟩,?_,?_⟩
  · intro i k r1 l1
    apply r.1
    simp only [Fin.mk_lt_mk]
    omega
  · exact fun _ _ => (b _ (inH _)).2.2
  · simpa only [extend,min_self,Fin.last] using c
  intro y u b' i'
  obtain ⟨k1,r1⟩ := idx y (by simp [H,u,b',i'])
  have j1 : k1 < Fin.last n := r.1.lt_iff_lt.mp (by rw [r1,c];exact s _ u)
  have j2 : k1.val < n := j1
  refine ⟨k1.val,j2,?_⟩
  simpa only [extend,min_eq_left j2.le,Fin.eta] using r1

theorem ApplicationRows.bounded (r : ApplicationRows j p) (h : Mover j p)
    (v : p < t) (i : InPins j p t) (s : ∀ z ∈ F, z < t) :
    ∃ f, AppOn j p F f ∧ ∀ z ∈ F, f z < desired j p t := by
  classical
  obtain ⟨n,x,l,b,u⟩ := pin_list h F v i s
  obtain ⟨f,d,m⟩ := ((row_iff h l).mp (r _ _ l)) F (fun _ z => (s _ z).trans_eq b.symm)
  have g (z) (w : z ∈ F) (q : InPins j p z) : f z = desired j p z := by
    rcases lt_or_ge z p with k|k
    · exact (d.fix _ w k).trans (if_pos (k.trans h.moves)).symm
    obtain ⟨a,e,rfl⟩ := u _ w k q
    exact m _ e w
  refine ⟨f,⟨d.mono,d.keep,fun z w k => (g _ w (.inl k)).trans (if_pos k),
    fun a w => (g _ w (.inr ⟨a,rfl⟩)).trans (desired_image h _)⟩,?_⟩
  simpa only [Function.comp_apply,b] using d.bound

theorem application_rows_iff [NoMaxOrder Ω] (h : Mover j p) :
    LocalApplication j p ↔ ApplicationRows j p := by
  refine ⟨LocalApplication.rows h,?_⟩
  intro e F
  have i : (insert p F).Nonempty := ⟨p,Finset.mem_insert_self _ _⟩
  obtain ⟨t,r⟩ := exists_gt ((insert p F).max' i)
  have k (z) (m : z ∈ insert p F) : z < j t :=
    ((Finset.le_max' _ z m).trans_lt r).trans_le h.mono.le_apply
  obtain ⟨f,v,_⟩ := e.bounded (F:=F) h (k p (Finset.mem_insert_self _ _)) (.inr ⟨t,rfl⟩)
    (fun _ s => k _ (Finset.mem_insert_of_mem s))
  exact ⟨f,v⟩

theorem application_full (h : Mover j p) (g : LocalApplication j p) : Full (orbit j p) := by
  have k (i : ℕ) : desired j p (orbit j p i) = advance (orbit j p) i := by
    cases i with
    | zero => exact if_pos h.moves
    | succ i =>
      have q : j p ≤ orbit j p (i+1) := h.orbit_mono.monotone
        (show 1 ≤ i+1 from Nat.succ_le_succ (Nat.zero_le _))
      rw [desired,if_neg q.not_gt,advance,if_neg (by omega),orbit_succ (i+1)]
  refine full_of_head h.orbit_mono ?_ (fun _ => (orbit_succ _).symm) h.keep
  intro n
  have z : Pins j p n (orbit j p) := by
    refine ⟨rfl,fun _ _ v _ => h.orbit_mono v,?_⟩
    rintro (_|i) _
    · exact .inl h.moves
    exact .inr ⟨_,(orbit_succ _).symm⟩
  exact (g.rows h n _ z).congr (fun _ _ => k _) (fun _ _ => (orbit_succ _).symm)

theorem stage_le_critical (h : Mover j p) (v : LocalApplication j p) : S ≤ p :=
  full_high hreg (application_full h v)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.pin_list
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ApplicationRows.bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.application_rows_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.application_full
#print axioms LogicUnity.CrossRepo.JointPinsRoom.stage_le_critical

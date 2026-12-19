import LogicUnity.CrossRepo.JointPinsQiCut
import LogicUnity.CrossRepo.JointPinsStageOneClosure

/-!
# Simultaneous parameter-preserving compression of Qi certificates

The same function works for the active rows and the pointer
triples of all valid certificates supported by one finite set.
The cut is defined using only increasing Act lists.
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

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawAffineTransient
open LogicUnity.Lanes.AstraA8
open ReflectionCertificates.CleanRows
open JointPinsStageOneClosure (cleanRankSup hasRankRaw_lt_stage_one)
variable {P : Pat} {θ : ℕ → Ω}

theorem Placement.cert (d : Placement (qiTests Ω) a F f) (v : Valid P)
    (c : Cert (system Ω) P θ) (s : ∀ i ≤ P.length + 1, θ i ∈ F) :
    Cert (system Ω) P (f ∘ θ) := by
  refine ⟨fun i j r h => d.mono _ (s i (r.trans_le h).le) _ (s j h) (c.mono i j r h),?_⟩
  intro z e
  obtain ⟨k,b,rfl⟩ := List.getElem_of_mem e
  have y := v.rows k b
  have ent (x) (h : x ∈ P[k].1) : x ≤ P.length + 1 := by
    have := y.entry_le h
    omega
  have act (xs : List ℕ) (sub : List.Sublist xs P[k].1) {l : ℕ}
      (h : JointPins.Act (xs.map θ) l) : JointPins.Act (xs.map (f ∘ θ)) l := by
    have inc : (xs.map θ).Pairwise (· < ·) := by
      rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j m n r
      exact c.mono _ _ (List.pairwise_iff_getElem.mp (y.increasing.sublist sub) i j m n r)
        (ent _ (sub.subset (List.getElem_mem n)))
    have u := d.keep _ _ inc h fun x p => by
      obtain ⟨i,t,rfl⟩ := List.mem_map.mp p
      exact s _ (ent _ (sub.subset t))
    rw [←List.map_map]
    exact u.2
  exact ⟨fun z => act _ (List.Sublist.refl _) ((c.rows _ e).1 z),
    fun p i j r => act [p,i,j] (l:=1) (by
      rw [r]; exact List.sublist_append_right [0,1,2] [p,i,j]) ((c.rows _ e).2 p i j r)⟩

theorem joint_certificates (hreg : OmegaRegular Ω) (h : First (qiTests Ω) a)
    (F : Finset Ω) :
    ∃ f : Ω → Ω, (∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y) ∧
      (∀ x ∈ F, f x < a) ∧ (∀ x ∈ F, x < a → f x = x) ∧
      ∀ (P : Pat) (θ : ℕ → Ω), Valid P → Cert (system Ω) P θ →
        (∀ i ≤ P.length + 1, θ i ∈ F) → Cert (system Ω) P (f ∘ θ) := by
  obtain ⟨f,p,t⟩ := close_split hreg h qi_split F
  exact ⟨f,p.mono,p.bound,t,fun _ _ v c => p.cert v c⟩

theorem qi_cert_below (hreg : OmegaRegular Ω) (h : First (qiTests Ω) a) (v : Valid P)
    (c : Cert (system Ω) P θ) :
    ∃ θ' : ℕ → Ω, Cert (system Ω) P θ' ∧
      ∀ i ≤ P.length + 1, θ' i < a ∧ (θ i < a → θ' i = θ i) := by
  classical
  let F := (Finset.range (P.length+2)).image θ
  have s (i) (t : i ≤ P.length+1) : θ i ∈ F :=
    Finset.mem_image_of_mem θ (Finset.mem_range.mpr (by omega))
  obtain ⟨f,p,t⟩ := close_split hreg h qi_split F
  exact ⟨_,p.cert v c s,fun _ j => ⟨p.bound _ (s _ j),t _ (s _ j)⟩⟩

private abbrev O := Ordinal.{0}

theorem rank_lt_qi_cut {a α : O} (h : First (qiTests O) a) (v : Valid P) (cl : Clean P)
    (c : ∃ θ, Cert (system O) P θ) (r : HasRankRaw P α) : α < a := by
  obtain ⟨θ,t⟩ := c
  obtain ⟨θ',d,u⟩ := qi_cert_below ordinal_omegaRegular h v t
  exact (hasRankRaw_le_cert_top r v cl d).trans_lt (u _ le_rfl).1

theorem rank_cuts {a b : O} (h : First (qiTests O) a) (k : First (overlapTests O) b) :
    cleanRankSup ≤ a ∧ a ≤ b ∧ b ≤ (iterCore ordinal_omegaRegular 1).val ∧
      (iterCore ordinal_omegaRegular 1).val ≤ coreLimit ordinal_omegaRegular :=
  ⟨Ordinal.iSup_le fun p => (rank_lt_qi_cut h p.2.1 p.2.2.1 p.2.2.2
    (hasRankRaw_lt_stage_one p.2.1 p.2.2.1 p.2.2.2).choose_spec.1).le,qi_le_overlap h k,
    k.le_stage ordinal_omegaRegular,
    iterCore_le_core ordinal_omegaRegular (coreLimit_isCore ordinal_omegaRegular) 1⟩

theorem rank_lt_qi_of_measure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) {a : O} (h : First (qiTests O) a) (v : Valid P) (cl : Clean P) :
    ∃ α : O, HasRankRaw P α ∧ α < a := by
  haveI : Uncountable O := ordinal_omegaRegular.uncountable
  obtain ⟨θ,w⟩ := cert_everywhere (Λ:=O) M
  obtain ⟨α,r⟩ := clean_ranked_of_cert (system O) v cl (w P v)
  exact ⟨α,r,rank_lt_qi_cut h v cl ⟨_,w P v⟩ r⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Placement.cert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.joint_certificates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.qi_cert_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.rank_lt_qi_cut
#print axioms LogicUnity.CrossRepo.JointPinsRoom.rank_cuts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.rank_lt_qi_of_measure

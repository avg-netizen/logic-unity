import LogicUnity.Lanes.AstraA7.TwoExample
import LogicUnity.Lanes.AstraA7.TwoFinite
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

def seat (P : Pat) (h : ℕ) := P++[rt h]++[pt h (h+1)]
def top (P : Pat) (h : ℕ) := seat P h++[largeCap h (h+1)]
def Probe (P : Pat) (h : ℕ) :=
  Boundary P (seat P h) (rename h (h+1) (h+2))

theorem seat_iff (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (v : Valid (top P h)) (s : Stable (top P h)) :
    Ranked (top P h) ↔ Probe P h := by
  have sz : (seat P h).length+1=h+2 := by simp [seat];omega
  have p : P <+: seat P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have k := List.prefix_append (seat P h) [largeCap h (h+1)]
  have b := List.prefix_of_prefix_length_le v.starts k (by change 2≤_;omega)
  have w := v.prefix b k
  have l := stable_prefix v s k
  have y := strong_root hh
  have rv : Ranked (seat P h) := by
    unfold seat at w l ⊢
    rw [List.append_assoc] at w l ⊢
    exact (y.child (pointer _ _) hh rfl).apply ad w l r
  have shape : largeCap h (h+1)=largeCap h (h+1) ∧ h=h ∧ h+2=h+1+1 := ⟨rfl,rfl,rfl⟩
  have eq := cap_face ad p sz v s rv (Or.inl shape)
  refine eq.trans (and_iff_right ?_)
  obtain ⟨ca,ma⟩ := big_copy ad p sz v s (Or.inl shape)
  have wc := M_valid v ma
  have lc := raw_stable v s (show StepR rawStep _ _ from ⟨0,by erw [rawStep,ca];exact ma⟩)
  have vp := v.prefix (List.prefix_of_prefix_length_le v.starts (p.trans k)
    (by change 2≤_;omega)) (p.trans k)
  have pre : seat P h++[Stages.pair h (h+1) (h+2)] <+:
      image (seat P h) (rename h (h+1) (h+2)) P := by
    obtain ⟨D,e⟩ := vp.starts
    rw [←image_base]
    exact (show ∀ Q,base <+: Q → image (seat P h) (rename h (h+1) (h+2)) base <+:
      image (seat P h) (rename h (h+1) (h+2)) Q from by
        rintro _ ⟨E,rfl⟩
        rw [image_add (U:=base) (by decide)];exact List.prefix_append ..) P ⟨D,e⟩
  have wa := wc.prefix (b.trans (List.prefix_append ..)) pre
  have la := stable_prefix wc lc pre
  unfold seat at wa la ⊢
  rw [List.append_assoc,List.append_assoc] at wa la ⊢
  exact (y.child ((leading _ _ _).get (pointer _ _) rfl) hh rfl).apply ad wa la r

theorem pair_iff (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (v : Valid (P++Named.pair h)) (s : Stable (P++Named.pair h))
    (m : M (P++Named.pair h)=some (top P h)) :
    Ranked (P++Named.pair h) ↔ Probe P h := by
  have ca : Raw.case (P++Named.pair h)=.M := by
    have e : P++Named.pair h=P++[rt h]++[Stages.pair 2 h (h+1)] := by rw [List.append_assoc];rfl
    rw [e] at v m ⊢
    have w : Valid (P++[rt h]) := by
      have u := v.dropLast (by simp;omega)
      simpa using u
    exact can_move (rowAt_last v) (show 2≤h by omega) w (by intro z;rw [M,z] at m;contradiction)
  exact (transRank ca m).trans (seat_iff hh ad r (M_valid v m)
    (raw_stable v s ⟨0,by erw [rawStep,ca];exact m⟩))

theorem paired_probe (r : Ranked (paired n)) :
    Ranked (paired (n+1)) ↔ Probe (paired n) (5+2*n) := by
  have eq : paired (n+1)=paired n++Named.pair (5+2*n) := by rw [paired,Named.pairs,←List.append_assoc];rfl
  have v := (Floor.pair_info (n+1)).1
  have s := paired_stable (n+1)
  rw [eq] at v s ⊢
  apply pair_iff (by omega) (by rw [paired_history];exact (PairMoves.history_info n).1) r v s
  rw [←eq,top,seat,paired_history n]
  exact (PairMoves.pair_moves n).2.1

theorem paired_under (n : ℕ) : Under Named.bo (paired n) := by
  have pre : ∀ k,n≤k → paired n <+: paired k := by
    intro k l
    induction l with
    | refl => simp
    | step _ ih =>
      apply ih.trans
      rename_i j _
      have eq : paired (j+1)=paired j++Named.pair (5+2*j) := by rw [paired,Named.pairs,←List.append_assoc];rfl
      rw [eq]
      exact List.prefix_append ..
  have e : rawStep Named.bo n=some (paired (2^(n+1))) := by
    erw [rawStep,Named.named_cases.1];exact Named.E_bo _
  exact .pre (.step .self ⟨n,e⟩) (pre _ (by have := Nat.lt_two_pow_self (n:=n+1);omega))
    (Floor.pair_info n).1.starts

def BOTest := ∀ n,Ranked (paired n) → Probe (paired n) (5+2*n)

theorem bo_test : Ranked Named.bo ↔ BOTest := by
  constructor
  · intro r n a
    exact (paired_probe a).mp (under_rank (valid_iff_syntax.mpr (by decide))
      (stable_of_local (by decide)) r (paired_under (n+1))).2.2
  intro g
  have all : ∀ n,Ranked (paired n) := by
    intro n
    induction n with
    | zero =>
      apply (exists_congr fun α=>Floor.paired_iff 0 α).mpr
      exact root_pair_ranked (X:=[]) (y:=3) (valid_iff_syntax.mpr (by decide)) (by simp [Four]) rfl
    | succ n ih => exact (paired_probe ih).mpr (g n ih)
  have e (m) : rawStep Named.bo m=some (paired (2^(m+1))) := by
    erw [rawStep,Named.named_cases.1];exact Named.E_bo _
  exact (limit_branch e).iff_rank.mpr fun _=>all _

theorem bo_cap (n : ℕ) : Under Named.bo (top (paired n) (5+2*n)) ∧
    Raw.case (top (paired n) (5+2*n))=.M := by
  obtain ⟨ca,ma,cb,_⟩ := PairMoves.pair_moves n
  rw [top,seat,paired_history n]
  exact ⟨.step (paired_under (n+1)) ⟨0,by erw [rawStep,ca];exact ma⟩,cb⟩

#print axioms seat_iff
#print axioms pair_iff
#print axioms paired_probe
#print axioms paired_under
#print axioms bo_test
#print axioms bo_cap
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

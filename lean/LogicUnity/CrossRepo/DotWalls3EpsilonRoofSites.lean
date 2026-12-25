import LogicUnity.CrossRepo.DotWalls3EpsilonRoofRows
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal

inductive Site where
  | finite (m:ℕ) (a:O)
  | tail (a:O)
  | cap
namespace Site
def fits (L:O) : Site→Prop
  | .finite _ a | .tail a => a<L
  | .cap => True
noncomputable def atBase (L:O) : Site→O
  | .finite m a => L*((m+1:ℕ):O)+a
  | .tail a => L*ω+a
  | .cap => L*ω+L

def Before : Site→Site→Prop
  | .finite m a,.finite k b => m<k∨(m=k∧a<b)
  | .finite ..,.tail _ | .finite ..,.cap => True
  | .tail a,.tail b => a<b
  | .tail _,.cap => True
  | _,_ => False

variable {R:Rows} {n:ℕ} {L:O}

theorem fin_upper (m:ℕ) {a:O} (aL:a<L) :
    atBase L (.finite m a) < L*((m+2:ℕ):O) := by
  change L*((m+1:ℕ):O)+a < _
  rw [show L*((m+2:ℕ):O)=L*((m+1:ℕ):O)+L from mul_succ_right L (m+1)]
  exact (add_lt_add_iff_left _).2 aL

theorem finite_lt_tail (B:Base R n L) (m:ℕ) {a:O} (aL:a<L):
    atBase L (.finite m a)<L*ω :=
  (fin_upper m aL).trans (B.mul_lt (m+2))

theorem finite_lt_later (B:Base R n L) {m k:ℕ} {a b:O} (mk:m<k) (ha:a<L) :
    atBase L (.finite m a)<atBase L (.finite k b) :=
  (fin_upper m ha).trans_le ((B.mul_mono (show m+2≤k+1 by omega)).trans le_self_add)

theorem before_iff (B:Base R n L) {u v:Site} (hu:fits L u) (hv:fits L v) :
    atBase L u<atBase L v ↔ Before u v := by
  cases u with
  | finite m a =>
    cases v with
    | finite k b =>
      rcases lt_trichotomy m k with h|rfl|h
      · exact iff_of_true (finite_lt_later B h hu) (Or.inl h)
      · change L*((m+1:ℕ):O)+a<L*((m+1:ℕ):O)+b ↔ _
        simp only [Before,lt_irrefl, false_or,true_and]
        exact add_lt_add_iff_left _
      · exact iff_of_false (finite_lt_later B h hv).not_gt (by simp [Before,h.le,h.ne'])
    | tail b => exact iff_of_true ((finite_lt_tail B m hu).trans_le le_self_add) trivial
    | cap => exact iff_of_true ((finite_lt_tail B m hu).trans_le le_self_add) trivial
  | tail a =>
    cases v with
    | finite m b => exact iff_of_false ((finite_lt_tail B m hv).trans_le le_self_add).not_gt (by simp [Before])
    | tail b => exact add_lt_add_iff_left _
    | cap => exact iff_of_true ((add_lt_add_iff_left _).2 hu) trivial
  | cap =>
    cases v with
    | finite m b => exact iff_of_false ((finite_lt_tail B m hv).trans_le le_self_add).not_gt (by simp [Before])
    | tail b => exact iff_of_false ((add_lt_add_iff_left (L*ω)).2 hv).not_gt (by simp [Before])
    | cap => simp [Before]

theorem lower (B:Base R n L) {u:Site} : L≤atBase L u := by
  cases u with
  | finite m a => exact (by simpa using B.mul_mono (show 1≤m+1 by omega):L≤L*((m+1:ℕ):O)).trans le_self_add
  | tail a => exact B.L_lt_top.le.trans le_self_add
  | cap => exact B.L_lt_top.le.trans le_self_add

theorem upper (B:Base R n L) {u:Site} (h:fits L u) : atBase L u≤L*ω+L := by
  cases u with
  | finite m a => exact (finite_lt_tail B m h).le.trans le_self_add
  | tail a => exact (add_lt_add_iff_left _).2 h |>.le
  | cap => exact le_rfl

theorem site_of_point (B:Base R n L) {x:O} (lo:L≤x) (hi:x≤L*ω+L) :
    ∃ u:Site,fits L u∧atBase L u=x := by
  rcases lt_or_ge x (L*ω) with h|h
  · obtain ⟨k,kx⟩:=lt_mul_nat h
    have ex:∃ k:ℕ,x<L*((k+1:ℕ):O):=⟨k,kx.trans_le (B.mul_mono (Nat.le_succ k))⟩
    let k:=Nat.find ex
    have hx:x<L*((k+1:ℕ):O):=Nat.find_spec ex
    have kp:0<k:=by
      by_contra! no
      have zk:k=0:=by omega
      exact lo.not_gt (by simpa [zk] using hx)
    obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero kp.ne'
    have kl:L*((m+1:ℕ):O)≤x:=by
      by_contra! low
      exact (Nat.find_min' ex low).not_gt (show m<k by omega)
    obtain ⟨a,ha⟩:=exists_add_of_le kl
    have aL:a<L:=by
      apply (add_lt_add_iff_left (L*((m+1:ℕ):O))).1
      rw [←mul_succ_right L (m+1),←ha]
      simpa [hm,Nat.succ_eq_add_one] using hx
    exact ⟨.finite m a,aL,ha.symm⟩
  · obtain ⟨a,rfl⟩:=exists_add_of_le h
    have al:a≤L:=(add_le_add_iff_left _).1 hi
    rcases al.lt_or_eq with lt|rfl
    · exact ⟨.tail a,lt,rfl⟩
    · exact ⟨.cap,trivial,rfl⟩

#print axioms before_iff
#print axioms site_of_point
end Site
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof

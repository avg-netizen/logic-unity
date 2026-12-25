import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLimitExact
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source Walls3LocalizedIsoReflection
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal

variable {R:Rows} {n:ℕ} {L:O}

theorem no_succ_source (B:Base R n L) {x y:O} (h:x+1<y) : ¬R 1 (x+1) y := by
  intro T
  have lim:=strict_row_source_isLimit B.hR (j:=1) (by decide) B.n1 h T
  exact Order.not_isSuccLimit_add_one _ lim

theorem no_succ_target (B:Base R n L) {x y:O} (h:x<y+1) : ¬R 2 x (y+1) := by
  intro T
  have lim:=strict_higher_row_target_isLimit B.hR (j:=2) (by decide) B.hn h T
  exact Order.not_isSuccLimit_add_one _ lim

theorem cap_nat_succ (L:O) (m:ℕ): L*ω+L+((m+1:ℕ):O)=(L*ω+L+(m:O))+1:=by
  simp only [Nat.cast_add,Nat.cast_one,add_assoc]

theorem no_finite_tail_source (B:Base R n L) {r:ℕ} {y:O}
    (h:L*ω+L+(r:O)<y) : ¬ R 1 (L*ω+L+(r:O)) y := by
  cases r with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at h ⊢
    exact fun T=>cap_no_successor B ((rowsN_laws1 B.hR B.n1).between T le_self_add (Order.add_one_le_of_lt h))
  | succ r =>
    rw [cap_nat_succ] at h ⊢
    exact no_succ_source B h

inductive TailSite where
  | inner (a:O)
  | stop (r:ℕ)
namespace TailSite
def fits (L:O) (d:ℕ):TailSite→Prop
  | .inner a=>a<L
  | .stop r=>r≤d
noncomputable def atBase (L:O):TailSite→O
  | .inner a=>L*ω+a
  | .stop r=>L*ω+L+(r:O)
def offset:TailSite→O
  | .inner a=>a
  | .stop _=>0
def Before : TailSite→TailSite→Prop
  | .inner a,.inner b=>a<b
  | .inner _,.stop _=>True
  | .stop r,.stop s=>r<s
  | .stop _,.inner _=>False
noncomputable def Edge (R:Rows) (j:ℕ):TailSite→TailSite→Prop
  | .inner a,.inner b=>if a=0 then j=1 else R j a b
  | .inner a,.stop r=>a=0∧(j=1∨(j=2∧r=0))
  | _,_=>False

variable {R:Rows} {n:ℕ} {L K:O} {d:ℕ}

theorem offset_lt (B:Base R n L) {u:TailSite} (h:fits L d u):offset u<L:=by
  cases u <;> first | exact h | exact B.pos
theorem fit_transfer {u:TailSite} (h:fits L d u) (off:offset u<K):fits K d u:=by
  cases u <;> first | exact off | exact h
theorem lower (B:Base R n L) {u:TailSite}:L*ω≤atBase L u:=by
  cases u with
  | inner => exact le_self_add
  | stop => exact le_self_add.trans le_self_add
theorem upper (B:Base R n L) {u:TailSite} (h:fits L d u):atBase L u≤L*ω+L+(d:O):=by
  cases u with
  | inner a => exact ((add_lt_add_iff_left (L*ω)).2 h).le.trans le_self_add
  | stop r => exact (add_le_add_iff_left _).2 (by exact_mod_cast h)
theorem before_iff (B:Base R n L) {u v:TailSite} (hu:fits L d u) (hv:fits L d v):
    atBase L u<atBase L v ↔ Before u v := by
  cases u with
  | inner a =>
    cases v with
    | inner b=>exact add_lt_add_iff_left _
    | stop r=>exact iff_of_true (((add_lt_add_iff_left (L*ω)).2 hu).trans_le le_self_add) trivial
  | stop r =>
    cases v with
    | inner b=>exact iff_of_false (((add_lt_add_iff_left (L*ω)).2 hv).trans_le le_self_add).not_gt (by simp [Before])
    | stop s=>change L*ω+L+(r:O)<L*ω+L+(s:O)↔r<s;rw [add_lt_add_iff_left];norm_cast

theorem site_of_point (B:Base R n L) {x:O} (lo:L*ω≤x) (hi:x≤L*ω+L+(d:O)) :
    ∃ u:TailSite,fits L d u∧atBase L u=x := by
  rcases lt_or_ge x (L*ω+L) with low|high
  · obtain ⟨a,rfl⟩:=exists_add_of_le lo
    exact ⟨.inner a,(add_lt_add_iff_left _).1 low,rfl⟩
  · obtain ⟨a,rfl⟩:=exists_add_of_le high
    have ad:a≤(d:O):=(add_le_add_iff_left _).1 hi
    obtain ⟨r,rfl⟩:=Ordinal.lt_omega0.mp (ad.trans_lt (natCast_lt_omega0 d))
    exact ⟨.stop r,by exact_mod_cast ad,rfl⟩

theorem edge_iff (B:Base R n L) (reach:R 1 (L*ω) (L*ω+L+(d:O)))
    {u v:TailSite} (hu:fits L d u) (hv:fits L d v) (uv:Before u v)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (atBase L u) (atBase L v) ↔ Edge R j u v := by
  classical
  cases u with
  | inner a =>
    cases v with
    | inner b =>
      change a<b at uv
      change b<L at hv
      rcases eq_zero_or_pos a with rfl|a0
      · simp only [atBase,add_zero,Edge,if_true]
        exact (Base.root_top_type B uv hv.le j1 jn).trans (by simp [hv.ne])
      · simp only [atBase,Edge,if_neg a0.ne']
        exact B.shift_top a0 uv.le hv.le j1 jn
    | stop r =>
      change a<L at hu
      rcases eq_zero_or_pos a with rfl|a0
      · simp only [atBase,add_zero,Edge,true_and]
        cases r with
        | zero => simpa using Base.root_top_type B B.pos le_rfl j1 jn
        | succ r =>
          rw [cap_nat_succ]
          rcases j1.eq_or_lt with rfl|jr
          · have hi:L*ω+L+((r+1:ℕ):O)≤L*ω+L+(d:O):=(add_le_add_iff_left _).2 (by exact_mod_cast hv)
            have go: R 1 (L*ω) (L*ω+L+((r+1:ℕ):O)):=(rowsN_laws1 B.hR B.n1).between reach (le_self_add.trans le_self_add) hi
            rw [cap_nat_succ] at go
            exact iff_of_true go (by simp)
          · have no:¬R j (L*ω) (L*ω+L+(r:O)+1):=fun T=>no_succ_target B
              ((lt_add_of_pos_right _ B.pos).trans_le (le_self_add.trans le_self_add))
              (rowsN_mono B.hR (by decide) (by omega) jn T)
            exact iff_of_false no (by simp [show j≠1 by omega])
      · have no:¬R j (L*ω+a) (L*ω+L+(r:O)):=fun T=>
          Base.after_root_cap_type B a0 hu le_rfl B.n1
            ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl j1 jn T)
              ((add_lt_add_iff_left _).2 hu).le le_self_add)
        exact iff_of_false no (fun h=>a0.ne' h.1)
  | stop r =>
    cases v with
    | inner b=>exact False.elim uv
    | stop s=>
      have lt:atBase L (.stop r)<atBase L (.stop s):=(before_iff B hu hv).mpr uv
      exact iff_of_false (fun T=>no_finite_tail_source B lt (rowsN_mono B.hR le_rfl j1 jn T)) id

theorem compare (B:Base R n L) (D:Base R n K)
    (reach:R 1 (L*ω) (L*ω+L+(d:O))) (reach':R 1 (K*ω) (K*ω+K+(d:O)))
    {u v:TailSite} (ul:fits L d u) (vl:fits L d v) (uk:fits K d u) (vk:fits K d v)
    (lt:atBase L u<atBase L v) :
    atBase K u<atBase K v∧∀ j,1≤j→j≤n→(R j (atBase K u) (atBase K v)↔R j (atBase L u) (atBase L v)) := by
  have bef:Before u v:=(before_iff B ul vl).mp lt
  exact ⟨(before_iff D uk vk).mpr bef,fun j j1 jn=>
    (edge_iff D reach' uk vk bef j1 jn).trans (edge_iff B reach ul vl bef j1 jn).symm⟩

#print axioms no_finite_tail_source
#print axioms site_of_point
#print axioms compare
end TailSite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof

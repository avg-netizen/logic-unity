import LogicUnity.CrossRepo.DotWalls3EpsilonRoofForkGlobal
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}

inductive ForkCoord where
  | first (a:O)
  | second (a:O)
  | after (a:O)
namespace ForkCoord
def offset:ForkCoord→O | .first a | .second a | .after a=>a
def fits (L s:O):ForkCoord→Prop
  | .first a | .second a=>a < L
  | .after a=>a≤s
noncomputable def root (L:O):O:=(L*ω+L)*ω
noncomputable def atBase (L:O):ForkCoord→O
  | .first a=>root L+a
  | .second a=>root L+L+a
  | .after a=>root L+L+L+a
def Before : ForkCoord→ForkCoord→Prop
  | .first a,.first b | .second a,.second b | .after a,.after b=>a < b
  | .first _,.second _ | .first _,.after _ | .second _,.after _=>True
  | _,_=>False
noncomputable def Edge (R:Rows) (j:ℕ):ForkCoord→ForkCoord→Prop
  | .first a,.first b=>if a=0 then j=1 else R j a b
  | .first a,.second b | .first a,.after b=>a=0∧(j=1∨(j=2∧b=0))
  | .second a,.second b | .after a,.after b=>R j a b
  | _,_=>False

variable {R:Rows} {n:ℕ} {L K s H H':O}
theorem offset_lt (sl:s < L) {u:ForkCoord} (h:fits L s u):offset u < L:=by
  cases u with
  | first=>exact h
  | second=>exact h
  | after=>exact h.trans_lt sl
theorem fit_transfer {u:ForkCoord} (h:fits L s u) (off:offset u < K):fits K s u:=by cases u <;> first | exact off | exact h
theorem lower {u:ForkCoord}:root L≤atBase L u:=by
  cases u with
  | first=>exact le_self_add
  | second=>exact le_self_add.trans le_self_add
  | after=>exact le_self_add.trans (le_self_add.trans le_self_add)
theorem upper {u:ForkCoord} (h:fits L s u):atBase L u≤root L+L+L+s:=by
  cases u with
  | first a=>exact ((add_lt_add_iff_left (root L)).2 h).le.trans (le_self_add.trans le_self_add)
  | second a=>exact ((add_lt_add_iff_left (root L+L)).2 h).le.trans le_self_add
  | after a=>exact (add_le_add_iff_left _).2 h
theorem before_iff {u v:ForkCoord} (hu:fits L s u) (hv:fits L s v):
    atBase L u < atBase L v ↔ Before u v := by
  cases u <;> cases v
  · exact add_lt_add_iff_left _
  · exact iff_of_true (((add_lt_add_iff_left (root L)).2 hu).trans_le le_self_add) trivial
  · exact iff_of_true (((add_lt_add_iff_left (root L)).2 hu).trans_le (le_self_add.trans le_self_add)) trivial
  · exact iff_of_false (((add_lt_add_iff_left (root L)).2 hv).trans_le le_self_add).not_gt (by simp [Before])
  · exact add_lt_add_iff_left _
  · exact iff_of_true (((add_lt_add_iff_left (root L+L)).2 hu).trans_le le_self_add) trivial
  · exact iff_of_false (((add_lt_add_iff_left (root L)).2 hv).trans_le (le_self_add.trans le_self_add)).not_gt (by simp [Before])
  · exact iff_of_false (((add_lt_add_iff_left (root L+L)).2 hv).trans_le le_self_add).not_gt (by simp [Before])
  · exact add_lt_add_iff_left _
theorem site_of_point {x:O} (lo:root L≤x) (hi:x≤root L+L+L+s):
    ∃ u:ForkCoord,fits L s u∧atBase L u=x:=by
  rcases lt_or_ge x (root L+L) with low|high
  · obtain ⟨a,rfl⟩:=exists_add_of_le lo
    exact ⟨.first a,(add_lt_add_iff_left _).1 low,rfl⟩
  rcases lt_or_ge x (root L+L+L) with low|high'
  · obtain ⟨a,rfl⟩:=exists_add_of_le high
    exact ⟨.second a,(add_lt_add_iff_left _).1 low,rfl⟩
  · obtain ⟨a,rfl⟩:=exists_add_of_le high'
    exact ⟨.after a,(add_le_add_iff_left _).1 hi,rfl⟩

theorem edge_iff (B:LongBase R n L H) (reach:R 1 (root L) (root L+L+L+s))
    {u v:ForkCoord} (hu:fits L s u) (hv:fits L s v) (uv:Before u v)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (atBase L u) (atBase L v) ↔ Edge R j u v := by
  classical
  let Q:=root L
  have sourceReach:∀ t,Q≤t→t≤Q+L+L+s→R 1 Q t:=fun t tq th=>
    (rowsN_laws1 B.base.hR B.base.n1).between reach tq th
  have firstCap:∀ j,1≤j→j≤n→(R j Q (Q+L)↔j=1∨j=2):=by
    intro j j1 jn
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true (B.Q_block_reach L le_rfl) (by simp)
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · exact iff_of_true B.Q_rowTwo (by simp)
    · exact iff_of_false (B.Q_no3 (by omega) jn (lt_add_of_pos_right _ B.base.pos)) (by omega)
  have secondCap:∀ j,1≤j→j≤n→(R j Q (Q+L+L)↔j=1∨j=2):=by
    intro j j1 jn
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true (B.Q_after_reach L le_rfl) (by simp)
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · exact iff_of_true B.Q_second_rowTwo (by simp)
    · exact iff_of_false (B.Q_no3 (by omega) jn ((lt_add_of_pos_right _ B.base.pos).trans (lt_add_of_pos_right _ B.base.pos))) (by omega)
  cases u with
  | first a =>
    cases v with
    | first b =>
      change a < b at uv
      change b < L at hv
      rcases eq_zero_or_pos a with rfl|ap
      · simp only [atBase,add_zero,Edge,if_true]
        rcases j1.eq_or_lt with rfl|jr
        · exact iff_of_true (B.Q_block_reach b hv.le) rfl
        · exact iff_of_false (fun T=>no_short_second B b uv hv (rowsN_mono B.base.hR (by decide) (by omega) jn T)) (by omega)
      · simp only [atBase,Edge,if_neg ap.ne']
        exact shift_second B ap uv.le hv.le j1 jn
    | second b =>
      change a < L at hu
      change b < L at hv
      rcases eq_zero_or_pos a with rfl|ap
      · simp only [atBase,add_zero,Edge,true_and]
        rcases eq_zero_or_pos b with rfl|bp
        · simpa using firstCap j j1 jn
        · rcases j1.eq_or_lt with rfl|jr
          · exact iff_of_true (B.Q_after_reach b hv.le) (by simp)
          · exact iff_of_false (fun T=>no_short_after_second B b bp hv (rowsN_mono B.base.hR (by decide) (by omega) jn T)) (by simp [bp.ne',show j≠1 by omega])
      · exact iff_of_false (fun T=>no_second_inner_to_cap B ap hu le_rfl B.base.n1
          ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl j1 jn T) ((add_lt_add_iff_left _).2 hu).le le_self_add))
          (fun h=>ap.ne' h.1)
    | after b =>
      change a < L at hu
      change b≤s at hv
      rcases eq_zero_or_pos a with rfl|ap
      · simp only [atBase,add_zero,Edge,true_and]
        rcases eq_zero_or_pos b with rfl|bp
        · simpa using secondCap j j1 jn
        · rcases j1.eq_or_lt with rfl|jr
          · exact iff_of_true (sourceReach _ (le_self_add.trans (le_self_add.trans le_self_add)) ((add_le_add_iff_left _).2 hv)) (by simp)
          · exact iff_of_false (fun T=>no_third_target_Q B (lt_add_of_pos_right _ bp) (rowsN_mono B.base.hR (by decide) (by omega) jn T)) (by simp [bp.ne',show j≠1 by omega])
      · exact iff_of_false (fun T=>no_second_inner_to_cap B ap hu le_rfl B.base.n1
          ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl j1 jn T) ((add_lt_add_iff_left _).2 hu).le (le_self_add.trans le_self_add)))
          (fun h=>ap.ne' h.1)
  | second a =>
    cases v with
    | first b=>exact False.elim uv
    | second b=>exact shift_after_second B uv.le hv.le j1 jn
    | after b=>
      exact iff_of_false (fun T=> B.base.m a hu ((shift_after_second B hu.le le_rfl le_rfl B.base.n1).1
        ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl j1 jn T)
          ((add_lt_add_iff_left _).2 hu).le le_self_add))) id
  | after a =>
    cases v with
    | first b=>exact False.elim uv
    | second b=>exact False.elim uv
    | after b=>exact global_postfork_shift B uv.le j1 jn

theorem compare (B:LongBase R n L H) (D:LongBase R n K H')
    (r:R 1 (root L) (root L+L+L+s)) (r':R 1 (root K) (root K+K+K+s))
    {u v:ForkCoord} (ul:fits L s u) (vl:fits L s v) (uk:fits K s u) (vk:fits K s v)
    (lt:atBase L u < atBase L v):
    atBase K u < atBase K v∧∀ j,1≤j→j≤n→(R j (atBase K u) (atBase K v)↔R j (atBase L u) (atBase L v)) := by
  have bef:Before u v:=(before_iff ul vl).mp lt
  exact ⟨(before_iff uk vk).mpr bef,fun j j1 jn=>
    (edge_iff D r' uk vk bef j1 jn).trans (edge_iff B r ul vl bef j1 jn).symm⟩
#print axioms compare
end ForkCoord
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof

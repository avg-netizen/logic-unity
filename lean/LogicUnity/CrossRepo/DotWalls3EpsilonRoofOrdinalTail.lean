import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostcapShift
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source Walls3LocalizedIsoReflection
open scoped Ordinal

inductive TailCoord where
  | inner (a:O)
  | after (r:O)
namespace TailCoord
def fits (L s:O):TailCoord→Prop
  | .inner a=>a<L
  | .after r=>r≤s
noncomputable def atBase (L:O):TailCoord→O
  | .inner a=>L*ω+a
  | .after r=>L*ω+L+r
def offset:TailCoord→O
  | .inner a=>a
  | .after r=>r
def Before : TailCoord→TailCoord→Prop
  | .inner a,.inner b=>a<b
  | .inner _,.after _=>True
  | .after r,.after s=>r<s
  | .after _,.inner _=>False
noncomputable def Edge (R:Rows) (j:ℕ):TailCoord→TailCoord→Prop
  | .inner a,.inner b=>if a=0 then j=1 else R j a b
  | .inner a,.after r=>a=0∧(j=1∨(j=2∧r=0))
  | .after a,.after b=>R j a b
  | _,_=>False

variable {R:Rows} {n:ℕ} {L K s:O}

theorem offset_lt (sl:s<L) {u:TailCoord} (h:fits L s u):offset u<L:=by
  cases u with
  | inner=>exact h
  | after=>exact h.trans_lt sl
theorem fit_transfer {u:TailCoord} (h:fits L s u) (off:offset u<K):fits K s u:=by
  cases u <;> first | exact off | exact h
theorem lower {u:TailCoord}:L*ω≤atBase L u:=by
  cases u with
  | inner => exact le_self_add
  | after => exact le_self_add.trans le_self_add
theorem upper {u:TailCoord} (h:fits L s u):atBase L u≤L*ω+L+s:=by
  cases u with
  | inner a => exact ((add_lt_add_iff_left (L*ω)).2 h).le.trans le_self_add
  | after r => exact (add_le_add_iff_left _).2 h
theorem before_iff {u v:TailCoord} (hu:fits L s u) (hv:fits L s v):
    atBase L u<atBase L v ↔ Before u v := by
  cases u with
  | inner a =>
    cases v with
    | inner b=>exact add_lt_add_iff_left _
    | after r=>exact iff_of_true (((add_lt_add_iff_left (L*ω)).2 hu).trans_le le_self_add) trivial
  | after r =>
    cases v with
    | inner b=>exact iff_of_false (((add_lt_add_iff_left (L*ω)).2 hv).trans_le le_self_add).not_gt (by simp [Before])
    | after s=>exact add_lt_add_iff_left _

theorem site_of_point {x:O} (lo:L*ω≤x) (hi:x≤L*ω+L+s) :
    ∃ u:TailCoord,fits L s u∧atBase L u=x := by
  rcases lt_or_ge x (L*ω+L) with low|high
  · obtain ⟨a,rfl⟩:=exists_add_of_le lo
    exact ⟨.inner a,(add_lt_add_iff_left _).1 low,rfl⟩
  · obtain ⟨a,rfl⟩:=exists_add_of_le high
    exact ⟨.after a,(add_le_add_iff_left _).1 hi,rfl⟩

theorem edge_iff (B:Base R n L) (sL:s<L) (reach:R 1 (L*ω) (L*ω+L+s))
    {u v:TailCoord} (hu:fits L s u) (hv:fits L s v) (uv:Before u v)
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
    | after r =>
      change a<L at hu
      change r≤s at hv
      rcases eq_zero_or_pos a with rfl|a0
      · simp only [atBase,add_zero,Edge,true_and]
        rcases eq_zero_or_pos r with rfl|rp
        · simpa using Base.root_top_type B B.pos le_rfl j1 jn
        · rcases j1.eq_or_lt with rfl|jr
          · have go:R 1 (L*ω) (L*ω+L+r):=(rowsN_laws1 B.hR B.n1).between reach (le_self_add.trans le_self_add) ((add_le_add_iff_left _).2 hv)
            exact iff_of_true go (by simp)
          · exact iff_of_false (fun T=>no_rowTwo_past_cap B r rp (hv.trans_lt sL)
                (rowsN_mono B.hR (by decide) (by omega) jn T)) (by simp [show j≠1 by omega,rp.ne'])
      · have no:¬R j (L*ω+a) (L*ω+L+r):=fun T=>
          Base.after_root_cap_type B a0 hu le_rfl B.n1
            ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl j1 jn T)
              ((add_lt_add_iff_left _).2 hu).le le_self_add)
        exact iff_of_false no (fun h=>a0.ne' h.1)
  | after r =>
    cases v with
    | inner b=>exact False.elim uv
    | after t=>
      exact postcap_shift B uv.le (hv.trans sL.le) j1 jn

theorem compare (B:Base R n L) (D:Base R n K) (sL:s<L) (sK:s<K)
    (reach:R 1 (L*ω) (L*ω+L+s)) (reach':R 1 (K*ω) (K*ω+K+s))
    {u v:TailCoord} (ul:fits L s u) (vl:fits L s v) (uk:fits K s u) (vk:fits K s v)
    (lt:atBase L u<atBase L v) :
    atBase K u<atBase K v∧∀ j,1≤j→j≤n→(R j (atBase K u) (atBase K v)↔R j (atBase L u) (atBase L v)) := by
  have bef:Before u v:=(before_iff ul vl).mp lt
  exact ⟨(before_iff uk vk).mpr bef,fun j j1 jn=>
    (edge_iff D sK reach' uk vk bef j1 jn).trans (edge_iff B sL reach ul vl bef j1 jn).symm⟩

#print axioms compare
end TailCoord
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof

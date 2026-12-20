import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapDivisibility
import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakNormalize

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapWord
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 3300000

abbrev Tag := O×Finset O

def wordValue : List Tag→O
  | [] => 0
  | u::w => (ω:O)^u.1+wordValue w

def descendingWord (w : List Tag) : Prop := w.Pairwise (fun u v=>v.1≤u.1)

def rankWord (R : Rows) (w : List Tag) : Prop :=
  ∀ t∈w,SeedRank R t.2 (lhVal t.1)

theorem word_value_nonzero {w : List Tag} (W : w≠[]) : 0<wordValue w := by
  cases w with
  | nil => exact (W rfl).elim
  | cons u w => exact (opow_pos u.1 omega0_pos).trans_le le_self_add

theorem tag_pow_le_word_value {u : Tag} {w : List Tag} (U : u∈w) :
    (ω:O)^u.1≤wordValue w := by
  induction w with
  | nil => cases U
  | cons t w IH =>
    rcases List.mem_cons.1 U with rfl|U
    · exact le_self_add
    · exact (IH U).trans le_add_self

theorem word_at_least_omega {u : Tag} {w : List Tag} (P : 0<u.1) : ω≤wordValue (u::w) :=
  (opow_one (ω:O)).symm.trans_le
    (((isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 P)).trans le_self_add)

def lastRank : List Tag→O
  | [] => 0
  | [t] => t.1
  | _::t::w => lastRank (t::w)

def WordRead (R : Rows) (x : O) : List Tag→O→O→Prop
  | [],s,e => s≤e
  | u::w,s,e =>
    ∃ p t,s<p ∧ p≤t ∧ t≤e ∧ R 2 x p ∧ R 1 p t ∧
      (∃ f : O→O,SeedMap R u.2 f ∧ ∀ y∈u.2,p<f y ∧ f y≤t) ∧
      WordRead R x w t e

theorem word_read_start_le {R : Rows} {x s e : O} {w : List Tag}
    (H : WordRead R x w s e) : s≤e := by
  cases w with
  | nil => exact H
  | cons u w =>
    obtain ⟨p,t,S,P,T,_,_,_,_⟩ := H
    exact S.le.trans (P.trans T)

theorem word_read_support {R : Rows} {x s e : O} {w : List Tag}
    (XS : x≤s) (H : WordRead R x w s e) :
    ∃ Y : Finset O,x∈Y ∧ s∈Y ∧ e∈Y ∧ (∀ y∈Y,x≤y ∧ y≤e) ∧
      ∀ f : O→O,IsCovering R Y f→WordRead R (f x) w (f s) (f e) := by
  classical
  induction w generalizing s with
  | nil =>
    let Y : Finset O := {x,s,e}
    have X : x∈Y := by simp [Y]
    have S : s∈Y := by simp [Y]
    have E : e∈Y := by simp [Y]
    have H : s≤e := H
    refine ⟨Y,X,S,E,?_,?_⟩
    · intro p P
      simp only [Y,Finset.mem_insert,Finset.mem_singleton] at P
      rcases P with rfl|rfl|rfl
      · exact ⟨le_rfl,XS.trans H⟩
      · exact ⟨XS,H⟩
      · exact ⟨XS.trans H,le_rfl⟩
    · intro f C
      change f s≤f e
      rcases H.lt_or_eq with H|rfl
      · exact (C.1 s S e E H).le
      · exact le_rfl
  | cons u w IH =>
    obtain ⟨p,t,SP,PT,TE,RP,RT,⟨g,G,B⟩,U⟩ := H
    obtain ⟨D,DX,DT,DE,Bounds,M⟩ := IH (XS.trans (SP.le.trans PT)) U
    let Y := insert s (insert p (D ∪ u.2.image g))
    have incl {z : O} (Z : z∈D) : z∈Y :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ Z))
    have gY (y) (Y0 : y∈u.2) : g y∈Y := Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ Y0)))
    have SY : s∈Y := Finset.mem_insert_self _ _
    have PY : p∈Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have TY := incl DT
    have XY := incl DX
    have EY := incl DE
    refine ⟨Y,XY,SY,EY,?_,?_⟩
    · intro q Q
      simp only [Y,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at Q
      rcases Q with rfl|rfl|Q|⟨y,U,rfl⟩
      · exact ⟨XS,SP.le.trans (PT.trans TE)⟩
      · exact ⟨XS.trans SP.le,PT.trans TE⟩
      · exact Bounds _ Q
      · exact ⟨(XS.trans SP.le).trans (B y U).1.le,(B y U).2.trans TE⟩
    · intro f C
      have mono {u v : O} (U : u∈Y) (V : v∈Y) (L : u≤v) : f u≤f v := by
        rcases L.lt_or_eq with J|rfl
        · exact (C.1 _ U _ V J).le
        · exact le_rfl
      refine ⟨f p,f t,C.1 _ SY _ PY SP,mono PY TY PT,mono TY EY TE,C.2.2 _ XY _ PY RP,
        C.2.1 _ PY _ TY RT,⟨f∘g,⟨?_,?_,?_⟩,?_⟩,
        M f ⟨(fun p P q Q=>C.1 p (incl P) q (incl Q)),
          (fun p P q Q=>C.2.1 p (incl P) q (incl Q)),
          (fun p P q Q=>C.2.2 p (incl P) q (incl Q))⟩⟩
      · intro p P q Q J
        exact C.1 _ (gY p P) _ (gY q Q) (G.1 p P q Q J)
      · intro p P q Q J R
        exact C.2.1 _ (gY p P) _ (gY q Q) (G.2.1 p P q Q J R)
      · intro p P q Q J R
        exact C.2.2 _ (gY p P) _ (gY q Q) (G.2.2 p P q Q J R)
      · intro p P
        exact ⟨C.1 _ PY _ (gY p P) (B p P).1,mono (gY p P) TY (B p P).2⟩

def WordPacket (R : Rows) (w : List Tag) (Z : Finset O) (x t : O) : Prop :=
  ∃ y z s d, BeyondCyclePat R x y z s d ∧ WordRead R x w d t ∧ R 1 x t ∧
    ∃ g : O→O,SeedMap R Z g ∧ ∀ u∈Z,x<g u ∧ g u≤t

theorem reflect_word_packet {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} {w : List Tag} {Z : Finset O}
    (H : R 1 a L) (T : t<L) (J : ∃ x,0<x ∧ WordPacket R w Z x t) :
    ∃ e<a,∃ x,0<x ∧ WordPacket R w Z x e := by
  obtain ⟨x,X,y,z,s,d,F,W,RT,g,G,Q⟩ := J
  have xd := F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))
  obtain ⟨U,UX,UD,UT,UB,M⟩ := word_read_support xd.le W
  let D : Finset O := {0,y,z,s}
  let S := (D ∪ U) ∪ Z.image g
  have incl {p : O} (P : p∈U) : p∈S := Finset.mem_union_left _ (Finset.mem_union_right _ P)
  have inclD {p : O} (P : p∈D) : p∈S := Finset.mem_union_left _ (Finset.mem_union_left _ P)
  have mem0 : (0:O)∈S := inclD (by simp [D])
  have memx := incl UX
  have memy : y∈S := inclD (by simp [D])
  have memz : z∈S := inclD (by simp [D])
  have mems : s∈S := inclD (by simp [D])
  have memd := incl UD
  have memt := incl UT
  have gS (u) (U : u∈Z) : g u∈S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ U)
  have SL (u : O) (U0 : u∈S) : u<L := by
    simp only [S,Finset.mem_union,Finset.mem_image] at U0
    rcases U0 with (U0|U0)|⟨u,U0,rfl⟩
    · simp only [D,Finset.mem_insert,Finset.mem_singleton] at U0
      have D0 := ((UB _ UD).2).trans_lt T
      have S1 := F.2.2.2.1.trans D0
      have Z1 := F.2.2.1.trans S1
      have Y1 := F.2.1.trans Z1
      rcases U0 with rfl|rfl|rfl|rfl
      · exact X.trans (F.1.trans Y1)
      · exact Y1
      · exact Z1
      · exact S1
    · exact (UB _ U0).2.trans_lt T
    · exact (Q _ U0).2.trans_lt T
  obtain ⟨h,C,HA,HL⟩ := covering_lt_of_rowOne hR H SL
  have h0 := (HL _ mem0).antisymm zero_le
  have hx : 0<h x := by simpa only [h0] using C.1 _ mem0 _ memx X
  have N {u v : O} (U : u∈S) (V : v∈S) (L : u≤v) : h u≤h v := by
    rcases L.lt_or_eq with J|rfl
    · exact (C.1 _ U _ V J).le
    · exact le_rfl
  refine ⟨h t,HA _ memt,h x,hx,h y,h z,h s,h d,?_,
    M h ⟨(fun p P q Q=>C.1 p (incl P) q (incl Q)),
      (fun p P q Q=>C.2.1 p (incl P) q (incl Q)),
      (fun p P q Q=>C.2.2 p (incl P) q (incl Q))⟩,
    C.2.1 _ memx _ memt RT,h∘g,⟨?_,?_,?_⟩,?_⟩
  · exact ⟨C.1 _ memx _ memy F.1,C.1 _ memy _ memz F.2.1,C.1 _ memz _ mems F.2.2.1,
      C.1 _ mems _ memd F.2.2.2.1,C.2.2 _ memx _ memy F.2.2.2.2.1,
      C.2.2 _ memx _ memz F.2.2.2.2.2.1,C.2.2 _ memx _ memd F.2.2.2.2.2.2.1,
      C.2.1 _ memy _ mems F.2.2.2.2.2.2.2⟩
  · intro u U v V L
    exact C.1 _ (gS u U) _ (gS v V) (G.1 u U v V L)
  · intro u U v V L R
    exact C.2.1 _ (gS u U) _ (gS v V) (G.2.1 u U v V L R)
  · intro u U v V L R
    exact C.2.2 _ (gS u U) _ (gS v V) (G.2.2 u U v V L R)
  · intro u U
    exact ⟨C.1 _ memx _ (gS u U) (Q u U).1,N (gS u U) memt (Q u U).2⟩

#print axioms word_read_support
#print axioms reflect_word_packet
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapWord

import LogicUnity.CrossRepo.SubtleFourClique
import LogicUnity.CrossRepo.SubtleSplitClub
import LogicUnity.CrossRepo.ReflectionTernaryMarkedLadder

/-! Unary positive diagrams for the G35(a) clique problem. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Unary

open Cardinal Set LogicUnity.CrossRepo.SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A finite ordered diagram with a distinguished variable, parameter slots
and a set of positive triple requirements. -/
abbrev Code := Σ n : ℕ, Fin n × (Fin n → Bool) × (Fin n × Fin n × Fin n → Bool)

def Holds (r : Code) (p : List Ω) (x : Ω) : Prop :=
  ∃ v : Fin r.1 → Ω, StrictMono v ∧ v r.2.1 = x ∧
    (∀ i, r.2.2.1 i = true → p[i.val]? = some (v i)) ∧
    ∀ i j k, r.2.2.2 (i,j,k) = true → T (v i) (v j) (v k)

/-- Inclusion of positive types over the strict initial segment. -/
def Covers (a b : Ω) : Prop :=
  ∀ r p, (∀ x ∈ p, x < a) → Holds r p b → Holds r p a

theorem holds_map {r : Code} {p : List Ω} {b a : Ω} {v : Fin r.1 → Ω}
    (small : ∀ x ∈ p, x < a) (mono : StrictMono v) (hit : v r.2.1 = b)
    (pars : ∀ i, r.2.2.1 i = true → p[i.val]? = some (v i))
    (facts : ∀ i j k, r.2.2.2 (i,j,k) = true → T (v i) (v j) (v k))
    {h : Ω → Ω} (inc : ∀ i j, v i < v j → h (v i) < h (v j))
    (fix : ∀ i, v i < a → h (v i) = v i) (pin : h b = a)
    (keep : ∀ i j k, T (v i) (v j) (v k) → T (h (v i)) (h (v j)) (h (v k))) :
    Holds r p a := by
  refine ⟨h ∘ v, fun i j ij => inc i j (mono ij), by simp [hit,pin], ?_,
    fun i j k e => keep i j k (facts i j k e)⟩
  intro i hi
  have u := pars i hi
  simpa only [Function.comp_apply, fix i (small _ (List.mem_of_getElem? u))] using u

/-- A long pair transfers every finite positive diagram, with no bound on
its top, if the carrier has no maximum. -/
theorem covers_of_longPair [NoMaxOrder Ω] {a b : Ω} (h : LongPair a b) : Covers a b := by
  classical
  rintro r p small ⟨v,m,e,s,t⟩
  let F := Finset.univ.image v
  have mem (i) : v i ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have bm : b ∈ F := e ▸ mem r.2.1
  obtain ⟨c,lt⟩ := exists_gt (F.max' ⟨b,bm⟩)
  have low (x) (hx : x ∈ F) : x < c := (F.le_max' x hx).trans_lt lt
  obtain ⟨f,inc,fix,pin,_,keep⟩ := ((unfold_T ..).mp (h.2 c (low b bm))).2.2 F low
  exact holds_map small m e s t (h := f) (fun i j => inc _ (mem i) _ (mem j))
    (fun i => fix _ (mem i)) (pin bm)
    (fun i j k u => (keep _ (mem i) _ (mem j) _ (mem k) ⟨low _ (mem k),u⟩).2)

/-- At a sampling middle the reverse implication also holds. First move
the pin by type inclusion, then sample the whole image below the middle. -/
theorem longPair_of_covers {q a b : Ω} (qa : q < a) (ab : a < b)
    (samp : PortInitial b) (D : Covers a b) : LongPair a b := by
  classical
  refine ⟨ab,fun c bc => (unfold_T ..).mpr ⟨ab,bc,?_⟩⟩
  intro F _
  let G := insert b F
  have bm : b ∈ G := Finset.mem_insert_self _ _
  let e := G.orderIsoOfFin rfl
  let v (i : Fin G.card) := (e i).val
  let j (x : Ω) (hx : x ∈ G) := e.symm ⟨x,hx⟩
  have vj (x) (hx : x ∈ G) : v (j x hx) = x := congrArg Subtype.val (e.apply_symm_apply _)
  let r : Code := ⟨G.card,j b bm,fun i => decide (v i < a),
    fun t => decide (T (v t.1) (v t.2.1) (v t.2.2))⟩
  let p := List.ofFn (fun i => if v i < a then v i else q)
  have low : ∀ x ∈ p, x < a := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    split <;> assumption
  have ok : Holds r p b := by
    refine ⟨v,e.strictMono,vj b bm,?_,fun _ _ _ h => of_decide_eq_true h⟩
    intro i hi
    have lt : v i < a := of_decide_eq_true hi
    simp [p, lt]
    exact i.isLt
  obtain ⟨w,wm,wb,wp,wt⟩ := D r p low ok
  have fixed (x) (hx : x ∈ G) (xa : x < a) : w (j x hx) = x := by
    have h := wp (j x hx) (decide_eq_true (by rw [vj]; exact xa : v (j x hx) < a))
    have lt : (j x hx).val < G.card := (j x hx).isLt
    simpa [p, List.getElem?_eq_getElem, lt, vj, xa] using h.symm
  let H := Finset.univ.image w
  have mem (i) : w i ∈ H := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨g,bnd,fix,inc,keep,_⟩ := samp H (H.filter (· < b)) (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  let f := fun x => if hx : x ∈ G then g (w (j x hx)) else x
  have ig (x) (hx : x ∈ F) : x ∈ G := Finset.mem_insert_of_mem hx
  have eq (x) (hx : x ∈ G) : f x = g (w (j x hx)) := dif_pos hx
  have gf (i) (l : w i < b) := fix _ (Finset.mem_filter.mpr ⟨mem i,l⟩)
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    rw [eq x (ig x hx),eq y (ig y hy)]
    exact inc _ (mem _) _ (mem _) (wm (e.symm.strictMono xy))
  · intro x hx xa
    have h := fixed x (ig x hx) xa
    rw [eq x (ig x hx), gf _ (h.trans_lt (xa.trans ab)),h]
  · intro _
    change w (j b bm) = a at wb
    rw [eq b bm,gf _ (wb.trans_lt ab),wb]
  · intro x hx
    rw [eq x (ig x hx)]
    exact bnd _ (mem _)
  · intro x hx y hy z hz old
    rw [eq x (ig x hx),eq y (ig y hy),eq z (ig z hz)]
    refine ⟨(bnd _ (mem _)).trans bc,keep _ (mem _) _ (mem _) _ (mem _) (wt _ _ _ ?_)⟩
    apply decide_eq_true
    simpa only [vj] using old.2

/-- At least two variable positions strictly above the pin. -/
def Wide (r : Code) : Prop := ∃ j k : Fin r.1, r.2.1 < j ∧ j < k

variable {θ : Cardinal.{0}}

abbrev Rich (x : RegPoint θ) : Prop := ProfileInitial MarkProfile x

/-- One free point above the pin can always be lowered to its successor.
The two-successor reflection then handles it. -/
theorem short_transfer (unc : ℵ₀ < θ) {a b : RegPoint θ}
    (ha : Rich a) (hb : Rich b) (gap : regSucc unc a < b)
    {r : Code} {p : List (RegPoint θ)} (small : ∀ x ∈ p, x < a)
    (short : ¬ Wide r) (H : Holds r p b) : Holds r p a := by
  classical
  obtain ⟨v,m,e,s,t⟩ := H
  let u := regSucc unc b
  let c := regSucc unc u
  have bu : b < u := point_lt_succ unc _
  have uc : u < c := point_lt_succ unc _
  have ab := (point_lt_succ unc a).trans gap
  have edge : T a b c := two_successor_mark ha hb (point_lt_succ unc a) gap bu uc
    (fun _ => le_of_lt_point_succ) (fun _ => le_of_lt_point_succ) (fun _ => le_of_lt_point_succ)
  have left (i j) (lt : v i < v j) : v i ≤ b := by
    by_contra! bi
    exact short ⟨i,j,m.lt_iff_lt.mp (e.trans_lt bi),m.lt_iff_lt.mp lt⟩
  let g := fun x => min x u
  let F := Finset.univ.image (g ∘ v)
  have mem (i) : g (v i) ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have gb : g b = b := min_eq_left bu.le
  have bm : b ∈ F := by simpa only [e,gb] using mem r.2.1
  have low (x) (hx : x ∈ F) : x < c := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (min_le_right _ _).trans_lt uc
  obtain ⟨f,inc,fix,pin,_,keep⟩ := ((unfold_T ..).mp edge).2.2 F low
  refine holds_map small m e s t (h := f ∘ g) ?_ ?_ (by simp [gb,pin bm]) ?_
  · intro i j ij
    apply inc _ (mem i) _ (mem j)
    exact lt_min ((min_le_left _ _).trans_lt ij)
      ((min_le_left _ _).trans_lt ((left i j ij).trans_lt bu))
  · intro i ia
    have gi : g (v i) = v i := min_eq_left (ia.trans (ab.trans bu)).le
    exact (fix _ (mem i) (gi.trans_lt ia)).trans gi
  · intro i j k h
    have ij := ((unfold_T ..).mp h).1
    have jk := ((unfold_T ..).mp h).2.1
    have uT : T (g (v i)) (g (v j)) (g (v k)) := by
      simp only [g, min_eq_left ((left i j ij).trans bu.le), min_eq_left ((left j k jk).trans bu.le)]
      rcases le_or_gt (v k) u with l | l
      · rwa [min_eq_left l]
      · rw [min_eq_right l.le]
        exact top_down h ((left j k jk).trans_lt bu) l
    exact (keep _ (mem i) _ (mem j) _ (mem k) ⟨low _ (mem k),uT⟩).2

theorem rich_club (reg : θ.IsRegular) (unc : ℵ₀ < θ) : IsClub {x : RegPoint θ | Rich x} := by
  classical
  constructor
  · intro d hd ne _ a lub F K sub small
    have bound : ∃ b ∈ d, ∀ x ∈ K, x < b := by
      rcases K.eq_empty_or_nonempty with rfl | h
      · obtain ⟨b,hb⟩ := ne
        exact ⟨b,hb,by simp⟩
      obtain ⟨b,hb,lt⟩ := (lt_isLUB_iff lub).mp (small _ (K.max'_mem h))
      exact ⟨b,hb,fun x hx => (K.le_max' x hx).trans_lt lt⟩
    obtain ⟨b,hb,h⟩ := bound
    obtain ⟨g,lo,rest⟩ := hd hb F K sub h
    exact ⟨g,fun x hx => (lo _ hx).trans_le (lub.1 hb),rest⟩
  · intro q
    have unc' : ℵ₀ < Cardinal.lift.{1} θ := by simpa using unc
    obtain ⟨a,qa,h⟩ := profileInitial_cofinal_of_cut (b := θ.ord) (q := q.val) MarkProfile
      reg.lift unc' (by rw [Cardinal.mk_Iio_ordinal,Cardinal.card_ord])
      (fun o oh => by rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_lt]; exact Cardinal.lt_ord.mp oh)
      q.prop
    exact ⟨a,h,qa.le⟩

open LogicUnity.CrossRepo.RnKunenCoiterationFodor (IsStationary)

/-- A single existential positive formula in one variable. -/
def locus (r : Code) (p : List Ω) : Set Ω := {x | Holds r p x}

def Chain (X : ℕ → Ω) : Prop :=
  StrictMono X ∧ ∀ i j, i < j → LongPair (X i) (X j)

theorem Chain.clique {X : ℕ → Ω} (h : Chain X) :
    ∀ i j k, i < j → j < k → T (X i) (X j) (X k) :=
  fun i j _ ij jk => (h.2 i j ij).2 _ (h.1 jk)

/-- If the stationary set cannot be split by a wide unary diagram,
one club suffices for simultaneous agreement over all earlier parameters. -/
theorem uniform_wide (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    {Z : Set (RegPoint θ)} (st : IsStationary Z)
    (D : ∀ r p, Wide r → locus r p ∈ clubOn reg unc Z ∨ (locus r p)ᶜ ∈ clubOn reg unc Z) :
    ∃ S ∈ clubOn reg unc Z, ∀ a ∈ S, ∀ b ∈ S, a < b →
      ∀ r p, Wide r → (∀ x ∈ p, x < a) → (Holds r p b ↔ Holds r p a) := by
  classical
  let M := clubNormal reg unc st
  haveI : Nonempty Code := ⟨⟨1,0,fun _ => false,fun _ => false⟩⟩
  obtain ⟨f,surj⟩ := exists_surjective_nat Code
  have chooseSet (r : Code) (p : List (RegPoint θ)) :
      ∃ B ∈ M.F, Wide r → ∀ a ∈ B, ∀ b ∈ B, Holds r p b ↔ Holds r p a := by
    by_cases w : Wide r
    · rcases D r p w with h|h
      · exact ⟨locus r p,h,fun _ _ ha _ hb => iff_of_true hb ha⟩
      · exact ⟨(locus r p)ᶜ,h,fun _ _ ha _ hb => iff_of_false hb ha⟩
    exact ⟨univ,Filter.univ_mem,fun h => (w h).elim⟩
  choose B big agree using chooseSet
  let L (p : List (RegPoint θ)) := ⋂ n, B (f n) p
  have hL (p) : L p ∈ M.F := M.countable _ fun n => big _ _
  refine ⟨_,M.diag_list L hL,?_⟩
  intro a ha b hb ab r p hr lo
  obtain ⟨n,rfl⟩ := surj r
  exact agree _ _ hr _ (Set.mem_iInter.mp (ha p lo) n) _
    (Set.mem_iInter.mp (hb p fun x hx => (lo x hx).trans ab) n)

/-- ZFC alternative. Either there is a chain of global pairs in Z or
one fixed positive diagram with at least two points above the variable
cuts Z into two stationary pieces. No nested filter quantifier is used
in the splitting formula. -/
theorem chain_or_split (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    {Z : Set (RegPoint θ)} (st : IsStationary Z) :
    (∃ X : ℕ → RegPoint θ, Chain X ∧ ∀ i, X i ∈ Z) ∨
      ∃ r p, Wide r ∧ IsStationary (Z ∩ locus r p) ∧ IsStationary (Z ∩ (locus r p)ᶜ) := by
  classical
  by_cases D : ∀ r p, Wide r → locus r p ∈ clubOn reg unc Z ∨ (locus r p)ᶜ ∈ clubOn reg unc Z
  · left
    let M := clubNormal reg unc st
    obtain ⟨S,hS,agree⟩ := uniform_wide reg unc st D
    have big : S ∩ (Z ∩ {x | Rich x}) ∈ M.F :=
      M.F.inter_mem hS ⟨_,rich_club reg unc,Set.Subset.rfl⟩
    obtain ⟨q,_⟩ := (show (Z ∩ {x | Rich x}).Nonempty from st _ (rich_club reg unc))
    let G := S ∩ (Z ∩ {x | Rich x})
    have nx : ∀ b : RegPoint θ, ∃ x ∈ G, regSucc unc b < x :=
      fun b => M.above big _
    let X : ℕ → RegPoint θ := fun k => Nat.rec (nx q).choose (fun _ b => (nx b).choose) k
    have good : ∀ i, X i ∈ G := by
      intro i
      cases i with
      | zero => exact (nx q).choose_spec.1
      | succ i => exact (nx (X i)).choose_spec.1
    have step (i) : regSucc unc (X i) < X (i+1) := (nx (X i)).choose_spec.2
    have m : StrictMono X := strictMono_nat_of_lt_succ fun i =>
      (point_lt_succ unc _).trans (step i)
    refine ⟨X,⟨m,?_⟩,fun i => (good i).2.1⟩
    intro i j ij
    have lo : q < X i := ((point_lt_succ unc _).trans (nx q).choose_spec.2).trans_le
      (m.monotone (Nat.zero_le i))
    refine longPair_of_covers lo (m ij) (ProfileInitial.port (good j).2.2) ?_
    intro r p small h
    by_cases w : Wide r
    · exact (agree _ (good i).1 _ (good j).1 (m ij) r p w small).mp h
    · exact short_transfer unc (good i).2.2 (good j).2.2
        ((step i).trans_le (m.monotone (Nat.succ_le_of_lt ij))) small w h
  · right
    push Not at D
    obtain ⟨r,p,w,h1,h2⟩ := D
    refine ⟨r,p,w,?_,stationary_of_notMem h1⟩
    simpa using stationary_of_notMem h2

theorem omega_one :
    (∃ X : ℕ → RegPoint (aleph 1), StrictMono X ∧
      ∀ i j k, i < j → j < k → T (X i) (X j) (X k)) ∨
    ∀ Z : Set (RegPoint (aleph 1)), IsStationary Z →
      ∃ r p, Wide r ∧ IsStationary (Z ∩ locus r p) ∧ IsStationary (Z ∩ (locus r p)ᶜ) := by
  refine or_iff_not_imp_left.mpr fun no Z st => ?_
  rcases chain_or_split reg1 unc1 st with ⟨X,h,_⟩ | cut
  · exact (no ⟨X,h.1,h.clique⟩).elim
  exact cut

#print axioms covers_of_longPair
#print axioms longPair_of_covers
#print axioms short_transfer
#print axioms uniform_wide
#print axioms chain_or_split
#print axioms omega_one
end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Unary

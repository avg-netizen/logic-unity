import LogicUnity.Lanes.AstraA8.HistoryMixedBand

/-! Clipped archives are composable and survive moving the boundary
through an actually paired suffix. This lets a native-rank test
change its framing without requiring a new whole predecessor archive. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {H K B P Q U : Pat} {L : ℕ→Prop} {f g : ℕ→ℕ} {b : ℕ}

theorem Ren.append_suffix (F : Ren H.length K.length L f) (B : Pat) :
    Ren (H++B).length (K++B.map (mapRow f)).length L f := by
  have grow := F.le
  have hl : (H++B).length=H.length+B.length := by simp
  have kl : (K++B.map (mapRow f)).length=K.length+B.length := by simp
  refine ⟨by rw [hl];have := F.baseLen;omega,by rw [hl,kl];omega,F.small,F.fix,
    fun x hx=>F.high _ (by omega),?_,F.lt⟩
  intro x hx
  rw [F.shift _ (by omega),hl,kl]
  omega

private theorem predecessor_keep {P Q : Pat} (h : P<+:Q) {x : ℕ} (pos : 0<x) (b : x≤P.length) :
    predecessor P x=predecessor Q x :=
  RawSpineCompletion.preceding_same (RawPersistentPrefix.prefix_take h le_rfl) pos b

theorem ClippedArchive.append_suffix (clip : ClippedArchive H K f b)
    (F : Ren H.length K.length L f) (v : Valid (H++B)) (on : OnRows L B)
    (band : L b) (mark : ∀ x≥b,L x) :
    ClippedArchive (H++B) (K++B.map (mapRow f)) f b := by
  intro x above bound
  by_cases old : x≤H.length
  · have hdr := predecessor_keep (List.prefix_append H B) (by omega : 0<x) old
    have fpos : 0<f x := by
      rw [←F.fix 0 (by omega)]
      exact F.lt (F.small _ (by omega)) (mark _ above.le) (by omega)
    have hdr' := predecessor_keep (List.prefix_append K (B.map (mapRow f))) fpos (F.low (mark _ above.le) old)
    rw [←hdr,←hdr']
    exact clip x above old
  have e := mapped_predecessor F (by omega : H.length<x) bound
  rw [e]
  refine ⟨fun _=>rfl,?_⟩
  intro low
  rcases low.eq_or_lt with eq|lt
  · rw [eq]
  exact (F.lt (predecessor_supported v on (by omega) bound) band lt).le

theorem ClippedArchive.restrict_prefix (clip : ClippedArchive H K f b)
    (p : P<+:H) (q : Q<+:K) (F : Ren P.length Q.length L f)
    (mark : ∀ x≥b,L x) :
    ClippedArchive P Q f b := by
  intro x above fit
  have fpos : 0<f x := by
    rw [←F.fix 0 (by omega)]
    exact F.lt (F.small _ (by omega)) (mark _ above.le) (by omega)
  rw [predecessor_keep p (by omega) fit,predecessor_keep q fpos (F.low (mark _ above.le) fit)]
  exact clip x above (fit.trans p.length_le)

/-- A context switch may change both the address map and the old tape.
The clipped frontier composes provided the second protection starts
at the image of the first band's cutoff. -/
theorem ClippedArchive.comp (one : ClippedArchive H K f b)
    (two : ClippedArchive K U g (f b)) (F : Ren H.length K.length L f)
    (mark : ∀ x≥b,L x) : ClippedArchive H U (g∘f) b := by
  intro x above fit
  have bound := F.low (mark _ above.le) fit
  have fx := F.lt (mark _ le_rfl) (mark _ above.le) above
  obtain ⟨active,stop⟩ := one x above fit
  obtain ⟨active',stop'⟩ := two (f x) fx bound
  constructor
  · intro source
    have aligned := active source
    have inside : f b<predecessor K (f x) := by rw [aligned];exact F.lt (mark _ le_rfl) (mark _ source.le) source
    exact (active' inside).trans (congrArg g aligned)
  exact fun outside=>stop' (stop outside)

theorem clipped_iff_frontier {S : ℕ→Bool} (F : Ren H.length K.length (fun x=>S x=true) f)
    (v : Valid H) (w : Valid K) (mark : ∀ x≥b,S x=true) :
    ClippedArchive H K f b ↔ ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c := by
  refine ⟨clipped_archive_frontier F v w mark,?_⟩
  intro paid x above bound
  have cb := (safeCut_iff F v w (mark x above.le) (mark b le_rfl) above bound).mpr (paid x above bound)
  have native : Wide.Path H b x (inserted H b x) := (path_iff v above bound le_rfl).mpr rfl
  have source := F.lt (mark _ le_rfl) (mark _ above.le) above
  have target : Wide.Path K (f b) (f x) ((inserted H b x).map f) :=
    (path_iff w source (F.low (mark _ above.le) bound) le_rfl).mpr cb.2
  generalize inserted H b x=T at native target
  cases T with
  | nil =>
    exact ⟨fun inside=>(inside.not_ge native).elim,fun _=>target⟩
  | cons y T =>
    exact ⟨fun _=>target.1.trans (congrArg f native.1.symm),
      fun low=>(native.2.1.not_ge (native.1 ▸ low)).elim⟩

theorem Ren.compose {S : ℕ→Prop}
    (F : Ren H.length K.length L f) (G : Ren K.length U.length S g)
    (cover : ∀ x,L x → S (f x)) : Ren H.length U.length L (g∘f) := by
  refine ⟨F.baseLen,F.le.trans G.le,F.small,?_,F.high,?_,?_⟩
  · intro x low
    simp only [Function.comp_apply,F.fix _ low,G.fix _ low]
  · intro x above
    have moved := F.shift x above
    have top : K.length<f x := by rw [moved]; have := F.le;omega
    change g (f x)=_
    rw [G.shift _ top,moved]
    have := F.le
    have := G.le
    omega
  intro x y mx my lt
  exact G.lt (cover _ mx) (cover _ my) (F.lt mx my lt)

theorem ClippedArchive.raise {c : ℕ} (clip : ClippedArchive H K f b)
    (F : Ren H.length K.length L f) (mark : ∀ x≥b,L x) (bc : b≤c) :
    ClippedArchive H K f c := by
  intro x high fit
  have p := clip x (bc.trans_lt high) fit
  refine ⟨fun live=>p.1 (bc.trans_lt live),?_⟩
  intro stop
  by_cases down : predecessor H x≤b
  · have ordered : f b≤f c := by
      rcases bc.eq_or_lt with rfl|l
      · rfl
      exact (F.lt (mark _ le_rfl) (mark _ bc) l).le
    exact (p.2 down).trans ordered
  rw [p.1 (by omega)]
  rcases stop.eq_or_lt with eq|lt
  · rw [eq]
  exact (F.lt (mark _ (by omega)) (mark _ bc) lt).le

theorem test_step_weaken {J Y X : Pat} (frame : K<+:J) (st : TestStep J Y X) :
    TestStep K Y X := by
  obtain ⟨D,rfl⟩ := frame
  rcases st with inner|⟨C,t,shape,pop⟩
  · obtain ⟨C,t,shape,raw,alt⟩ := inner
    apply Or.inl
    refine ⟨D++C,t,by simpa only [List.append_assoc] using shape,raw,?_⟩
    rcases alt with h|⟨h,m⟩|⟨p,a,c,h,rfl⟩
    · exact .inl (by simpa only [List.append_assoc] using h)
    · exact .inr (.inl ⟨by rw [List.length_append] at h;omega,m⟩)
    exact .inr (.inr ⟨p,a,c,by rw [List.length_append] at h;omega,rfl⟩)
  exact .inr ⟨D++C,t,by simpa only [List.append_assoc] using shape,by simpa only [List.append_assoc] using pop⟩

/-- The choice of working cut may change at each test. As long as
these are reframings above the same retained older tape, they are
all absorbed in the mixed band's single rank comparison. -/
def ReframedTest (K Y X : Pat) : Prop :=
  ∃ J, K<+:J ∧ TestStep J Y X

theorem reframed_test_eq : ReframedTest K=TestStep K := by
  funext Y X
  apply propext
  exact ⟨fun ⟨J,sub,go⟩=>test_step_weaken sub go,fun go=>⟨K,List.prefix_rfl,go⟩⟩

theorem mixed_reframing_accessible {S : ℕ→Bool}
    (F : Ren H.length K.length (fun x=>S x=true) f)
    (clip : ClippedArchive H K f b) (b3 : 3≤b) (bH : b≤H.length)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows (fun x=>S x=true) B) (mixed : MixedBand b B) (mark : ∀ x≥b,S x=true)
    (rank : Ranked (H++B)) : Acc (ReframedTest K) (K++B.map (mapRow f)) := by
  have vH : Valid H := v.prefix
    (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by change 2≤H.length;exact F.baseLen))
    (List.prefix_append ..)
  have wK : Valid K := w.prefix
    (List.prefix_of_prefix_length_le w.starts (List.prefix_append ..)
      (by change 2≤K.length;have := F.baseLen;have := F.le;omega)) (List.prefix_append ..)
  rw [reframed_test_eq]
  exact mixed_test_accessible F b3 bH v w source left right on mixed mark
    (clipped_archive_frontier F vH wK mark clip) rank

#print axioms Ren.compose
#print axioms ClippedArchive.raise
#print axioms reframed_test_eq
#print axioms mixed_reframing_accessible
#print axioms Ren.append_suffix
#print axioms ClippedArchive.append_suffix
#print axioms ClippedArchive.restrict_prefix
#print axioms ClippedArchive.comp
#print axioms clipped_iff_frontier
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedSignedIntrinsicCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.BoundaryCompletionCommonRelations

/-! Transport a finite boundary model along a vertex chart and a
signed alphabet chart. This identifies its completion tests even
when the ambient labels on the two sides are unrelated. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section

variable {L M U V : Type} {F : M → M → Prop}
variable (Y : Local F V) (b : L ≃ M) (s : L → Bool) (f : U ≃ V)

abbrev pulledBoundaryRelation (F : M → M → Prop) (b : L ≃ M) (a c : L) :=
  F (b a) (b c)

private theorem pulled_corner (a c : L) (rel : F (b a) (b c)) (σ τ : Bool) :
    Corners
      (fun x y : U => if σ then chartEdge Y (b a) (s a) (f x) (f y)
        else chartEdge Y (b a) (s a) (f y) (f x))
      (fun x y : U => if τ then chartEdge Y (b c) (s c) (f x) (f y)
        else chartEdge Y (b c) (s c) (f y) (f x)) := by
  have read (a : L) (σ : Bool) (x y : U) :
      (if σ then chartEdge Y (b a) (s a) (f x) (f y)
        else chartEdge Y (b a) (s a) (f y) (f x)) ↔
        step Y (if σ then s a else !(s a)) (b a) (f x) (f y) := by
    cases σ <;> cases s a <;> rfl
  intro x y z xy xz
  obtain ⟨w,first,second⟩ := signed_corners Y (if σ then s a else !(s a))
    (if τ then s c else !(s c)) (b a) (b c) rel ((read a σ x y).mp xy) ((read c τ x z).mp xz)
  obtain ⟨v,rfl⟩ := f.surjective w
  exact ⟨v,(read c τ y v).mpr first,(read a σ z v).mpr second⟩

def pulledBoundaryLocal : Local (pulledBoundaryRelation F b) U where
  edge a x y := chartEdge Y (b a) (s a) (f x) (f y)
  injective_edges a := by
    cases sg : s a
    · exact {
        next := fun p q=> f.injective ((Y.injective_edges (b a)).prev
          (by simpa [chartEdge,sg] using p) (by simpa [chartEdge,sg] using q))
        prev := fun p q=> f.injective ((Y.injective_edges (b a)).next
          (by simpa [chartEdge,sg] using p) (by simpa [chartEdge,sg] using q)) }
    · exact {
        next := fun p q=> f.injective ((Y.injective_edges (b a)).next
          (by simpa [chartEdge,sg] using p) (by simpa [chartEdge,sg] using q))
        prev := fun p q=> f.injective ((Y.injective_edges (b a)).prev
          (by simpa [chartEdge,sg] using p) (by simpa [chartEdge,sg] using q)) }
  corners a c rel := {
    pp := pulled_corner Y b s f a c rel true true
    np := pulled_corner Y b s f a c rel false true
    pn := pulled_corner Y b s f a c rel true false
    nn := pulled_corner Y b s f a c rel false false }

def pulledBoundaryArtinEquiv : Artin (pulledBoundaryRelation F b) ≃* Artin F :=
  signedArtinEquiv b s (fun _ _=>Iff.rfl)

def pulledBoundaryLoopHom (o : U) :
    loops (pulledBoundaryLocal Y b s f) o →* loops Y (f o) := by
  let X := pulledBoundaryLocal Y b s f
  let e := pulledBoundaryArtinEquiv (F:=F) b s
  exact (e.toMonoidHom.comp (loops X o).subtype).codRestrict _ (fun x=>
    signed_chart_reads_local_path X Y b s (fun _ _ h=>h) f (fun _ _ _=>id) x.property)

variable [Finite U] [Finite V]

theorem common_signed_boundary_completion_finite_quotient {E : L → L → Prop}
    (X : Local E U) (o : U) (P : FiniteIndexNormalSubgroup (loops X o))
    (Q : FiniteIndexNormalSubgroup (loops Y (f o)))
    (edges : ∀ a x y,X.edge a x y ↔ chartEdge Y (b a) (s a) (f x) (f y))
    (left : ∀ (d e : L × Bool) {x y z : U},
      step X d.2 d.1 x y → step X e.2 e.1 y z →
      ArtinWords.link (commonBoundaryRelation E (pulledBoundaryRelation F b)) d.1 e.1 →
      ArtinWords.link E d.1 e.1)
    (right : ∀ (d e : L × Bool) {x y z : U},
      step (pulledBoundaryLocal Y b s f) d.2 d.1 x y →
      step (pulledBoundaryLocal Y b s f) e.2 e.1 y z →
      ArtinWords.link (commonBoundaryRelation E (pulledBoundaryRelation F b)) d.1 e.1 →
      ArtinWords.link (pulledBoundaryRelation F b) d.1 e.1) :
    let F' := pulledBoundaryRelation F b
    let φ := toCommonBoundaryLeft (E:=E) (F:=F')
    let ψ := (toCommonBoundaryRight (E:=E) (F:=F')).comp
      (pulledBoundaryArtinEquiv (F:=F) b s).symm.toMonoidHom
    ∃ N : FiniteIndexNormalSubgroup (Artin (commonBoundaryRelation E F')),
      let π := QuotientGroup.mk' N.toSubgroup
      let A := (finiteLiftedHom X (π.comp φ)).ker
      let B := (finiteLiftedHom Y (π.comp ψ)).ker
      A.comap (loops X o).subtype≤P.toSubgroup ∧ B.comap (loops Y (f o)).subtype≤Q.toSubgroup ∧
        ∀ x y, φ x=ψ y → (x∈A ↔ y∈B) := by
  let F' := pulledBoundaryRelation F b
  let Z := pulledBoundaryLocal Y b s f
  let r := pulledBoundaryLoopHom Y b s f o
  let Q' := Q.comap r
  obtain ⟨N,p,q,match_⟩ := common_boundary_completion_finite_quotient X Z edges left right o P Q'
  let π := QuotientGroup.mk' N.toSubgroup
  let φ := toCommonBoundaryLeft (E:=E) (F:=F')
  let ψ' := toCommonBoundaryRight (E:=E) (F:=F')
  let e := pulledBoundaryArtinEquiv (F:=F) b s
  let ψ := ψ'.comp e.symm.toMonoidHom
  let B := (finiteLiftedHom Y (π.comp ψ)).ker
  let B' := (finiteLiftedHom Z (π.comp ψ')).ker
  have cancel : (π.comp ψ).comp e.toMonoidHom=π.comp ψ' := by
    apply MonoidHom.ext
    intro g
    exact congrArg (π.comp ψ') (e.symm_apply_apply g)
  have same : B.comap e.toMonoidHom=B' := by
    have read := finite_completion_kernel_signed_chart Z Y b s (fun _ _ h=>h) f
      (fun _ _ _=>Iff.rfl) (π.comp ψ)
    change B.comap e.toMonoidHom=(finiteLiftedHom Z ((π.comp ψ).comp e.toMonoidHom)).ker at read
    rw [cancel] at read
    exact read
  have edgeBack (a : M) (u v : V) (ed : Y.edge a u v) :
      chartEdge Z (b.symm a) (s (b.symm a)) (f.symm u) (f.symm v) := by
    cases sg : s (b.symm a) <;> simpa [Z,pulledBoundaryLocal,chartEdge,sg] using ed
  refine ⟨N,p,?_,?_⟩
  · intro y inside
    have step := signed_chart_reads_local_path Y Z b.symm (fun a=>s (b.symm a))
      (fun a c h=>by simpa only [F',pulledBoundaryRelation,b.apply_symm_apply] using h) f.symm edgeBack y.property
    rw [f.symm_apply_apply] at step
    let x : loops Z o := ⟨e.symm y.val,step⟩
    have eq : e x.val=y.val := e.apply_symm_apply _
    have hx : x.val∈B' := by
      rw [←same]
      change e x.val∈B
      rw [eq]
      exact inside
    have out : r x∈Q.toSubgroup := q hx
    have read : r x=y := Subtype.ext eq
    rwa [read] at out
  · intro x y eq
    have read := match_ x (e.symm y) eq
    change (x∈(finiteLiftedHom X (π.comp φ)).ker ↔ e.symm y∈B') at read
    rw [←same] at read
    change (x∈(finiteLiftedHom X (π.comp φ)).ker ↔ e (e.symm y)∈B) at read
    simpa only [e.apply_symm_apply] using read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.common_signed_boundary_completion_finite_quotient

import WellNestedWordProblem.MalnormalSpecialQuotients.SignedCompletionChart
import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedIntrinsicCompletionCovers

/-! A signed isomorphism of intrinsic boundary models
transports path readings and lets one finite return quotient
impose the prescribed depths on both sides. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L M U V : Type} {E : L → L → Prop} {F : M → M → Prop}
variable (X : Local E U) (Y : Local F V)
variable (b : L → M) (s : L → Bool) (comm : ∀ l k, E l k → F (b l) (b k))
variable (f : U → V)

theorem signed_chart_reads_local_path
    (edges : ∀ l x y, X.edge l x y → chartEdge Y (b l) (s l) (f x) (f y))
    {x y : U} {g : Artin E} (p : Path X x g y) :
    Path Y (f x) (signedArtinMap b s comm g) (f y) := by
  let ψ := signedArtinMap b s comm
  induction p with
  | nil => simpa only [map_one] using Path.nil (f _)
  | @plus x y g a _ e ih =>
    have step := edges a x y e
    have read : ψ (gen E a)=letter F (b a,s a) := signed_artin_map_gen ..
    rw [map_mul]
    change Path Y _ (ψ g*ψ (gen E a)) (f y)
    rw [read]
    cases hs : s a
    · change Path Y _ (ψ g*(gen F (b a))⁻¹) (f y)
      exact ih.minus (b a) (by simpa [chartEdge,hs] using step)
    · change Path Y _ (ψ g*gen F (b a)) (f y)
      exact ih.plus (b a) (by simpa [chartEdge,hs] using step)
  | @minus x y g a _ e ih =>
    have step := edges a y x e
    have read : ψ (gen E a)=letter F (b a,s a) := signed_artin_map_gen ..
    rw [map_mul,map_inv]
    change Path Y _ (ψ g*(ψ (gen E a))⁻¹) (f y)
    rw [read]
    cases hs : s a
    · change Path Y _ (ψ g*((gen F (b a))⁻¹)⁻¹) (f y)
      rw [inv_inv]
      exact ih.plus (b a) (by simpa [chartEdge,hs] using step)
    · change Path Y _ (ψ g*(gen F (b a))⁻¹) (f y)
      exact ih.minus (b a) (by simpa [chartEdge,hs] using step)

variable {b s comm f}
variable [Finite U] [Finite V]

theorem matched_signed_intrinsic_completion_quotient
    (b : L ≃ M) (s : L → Bool) (rel : ∀ l k, E l k ↔ F (b l) (b k)) (f : U ≃ V)
    (edges : ∀ l x y, X.edge l x y ↔ chartEdge Y (b l) (s l) (f x) (f y))
    (o : U) (P : FiniteIndexNormalSubgroup (loops X o))
    (Q : FiniteIndexNormalSubgroup (loops Y (f o))) :
    let e := signedArtinEquiv b s rel
    ∃ N : FiniteIndexNormalSubgroup (Artin E),
      let π := QuotientGroup.mk' N.toSubgroup
      let K := (finiteLiftedHom X π).ker
      let K' := (finiteLiftedHom Y (π.comp e.symm.toMonoidHom)).ker
      K'.comap e.toMonoidHom=K ∧ K.comap (loops X o).subtype≤P.toSubgroup ∧
        K'.comap (loops Y (f o)).subtype≤Q.toSubgroup := by
  let comm (u v : L) := (rel u v).mp
  let back (u v : M) (h : F u v) : E (b.symm u) (b.symm v) :=
    (rel (b.symm u) (b.symm v)).mpr (by simpa only [b.apply_symm_apply] using h)
  let e := signedArtinEquiv b s rel
  have forward {x y : U} {g : Artin E} (path : Path X x g y) : Path Y (f x) (e g) (f y) :=
    signed_chart_reads_local_path X Y b s comm f (fun l x y=>(edges l x y).mp) path
  have reverse_edges (a : M) (u v : V) (h : Y.edge a u v) :
      chartEdge X (b.symm a) (s (b.symm a)) (f.symm u) (f.symm v) := by
    cases hs : s (b.symm a)
    · have read := (edges (b.symm a) (f.symm v) (f.symm u)).mpr
        (by simpa [chartEdge,hs] using h)
      simpa [chartEdge,hs] using read
    · have read := (edges (b.symm a) (f.symm u) (f.symm v)).mpr
        (by simpa [chartEdge,hs] using h)
      simpa [chartEdge,hs] using read
  have reverse {x y : V} {g : Artin F} (path : Path Y x g y) : Path X (f.symm x) (e.symm g) (f.symm y) :=
    signed_chart_reads_local_path Y X b.symm (fun a=>s (b.symm a)) back f.symm reverse_edges path
  let r : loops X o →* loops Y (f o) :=
    (e.toMonoidHom.comp (loops X o).subtype).codRestrict _ (fun g=>forward g.property)
  obtain ⟨N,small⟩ := WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.intrinsic_completion_refines_boundary_kernel X o (P ⊓ Q.comap r)
  let π := QuotientGroup.mk' N.toSubgroup
  have cancels : (π.comp e.symm.toMonoidHom).comp e.toMonoidHom=π := by
    apply MonoidHom.ext
    intro g
    exact congrArg π (e.symm_apply_apply g)
  have same : (finiteLiftedHom Y (π.comp e.symm.toMonoidHom)).ker.comap e.toMonoidHom=
      (finiteLiftedHom X π).ker := by
    change (finiteLiftedHom Y (π.comp e.symm.toMonoidHom)).ker.comap (signedArtinMap b s comm)=_
    rw [finite_completion_kernel_signed_chart X Y b s comm f edges]
    rw [show signedArtinMap b s comm=e.toMonoidHom from rfl,cancels]
  refine ⟨N,same,fun _ hx=>(small hx).1,?_⟩
  intro y inside
  have path := reverse y.property
  rw [f.symm_apply_apply] at path
  let x : loops X o := ⟨e.symm y.val,path⟩
  have fx : r x=y := Subtype.ext (e.apply_symm_apply y.val)
  have member : x.val∈(finiteLiftedHom X π).ker := by
    rw [←same]
    change e x.val∈(finiteLiftedHom Y (π.comp e.symm.toMonoidHom)).ker
    have eq : e x.val=y.val := congrArg Subtype.val fx
    rwa [eq]
  have q : r x∈Q.toSubgroup := (small member).2
  rwa [fx] at q

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.matched_signed_intrinsic_completion_quotient

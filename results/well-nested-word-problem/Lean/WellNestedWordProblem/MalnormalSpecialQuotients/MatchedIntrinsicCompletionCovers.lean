import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredIntrinsicKernels

/-! Isomorphic intrinsic boundary models admit one return-label
quotient whose completion kernels refine both prescribed constraints
and agree across the reindexing. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.Artin
noncomputable section

variable {L M U V : Type} {E : L→L→Prop} {F : M→M→Prop}
variable (X : Local E U) (Y : Local F V)
variable (a : L→M) (comm : ∀ u v, E u v → F (a u) (a v)) (f : U→V)

theorem reindexed_local_path
    (edges : ∀ l u v, X.edge l u v → Y.edge (a l) (f u) (f v))
    {u v : U} {g : Artin E} (path : Path X u g v) :
    Path Y (f u) (reindex a comm g) (f v) := by
  induction path with
  | nil => simpa only [map_one] using Path.nil _
  | plus l _ edge ih => simpa only [map_mul,reindex_gen] using ih.plus (a l) (edges l _ _ edge)
  | minus l _ edge ih => simpa only [map_mul,map_inv,reindex_gen] using ih.minus (a l) (edges l _ _ edge)

variable {X Y a comm f}
variable [Finite U] [Finite V]

theorem matched_intrinsic_completion_quotient
    (a : L≃M) (e : ∀ l m, E l m ↔ F (a l) (a m)) (f : U≃V)
    (edges : ∀ l u v, X.edge l u v ↔ Y.edge (a l) (f u) (f v))
    (p : U) (P : FiniteIndexNormalSubgroup (loops X p))
    (Q : FiniteIndexNormalSubgroup (loops Y (f p))) :
    let push := reindex a (fun l m => (e l m).mp)
    let pull := reindex a.symm (fun l m h => (e (a.symm l) (a.symm m)).mpr
      (by simpa only [a.apply_symm_apply] using h))
    ∃ N : FiniteIndexNormalSubgroup (Artin E),
      let π := QuotientGroup.mk' N.toSubgroup
      let K := (finiteLiftedHom X π).ker
      let L' := (finiteLiftedHom Y (π.comp pull)).ker
      L'.comap push=K ∧ K.comap (loops X p).subtype≤P.toSubgroup ∧
        L'.comap (loops Y (f p)).subtype≤Q.toSubgroup := by
  let comm (l m : L) := (e l m).mp
  let back (l m : M) (h : F l m) : E (a.symm l) (a.symm m) :=
    (e (a.symm l) (a.symm m)).mpr (by simpa only [a.apply_symm_apply] using h)
  let push := reindex a comm
  let pull := reindex a.symm back
  have one : pull.comp push=MonoidHom.id (Artin E) := by
    apply Artin.hom_ext
    intro l
    change pull (push (gen E l))=gen E l
    rw [show push (gen E l)=gen F (a l) from reindex_gen ..,
      show pull (gen F (a l))=gen E (a.symm (a l)) from reindex_gen ..,a.symm_apply_apply]
  have two : push.comp pull=MonoidHom.id (Artin F) := by
    apply Artin.hom_ext
    intro m
    change push (pull (gen F m))=gen F m
    rw [show pull (gen F m)=gen E (a.symm m) from reindex_gen ..,
      show push (gen E (a.symm m))=gen F (a (a.symm m)) from reindex_gen ..,a.apply_symm_apply]
  have reverse_edges (l : M) (u v : V) (h : Y.edge l u v) : X.edge (a.symm l) (f.symm u) (f.symm v) :=
    (edges _ _ _).mpr (by simpa only [a.apply_symm_apply,f.apply_symm_apply] using h)
  let R : loops X p→*loops Y (f p) :=
    (push.comp (loops X p).subtype).codRestrict _ (fun g =>
      reindexed_local_path X Y a comm f (fun l u v => (edges l u v).mp) g.property)
  let constraints := P⊓Q.comap R
  obtain ⟨N,ready⟩ := WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.intrinsic_completion_refines_boundary_kernel X p constraints
  let π := QuotientGroup.mk' N.toSubgroup
  have together : (finiteLiftedHom Y (π.comp pull)).ker.comap push=(finiteLiftedHom X π).ker := by
    rw [finite_completion_kernel_reindex X Y a comm f edges,MonoidHom.comp_assoc,one,MonoidHom.comp_id]
  refine ⟨N,together,fun _ h => (ready h).1,?_⟩
  intro y hy
  have pathY : Path Y (f p) y.val (f p) := y.property
  have pathX := reindexed_local_path Y X a.symm back f.symm reverse_edges pathY
  rw [f.symm_apply_apply] at pathX
  let x : loops X p := ⟨pull y.val,pathX⟩
  have eq : push x.val=y.val := DFunLike.congr_fun two y.val
  have xIn : x.val∈(finiteLiftedHom X π).ker := by
    rw [←together]
    change push x.val∈(finiteLiftedHom Y (π.comp pull)).ker
    exact eq.symm ▸ hy
  have xInside : x∈(finiteLiftedHom X π).ker.comap (loops X p).subtype := xIn
  have meet := (ready xInside).2
  have same : R x=y := Subtype.ext eq
  change R x∈Q.toSubgroup at meet
  rwa [same] at meet

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.matched_intrinsic_completion_quotient

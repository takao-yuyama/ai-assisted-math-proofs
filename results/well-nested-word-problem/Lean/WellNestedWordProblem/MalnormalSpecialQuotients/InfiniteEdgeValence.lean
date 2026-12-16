import WellNestedWordProblem.MalnormalSpecialQuotients.SingleEdgeAcylindricity
import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseWallsFromMarkedOrbit
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-! A proper infinite almost malnormal edge group has infinitely
many incident translates at the chosen vertex. In a one-edge
splitting this makes the transverse wall signs faithful on the
orbit of the other endpoint. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph MulAction
noncomputable section

theorem infinite_cosets_of_proper_almost_malnormal {G : Type} [Group G]
    (K A : Subgroup G) (le : K≤A) (large : Infinite K) (proper : K≠A)
    (apart : ∀ g : G,Infinite (K ⊓ K.map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈K) :
    Infinite (A ⧸ K.subgroupOf A) := by
  let H := K.subgroupOf A
  let into (x : K) : H := ⟨⟨x.val,le x.property⟩,x.property⟩
  have injective : Function.Injective into := fun x y eq =>
    Subtype.ext (congrArg (fun z : H => z.val.val) eq)
  let _ : Infinite A := Infinite.of_injective (fun x : K => (into x).val)
    (fun x y eq => injective (Subtype.ext eq))
  by_contra! finite
  let _ : H.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr finite
  apply proper (le_antisymm le ?_)
  intro a aA
  let g : A := ⟨a,aA⟩
  let J := H.map (MulAut.conj g).toMonoidHom
  let _ : J.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective H (MulAut.conj g).surjective
  have big : Infinite (H⊓J : Subgroup A) := by
    by_contra! small
    have _ : Finite A := (Subgroup.finite_iff_finite_and_finiteIndex (H⊓J)).mpr ⟨small,inferInstance⟩
    exact not_finite A
  let transfer (x : (H⊓J : Subgroup A)) : (K ⊓ K.map (MulAut.conj a).toMonoidHom : Subgroup G) :=
    ⟨x.val.val,x.property.1,by
      obtain ⟨y,hy,eq⟩ := x.property.2
      exact ⟨y.val,hy,congrArg Subtype.val eq⟩⟩
  exact apart a (Infinite.of_injective transfer (fun x y eq =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (K ⊓ K.map (MulAut.conj a).toMonoidHom : Subgroup G) => z.val) eq))))

variable {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V}

theorem stabilizer_has_three_marked_neighbors
    (move : ∀ g : G,∀ {x y},X.Adj x y → X.Adj (g • x) (g • y))
    {u v : V} (edge : X.Adj u v)
    (large : Infinite (edgeGroup G u v)) (proper : edgeGroup G u v≠stabilizer G v)
    (apart : ∀ g : G,Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G u v) :
    ∃ a∈orbit G u,∃ b∈orbit G u,∃ c∈orbit G u,a≠b ∧ a≠c ∧ b≠c ∧
      X.Adj v a ∧ X.Adj v b ∧ X.Adj v c := by
  let A := stabilizer G v
  let K := edgeGroup G u v
  have stab : stabilizer A u=K.subgroupOf A := by
    ext g
    change g.val • u=u ↔ g.val∈K
    exact ⟨fun eq=>⟨eq,g.property⟩,fun h=>h.1⟩
  let _ : Infinite (A ⧸ stabilizer A u) := stab.symm ▸
    infinite_cosets_of_proper_almost_malnormal K A inf_le_right large proper apart
  let e := orbitEquivQuotientStabilizer A u
  let _ : Infinite (orbit A u) := Infinite.of_injective e.symm e.symm.injective
  let f := Infinite.natEmbedding (orbit A u)
  let next (i : ℕ) := (f i).val
  have injective : Function.Injective next := fun _ _ eq=>f.injective (Subtype.ext eq)
  have belongs (i : ℕ) : next i∈orbit G u ∧ X.Adj v (next i) := by
    obtain ⟨g,equation⟩ := (f i).property
    have hit : g.val • u=next i := equation
    have fixed : g.val • v=v := g.property
    exact ⟨⟨g.val,hit⟩,by simpa only [hit,fixed] using move g.val edge.symm⟩
  exact ⟨next 0,(belongs 0).1,next 1,(belongs 1).1,next 2,(belongs 2).1,
    fun eq=> Nat.zero_ne_one (injective eq),fun eq=> (by decide : 0≠2) (injective eq),
    fun eq=> (by decide : 1≠2) (injective eq),(belongs 0).2,(belongs 1).2,(belongs 2).2⟩

theorem single_edge_transverse_signs_on_orbit (tree : X.IsTree)
    (move : ∀ g : G,∀ {x y},X.Adj x y → X.Adj (g • x) (g • y))
    {u v : V} (edge : X.Adj u v) (oneOrbit : ∀ x y,X.Adj x y → Cross G u v x y)
    (large : Infinite (edgeGroup G u v)) (proper : edgeGroup G u v≠stabilizer G v)
    (apart : ∀ g : G,Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G u v) :
    Function.Injective (fun d : X.Dart=>fun x : orbit G u=>TreeWalls.transverseSign d x.val) := by
  apply TreeWalls.transverse_sign_injective_on_marked_vertices tree (orbit G u)
  apply TreeWalls.three_marked_neighbors_give_pair_deletion_cover
  intro x outside
  have neighbor : ∃ y,X.Adj x y := by
    obtain ⟨p⟩ := tree.connected x u
    cases p with
    | nil => exact (outside (mem_orbit_self u)).elim
    | cons e tail => exact ⟨_,e⟩
  obtain ⟨y,xy⟩ := neighbor
  obtain ⟨h,⟨first,_⟩|⟨_,second⟩⟩ := oneOrbit x y xy
  · exact (outside ⟨h,first⟩).elim
  obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc,va,vb,vc⟩ :=
    stabilizer_has_three_marked_neighbors move edge large proper apart
  have marked {z : V} (atZ : z∈orbit G u) : h • z∈orbit G u := by
    obtain ⟨g,rfl⟩ := atZ
    exact ⟨h*g,mul_smul ..⟩
  have injective : Function.Injective (fun t : V=>h • t) := MulAction.injective h
  have adjacent {z : V} (vz : X.Adj v z) : X.Adj x (h • z) := second ▸ move h vz
  exact ⟨h • a,marked ma,h • b,marked mb,h • c,marked mc,
    fun eq=>ab (injective eq),fun eq=>ac (injective eq),fun eq=>bc (injective eq),
    adjacent va,adjacent vb,adjacent vc⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.single_edge_transverse_signs_on_orbit

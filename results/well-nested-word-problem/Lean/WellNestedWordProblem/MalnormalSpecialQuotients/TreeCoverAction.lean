import WellNestedWordProblem.MalnormalSpecialQuotients.ActualImageAction
import Mathlib.GroupTheory.Index

/-! Finitely many orbits persist under the tree quotient and the
finite-index restriction. Stabilizers remain the actual intersections. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

variable {A G V : Type} [Group A] [Group G] [MulAction A V]
variable (X : SimpleGraph V)

def Cocompact : Prop :=
  (∃ F : Finset V, ∀ v, ∃ g : A, g • v ∈ F) ∧
  ∃ F : Finset (V × V), ∀ u v, X.Adj u v → ∃ g : A, (g • u,g • v) ∈ F

private theorem restrict_finite_hits (H : Subgroup A) [H.FiniteIndex] (live : V → Prop)
    (F : Finset V) (hit : ∀ v, live v → ∃ g : A, g • v ∈ F) :
    ∃ R : Finset V, ∀ v, live v → ∃ g : H, g.val • v ∈ R := by
  classical
  let _ : Fintype (A ⧸ H) := Fintype.ofFinite _
  let R := Finset.univ.biUnion (fun q : A ⧸ H => F.image (q.out⁻¹ • ·))
  refine ⟨R,?_⟩
  intro v active
  obtain ⟨g,hg⟩ := hit v active
  let q := (g : A ⧸ H)
  have eq : (q.out : A ⧸ H) = g := Quotient.out_eq q
  let k : H := ⟨q.out⁻¹ * g,QuotientGroup.eq.mp eq⟩
  refine ⟨k,Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_image.mpr ⟨g • v,hg,?_⟩⟩⟩
  exact (mul_smul q.out⁻¹ g v).symm

theorem restrict_cocompact (H : Subgroup A) [H.FiniteIndex] (old : Cocompact (A := A) X) :
    letI := MulAction.compHom V H.subtype
    Cocompact (A := H) X := by
  let _ := MulAction.compHom V H.subtype
  obtain ⟨⟨V₀,verts⟩,E₀,edges⟩ := old
  obtain ⟨R,hits⟩ := restrict_finite_hits H (fun _ : V => True) V₀ (fun v _ => verts v)
  obtain ⟨S,meets⟩ := restrict_finite_hits H (fun p : V × V => X.Adj p.1 p.2)
    E₀ (fun p e => edges p.1 p.2 e)
  exact ⟨⟨R,fun v => hits v trivial⟩,S,fun u v e => meets (u,v) e⟩

variable {X}
variable {Q : Type} [Group Q] (ρ : A →* Q) [MulAction Q (Orbit ρ.ker V)]

theorem image_cocompact
    (equivariant : ∀ g : A, ∀ v : V, ρ g • vertex ρ.ker v = vertex ρ.ker (g • v))
    (old : Cocompact (A := A) X) : Cocompact (A := Q) (quotientGraph ρ.ker X) := by
  classical
  let z := vertex (V := V) ρ.ker
  let f : V × V → Orbit ρ.ker V × Orbit ρ.ker V := fun p => (z p.1,z p.2)
  obtain ⟨⟨V₀,verts⟩,E₀,edges⟩ := old
  refine ⟨⟨V₀.image z,?_⟩,E₀.image f,?_⟩
  · intro v
    induction v using Quotient.inductionOn with
    | _ a =>
      obtain ⟨g,hg⟩ := verts a
      exact ⟨ρ g,(equivariant g a).symm ▸ Finset.mem_image_of_mem z hg⟩
  · intro u v e
    obtain ⟨_,a,b,edge,rfl,rfl⟩ := (SimpleGraph.map_adj' z X u v).mp e
    obtain ⟨g,hg⟩ := edges a b edge
    refine ⟨ρ g,?_⟩
    rw [equivariant g a,equivariant g b]
    exact Finset.mem_image_of_mem f hg

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover

variable {A V : Type} [Group A]
variable (B H : Subgroup A) [MulAction H V]

def toParent : H.subgroupOf B →* H where
  toFun x := ⟨x.val.val,x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def swapSubgroupOf : H.subgroupOf B ≃* B.subgroupOf H where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[instance_reducible] def intersectionAction : MulAction (H.subgroupOf B) V :=
  MulAction.compHom V (toParent B H)

theorem intersection_action_cocompact [B.FiniteIndex] (X : SimpleGraph V)
    (cocompact : TreeFilling.Cocompact (A := H) X) :
    letI := intersectionAction (V := V) B H
    TreeFilling.Cocompact (A := H.subgroupOf B) X := by
  let _ := intersectionAction (V := V) B H
  obtain ⟨⟨F,verts⟩,E,edges⟩ := TreeFilling.restrict_cocompact X (B.subgroupOf H) cocompact
  refine ⟨⟨F,?_⟩,E,?_⟩
  · intro v
    obtain ⟨b,h⟩ := verts v
    exact ⟨(swapSubgroupOf B H).symm b,h⟩
  · intro u v adj
    obtain ⟨b,h⟩ := edges u v adj
    exact ⟨(swapSubgroupOf B H).symm b,h⟩

theorem intersection_stabilizer (v : V) :
    letI := intersectionAction (V := V) B H
    (MulAction.stabilizer (H.subgroupOf B) v).map (H.subgroupOf B).subtype =
      ((MulAction.stabilizer H v).map H.subtype).subgroupOf B := by
  let _ := intersectionAction (V := V) B H
  ext b
  constructor
  · rintro ⟨x,fix,rfl⟩
    exact ⟨toParent B H x,fix,rfl⟩
  · rintro ⟨x,fix,eq⟩
    change x.val = b.val at eq
    have inside : b.val ∈ H := (congrArg (· ∈ H) eq).mp x.property
    let a : H.subgroupOf B := ⟨b,inside⟩
    have same : toParent B H a = x := Subtype.ext eq.symm
    refine ⟨a,?_,rfl⟩
    change toParent B H a • v = v
    exact (congrArg (· • v) same).trans fix

theorem intersection_edge_stabilizer (u v : V) :
    letI := intersectionAction (V := V) B H
    (MulAction.stabilizer (H.subgroupOf B) u ⊓ MulAction.stabilizer (H.subgroupOf B) v).map (H.subgroupOf B).subtype =
      ((MulAction.stabilizer H u ⊓ MulAction.stabilizer H v).map H.subtype).subgroupOf B := by
  let _ := intersectionAction (V := V) B H
  rw [Subgroup.map_inf _ _ _ (H.subgroupOf B).subtype_injective,
    Subgroup.map_inf _ _ _ H.subtype_injective,
    intersection_stabilizer B H u,intersection_stabilizer B H v]
  rfl

end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.image_cocompact
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.intersection_action_cocompact
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.intersection_stabilizer

import WNGeometryMultiband

/-! An actual positive power of a cyclic subgroup preserves both sides
of the boundary cut. Consequently every integral power of that element
preserves the associated two-colouring. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex Set Filter Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

structure BoundarySides {X:Type} [TopologicalSpace X] (p q:X) where
  left : Set X
  right : Set X
  openLeft : IsOpen left
  openRight : IsOpen right
  disjoint : Disjoint left right
  cover : left ∪ right = ({p,q}:Set X)ᶜ
  leftNonempty : left.Nonempty
  rightNonempty : right.Nonempty

theorem invariant_component_sides (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p q:Boundary (wordDistance m) (1:G)} {g:G} (ne:p≠q) (inj:Function.Injective (fun z:Int=>g^z))
    (positive:Shadows m (repr p) (fun n=>g^n)) (negative:Shadows m (repr q) (fun n=>g⁻¹^n))
    (cut:¬IsPreconnected ({p,q}:Set _)ᶜ)
    [ConnectedSpace (Boundary (wordDistance m) (1:G))] [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃(n:Nat) (S:BoundarySides p q),
      (∃x∈({p,q}:Set _)ᶜ,S.left=connectedComponentIn ({p,q}:Set _)ᶜ x) ∧
      (∀y∈({p,q}:Set _)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set _)ᶜ y) ∧ q∈closure (connectedComponentIn ({p,q}:Set _)ᶜ y)) ∧ 0<n ∧ ∀k:Int,∀x,
      (boundaryAction m C hyp ((g^n)^k)) x∈S.left ↔ x∈S.left := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  let _ : CompactSpace X := compact_boundary m C hyp
  let _ : T2Space X := hausdorff_boundary m C hyp
  let Y := ({p,q}:Set X)ᶜ
  let act := boundaryAction m C hyp
  let f := act g
  have pi : f p=p := fixed_shadow m C hyp p inj positive
  have reverseInj : Function.Injective (fun z:Int=>g⁻¹^z) := by intro i j h; exact inj (by simpa using h)
  have qi : f q=q := by
    have e:act g⁻¹ q=q := fixed_shadow m C hyp q reverseInj negative
    have result:=congrArg f e
    change act g (act g⁻¹ q)=f q at result
    rw [←Homeomorph.mul_apply,←map_mul,mul_inv_cancel,map_one] at result
    exact result.symm
  have forward (x:X) (away:x≠q) (V:Set X) (op:IsOpen V) (up:p∈V) : ∃N,∀n,N≤n → (f^n) x∈V := by
    obtain ⟨N,converge⟩ := north_south m C hyp p q inj positive negative V {x}ᶜ op up isClosed_singleton.isOpen_compl away.symm
    exact ⟨N,fun n hn=>by change ((act g)^n) x∈V; rw [←map_pow]; exact converge n hn x (fun h=>h rfl)⟩
  have back (x:X) (away:x≠p) (V:Set X) (op:IsOpen V) (vq:q∈V) : ∃N:Nat,∀n,N≤n → (f⁻¹^n) x∈V := by
    have rev : Shadows m (repr p) (fun n=>(g⁻¹)⁻¹^n) := by simpa only [inv_inv] using positive
    obtain ⟨N,converge⟩ := north_south m C hyp q p reverseInj negative rev V {x}ᶜ op vq isClosed_singleton.isOpen_compl away.symm
    exact ⟨N,fun n hn=>by change ((act g)⁻¹^n) x∈V; rw [←map_inv,←map_pow]; exact converge n hn x (fun h=>h rfl)⟩
  change ¬IsPreconnected Y at cut
  have openY : IsOpen Y := ((Set.finite_singleton q).insert p).isClosed.isOpen_compl
  obtain ⟨x,hx⟩ : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun empty=>cut (empty ▸ isPreconnected_empty))
  let D := connectedComponentIn Y x
  obtain ⟨n,pos,preserved⟩ := periodic_component f p q ne pi qi forward back hx
  have inD : x∈D := mem_connectedComponentIn hx
  have outside : (Y \ D).Nonempty := by
    by_contra defeat; apply cut
    have sub:Y⊆D := fun z h=>by by_contra no; exact defeat ⟨z,h,no⟩
    rw [show Y=D from Subset.antisymm sub (connectedComponentIn_subset ..)]
    exact isPreconnected_connectedComponentIn
  have openOther : IsOpen (Y \ D) := by
    apply isOpen_iff_mem_nhds.mpr; intro z hz
    let V := connectedComponentIn Y z
    have lead : V∈𝓝 z := openY.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz.1)
    refine mem_of_superset lead (fun w hw=>⟨connectedComponentIn_subset _ _ hw,?_⟩)
    intro same
    have eq : D=V := (connectedComponentIn_eq same).trans (connectedComponentIn_eq hw).symm
    exact hz.2 (eq ▸ mem_connectedComponentIn hz.1)
  let S : BoundarySides p q := ⟨D,Y \ D,openY.connectedComponentIn,openOther,Set.disjoint_left.mpr (fun _ hd h=>h.2 hd),
    union_sdiff_cancel (connectedComponentIn_subset ..),⟨x,inD⟩,outside⟩
  let h := act (g^n)
  have kept : h '' D=D := by change act (g^n) '' D=D; rw [map_pow]; exact preserved
  have first (x:X) : h x∈D ↔ x∈D := by
    conv_lhs => rw [←kept]
    exact h.injective.mem_set_image
  have inverse (x:X) : h⁻¹ x∈D ↔ x∈D := by
    simpa only [Homeomorph.inv_apply,Homeomorph.apply_symm_apply] using (first (h.symm x)).symm
  have all (v:X≃ₜX) (keep:∀x,v x∈D ↔ x∈D) (t:Nat) (x:X) : (v^t) x∈D ↔ x∈D := by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ',Homeomorph.mul_apply,keep,ih]
  refine ⟨n,S,⟨x,hx,rfl⟩,fun y hy=>both_poles_in_closure f p q ne pi qi forward back hy,pos,?_⟩; intro k x
  change act ((g^n)^k) x∈D ↔ x∈D; rw [map_zpow]
  cases k with
  | ofNat j => exact all h first j x
  | negSucc j =>
    change (h^((j+1):Nat))⁻¹ x∈D ↔ x∈D
    rw [←inv_pow]; exact all h⁻¹ inverse _ x

theorem invariant_sides (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p q:Boundary (wordDistance m) (1:G)} {g:G} (ne:p≠q) (inj:Function.Injective (fun z:Int=>g^z))
    (positive:Shadows m (repr p) (fun n=>g^n)) (negative:Shadows m (repr q) (fun n=>g⁻¹^n))
    (cut:¬IsPreconnected ({p,q}:Set _)ᶜ)
    [ConnectedSpace (Boundary (wordDistance m) (1:G))] [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃(n:Nat) (S:BoundarySides p q),0<n ∧ ∀k:Int,∀x,
      (boundaryAction m C hyp ((g^n)^k)) x∈S.left ↔ x∈S.left := by
  obtain ⟨n,S,_,_,pos,stable⟩ := invariant_component_sides m C hyp ne inj positive negative cut
  exact ⟨n,S,pos,stable⟩

#print axioms invariant_sides
end WellNestedWordProblem.Geometry.RayBoundary

import WellNestedWordProblem.CubicalGeometry.PolygonArcCuts
import WellNestedWordProblem.CubicalGeometry.FillingNormalWords

/-! Left translation preserves labelled electric geodesics. A shortest
approach to a peripheral coset never traverses an edge with that tag. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

theorem carrier_translate (g : G) {u : Coset P} {x : G} (hx : x∈carrier P u) : g*x∈carrier P (g • u) := by
  have eq := congrArg (g • ·) hx
  change g • representative P u.label x = g • u at eq
  exact eq

theorem raw_translate (g : G) {x y : G} (h : RawEdge m P x y) : RawEdge m P (g*x) (g*y) := by
  rcases h with near|⟨c,hx,hy⟩
  · exact Or.inl ((MullerSchupp.CenterGeometry.dist_translate m.norm g x y).trans_le near)
  · exact Or.inr ⟨g • c,carrier_translate g hx,carrier_translate g hy⟩

theorem electric_translate (m : Marking ev) (P : I → Subgroup G) (g x y : G) :
    (electricDistance m P).d (g*x) (g*y) = (electricDistance m P).d x y := by
  let D := electricDistance m P
  have contract (g x y : G) : D.d (g*x) (g*y) ≤ D.d x y := by
    obtain ⟨a,src,dst,len⟩ := electric_geodesic m P x y
    have le_ (i : Nat) (hi : i≤a.n) : D.d (g*a.first) (g*a.v i) ≤ i := by
      induction i with
      | zero => exact (D.refl _).le
      | succ i ih =>
        have old := ih (by omega)
        have step := a.iso i (i+1) (by omega) hi
        change D.d (a.v i) (a.v (i+1)) = (i+1)-i at step
        have raw := short_raw m P (by omega : D.d (a.v i) (a.v (i+1))≤1)
        have next := raw_short m P (raw_translate g raw)
        have tri := D.triangle (g*a.first) (g*a.v i) (g*a.v (i+1))
        change D.d _ _ ≤ 1 at next
        omega
    have end_ : D.d (g*a.first) (g*a.last) ≤ a.n := le_ a.n le_rfl
    rwa [src,dst,len] at end_
  exact le_antisymm (contract g x y) (by simpa using contract g⁻¹ (g*x) (g*y))

noncomputable def TaggedArc.translate (a : TaggedArc m P) (g : G) : TaggedArc m P where
  path := ⟨a.path.n,fun i => g*a.path.v i,fun i j hi hj => (electric_translate m P _ _ _).trans (a.path.iso i j hi hj)⟩
  tag i := (a.tag i).map (g • ·)
  step i hi := by
    have orig := a.step i hi
    cases eq : a.tag i with
    | none =>
      rw [eq] at orig
      exact (MullerSchupp.CenterGeometry.dist_translate m.norm g _ _).trans_le orig
    | some u =>
      rw [eq] at orig
      exact ⟨carrier_translate g orig.1,carrier_translate g orig.2⟩

theorem TaggedArc.avoids_translation (a : TaggedArc m P) (g : G) (u : Coset P) (ok : a.avoids u) :
    (a.translate g).avoids (g • u) := by
  intro i hi eq
  change (a.tag i).map (g • ·)=some (g • u) at eq
  obtain ⟨v,hit,same⟩ := Option.map_eq_some_iff.mp eq
  have id := congrArg (g⁻¹ • ·) same
  have vu : v=u := by simpa using id
  exact ok _ hi (vu ▸ hit)

theorem TaggedArc.avoids_reverse (a : TaggedArc m P) (u : Coset P) (ok : a.avoids u) : a.reverse.avoids u := by
  intro i hi
  change i<a.path.n at hi
  exact ok (a.path.n-(i+1)) (by omega)

theorem coset_approach (m : Marking ev) (P : I → Subgroup G) (x : G) (u : Coset P) :
    ∃ a : TaggedArc m P, a.path.first=x ∧ a.path.last∈carrier P u ∧ a.avoids u := by
  classical
  let D := electricDistance m P
  let E n := ∃ r∈carrier P u, D.d x r=n
  have some_ : ∃n,E n := ⟨_,u.coset.out,own_rep _ _,rfl⟩
  obtain ⟨r,inside,min_⟩ := Nat.find_spec some_
  obtain ⟨p,src,dst,len⟩ := electric_geodesic m P x r
  obtain ⟨a,rfl⟩ := supply p
  refine ⟨a,src,dst ▸ inside,?_⟩
  intro i hi hit
  have edge := a.step i hi
  rw [hit] at edge
  have low := Nat.find_min' some_ ⟨a.path.v i,edge.1,rfl⟩
  rw [←src,a.path.from_first i (by omega)] at low
  change a.path.n = D.d x r at len
  omega

theorem unit_step (m : Marking ev) (P : I → Subgroup G) (x y : G) (t : Option (Coset P)) (ne : x≠y)
    (edge : TagStep m P x y t) : ∃ a : TaggedArc m P,
    a.path.first=x ∧ a.path.last=y ∧ a.path.n=1 ∧ ∀i,a.tag i=t := by
  have raw : RawEdge m P x y := by cases t with
    | none => exact Or.inl edge
    | some u => exact Or.inr ⟨u,edge.1,edge.2⟩
  have dist := SimpleGraph.dist_eq_one_iff_adj.mpr (show (electricGraph m P).Adj x y from ⟨ne,raw⟩)
  obtain ⟨p,src,dst,len⟩ := electric_geodesic m P x y
  have unit : p.n=1 := len.trans dist
  refine ⟨⟨p,fun _ => t,?_⟩,src,dst,unit,fun _ => rfl⟩
  intro i hi
  obtain rfl : i=0 := by omega
  change TagStep m P p.first (p.v 1) t
  rw [←unit,show p.v p.n=p.last from rfl,src,dst]; exact edge

#print axioms coset_approach
#print axioms electric_translate
end WellNestedWordProblem.CubicalGeometry.Depth

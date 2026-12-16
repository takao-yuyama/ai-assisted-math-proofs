import WellNestedWordProblem.MalnormalSpecialQuotients.RestrictedIncidentBank
import WellNestedWordProblem.MalnormalSpecialQuotients.ActualDualCarrierFamilies

/-! Translates of distinct incident boundaries have uniformly
bounded overlap in a proper principal dual. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false

variable {G V I : Type} [GroupLaw G] [MulAction G V] [Finite I] {X : SimpleGraph V} {seeds : List (Set G)}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds) (family : LocalFamily seeds)
variable (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
local notation "Bank" => (transverseDualBank project tree distinct included)
local notation "D" => (regionDistance (principal seeds 1))
variable (v : V)
local notation "A" => (MulAction.stabilizer G v)

include moves projectMoves family stabs in
theorem incident_banks_have_uniform_overlap
    (injective : Function.Injective Bank)
    (cross : ∀ (a b : X.Dart), Cross G a.fst a.snd b.fst b.snd)
    (apart : ∀ (d : X.Dart) (g : G), Infinite (edgeGroup G d.fst d.snd ⊓
      (edgeGroup G d.fst d.snd).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G d.fst d.snd)
    (d : I → X.Dart) (atV : ∀ i, (d i).fst=v) (r : ℕ) :
    letI := vertexAction disc
    letI := MulAction.compHom (Vertices seeds) (A).subtype
    ∃ M, ∀ (g h : A) i j, g • Bank (d i) ≠ h • Bank (d j) →
      OverlapBound D (g • Bank (d i)) (h • Bank (d j)) r M := by
  classical
  let _ := vertexAction disc
  let _ := MulAction.compHom (Vertices seeds) (A).subtype
  let P (i : I) := MulAction.stabilizer (A) (Bank (d i))
  let Q (i : I) := edgeGroup G (d i).fst (d i).snd
  have roots (i : I) : P i = (Q i).subgroupOf A := by
    ext g
    change g.val∈MulAction.stabilizer G (Bank (d i)) ↔ _
    rw [transverse_boundary_bank_stabilizer tree moves project projectMoves distinct included disc injective]
    rfl
  have iso (g : A) (x y : Vertices seeds) : (D).d (g • x) (g • y)=(D).d x y :=
    translated_distance g.val (x.property.symm.trans y.property)
  have proper (x : Vertices seeds) n : {y | (D).d y x ≤ n}.Finite := by
    apply ((principal_ball_at_vertex_finite disc family stabs x n).preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact ⟨x.property.symm.trans y.property, (SimpleGraph.dist_comm (u:=x.val) (v:=y.val)).trans_le hy⟩
  have finiteMove (x y : Vertices seeds) : Finite {g : A // g • x=y} := by
    let _ : Finite {g : G // g • x=y} := (WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_transporters x y (stabs x)).to_subtype
    exact Finite.of_injective (fun g : {g : A // g • x=y} => (⟨g.val.val,g.property⟩ : {g : G // g • x=y}))
      (fun _ _ eq=>Subtype.ext (Subtype.ext (congrArg (fun k : {g : G // g • x=y} => k.val) eq)))
  let good (i j : I) (g : A) := g • Bank (d j) ≠ Bank (d i)
  have preserve (i j : I) (g : A) (hg : good i j g) (p : A) (hp : p∈P i) (q : A) (hq : q∈P j) :
      good i j (p*g*q) := by
    intro eq
    change (p.val*g.val*q.val) • Bank (d j) = Bank (d i) at eq
    have atSource : q.val • Bank (d j)=Bank (d j) := hq
    have atTarget : p.val • Bank (d i)=Bank (d i) := hp
    rw [mul_smul,mul_smul,atSource] at eq
    exact hg ((MulAction.injective p.val) (eq.trans atTarget.symm))
  have intersections (i j : I) (g : A) (hg : good i j g) :
      Finite (P i ⊓ (P j).map (MulAut.conj g).toMonoidHom : Subgroup A) := by
    let k := translateTreeDart moves g.val (d j)
    have group : edgeGroup G k.fst k.snd = (Q j).map (MulAut.conj g.val).toMonoidHom :=
      edge_group_translate g.val (d j).fst (d j).snd
    have notSame : ¬ ((k.fst = (d i).fst ∧ k.snd = (d i).snd) ∨
      (k.fst = (d i).snd ∧ k.snd = (d i).fst)) := by
      intro same
      rcases same with ⟨a,b⟩ | ⟨a,b⟩
      · have eq : k=d i := Dart.ext _ _ (Prod.ext a b)
        exact hg ((principal_boundary_bank_moves tree moves project projectMoves distinct included disc
          g.val (d j)).trans (congrArg Bank eq))
      · have front : k.fst=v := by
          change g.val • (d j).fst=v
          rw [atV]
          exact g.property
        exact (d i).adj.ne ((atV i).trans (front.symm.trans a))
    let _ := single_edge_orbit_finite_intersections (apart (d i)) (cross (d i) k) notSame
    let cast (h : (P i ⊓ (P j).map (MulAut.conj g).toMonoidHom : Subgroup A)) :
        (Q i ⊓ edgeGroup G k.fst k.snd : Subgroup G) := ⟨h.val.val,by
      have left : h.val∈(Q i).subgroupOf A :=
        Eq.mp (congrArg (fun K : Subgroup A=>h.val∈K) (roots i)) h.property.1
      refine ⟨left,?_⟩
      obtain ⟨q,hq,eq⟩ := h.property.2
      have mem : q∈(Q j).subgroupOf A := (roots j) ▸ hq
      rw [group]
      exact ⟨q.val,mem,congrArg (fun z : A=>z.val) eq⟩⟩
    exact Finite.of_injective cast (fun _ _ eq=>Subtype.ext (Subtype.ext
      (congrArg (fun z : (Q i ⊓ edgeGroup G k.fst k.snd : Subgroup G)=>z.val) eq)))
  have each (i j : I) : ∃ M,∀ g,good i j g → OverlapBound D (Bank (d i)) (g • Bank (d j)) r M :=
    uniform_neighborhood_overlap_of_carrier_banks iso proper finiteMove (P i) (P j) _ _
      (incident_bank_has_restricted_orbit_bank tree moves project projectMoves distinct included disc family v (d i) (atV i))
      (incident_bank_has_restricted_orbit_bank tree moves project projectMoves distinct included disc family v (d j) (atV j))
      r (good i j) (preserve i j) (intersections i j)
  choose M overlap using each
  let _ : Fintype I := Fintype.ofFinite I
  refine ⟨(Finset.univ : Finset (I × I)).sup (fun p=>M p.1 p.2),?_⟩
  intro g h i j apart'
  have diff : good i j (g⁻¹*h) := by
    intro same
    apply apart'
    have eq := congrArg (g.val • ·) same
    change g.val • ((g.val⁻¹*h.val) • Bank (d j))=g.val • Bank (d i) at eq
    rw [mul_smul,smul_inv_smul] at eq
    exact eq.symm
  have take (x : Vertices seeds) (hx : x ∈ Superconvex.neighborhood D (g • Bank (d i)) r ∩
      Superconvex.neighborhood D (h • Bank (d j)) r) :
      g⁻¹ • x ∈ Superconvex.neighborhood D (Bank (d i)) r ∩ Superconvex.neighborhood D ((g⁻¹*h) • Bank (d j)) r := by
    obtain ⟨⟨_,⟨a,ha,rfl⟩,closeA⟩,⟨_,⟨b,hb,rfl⟩,closeB⟩⟩ := hx
    let z : Vertices seeds := (g⁻¹*h) • b
    have hz : z ∈ (g⁻¹*h) • Bank (d j) := Set.smul_mem_smul_set hb
    refine ⟨⟨a,ha,?_⟩,⟨z,hz,?_⟩⟩
    · have eq := iso g⁻¹ x (g • a)
      rw [inv_smul_smul] at eq
      exact eq.trans_le closeA
    · have eq : (D).d (g⁻¹ • x) z = (D).d x (h • b) := by
        change (D).d (g⁻¹ • x) ((g⁻¹*h) • b) = (D).d x (h • b)
        rw [mul_smul]
        exact iso g⁻¹ x (h • b)
      exact eq.trans_le closeB
  intro x hx y hy
  have bound := overlap i j (g⁻¹*h) diff _ (take x hx) _ (take y hy)
  exact ((iso g⁻¹ x y).symm.trans_le bound).trans
    (Finset.le_sup (f:=fun p : I × I=>M p.1 p.2) (Finset.mem_univ (i,j)))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.incident_banks_have_uniform_overlap

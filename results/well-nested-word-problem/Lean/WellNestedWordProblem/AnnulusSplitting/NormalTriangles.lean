import WNGraphCutCochains
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! The local level-set construction for a finite cut. A mixed triangle
contributes the segment between the midpoints of its two crossed edges.
On a shared crossed edge the level set meets the edge at its midpoint. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph
open scoped BigOperators

variable {V : Type} {D : SimpleGraph V}

/-- An oriented triangle with vertices on both sides of a cut. -/
def mixedTriangles (D : SimpleGraph V) (S : Set V) : Set (V × V × V) :=
  {t | D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ D.Adj t.2.2 t.1 ∧
    ¬ ((t.1 ∈ S ↔ t.2.1 ∈ S) ∧ (t.1 ∈ S ↔ t.2.2 ∈ S))}

theorem FiniteCut.finite_mixed_triangles [D.LocallyFinite] {S : Set V} (cut : FiniteCut D S) :
    (mixedTriangles D S).Finite := by
  have small (u : V) :
      ((Prod.mk u) '' ((D.neighborSet u) ×ˢ (D.neighborSet u))).Finite :=
    ((Set.toFinite (D.neighborSet u)).prod (Set.toFinite (D.neighborSet u))).image _
  apply (cut.finiteFrontier.biUnion (fun u _ => small u)).subset
  rintro ⟨u,v,w⟩ ⟨uv,_,wu,mixed⟩
  have atFrontier : u ∈ frontier D S := by
    by_contra out
    exact mixed ⟨by
      by_contra h
      exact out (FiniteCut.crossing_mem uv h), by
      by_contra h
      exact out (FiniteCut.crossing_mem wu.symm h)⟩
  exact Set.mem_iUnion₂.mpr ⟨u,atFrontier,⟨(v,w),⟨uv,wu.symm⟩,rfl⟩⟩

noncomputable def edgeValue (S : Set V) (u v : V) (t : ℝ) : ℝ :=
  (1-t) * (cutValue S u : ℝ) + t * (cutValue S v : ℝ)

noncomputable def triangleValue (S : Set V) (u v w : V) (x y z : ℝ) : ℝ :=
  x * (cutValue S u : ℝ) + y * (cutValue S v : ℝ) + z * (cutValue S w : ℝ)

theorem triangleValue_rotate (S : Set V) (u v w : V) (x y z : ℝ) :
    triangleValue S v w u y z x = triangleValue S u v w x y z := by
  unfold triangleValue
  ac_rfl

theorem triangleValue_on_edge (S : Set V) (u v w : V) (t : ℝ) :
    triangleValue S u v w 0 (1-t) t = edgeValue S v w t := by
  simp [triangleValue,edgeValue]

theorem edge_half_iff (S : Set V) (u v : V) (t : ℝ) :
    edgeValue S u v t = 1/2 ↔ ¬ (u ∈ S ↔ v ∈ S) ∧ t = 1/2 := by
  classical
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    norm_num [edgeValue,cutValue,hu,hv]
  constructor <;> (intro h; linarith)

/-- If the first vertex is the sole vertex on its side, the half-level
segment has barycentric endpoints `(1/2, 1/2, 0)` and `(1/2, 0, 1/2)`. -/
theorem triangle_half_iff_segment (S : Set V) (u v w : V) (x y z : ℝ)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (total : x + y + z = 1)
    (opposite : ¬ (u ∈ S ↔ v ∈ S)) (same : v ∈ S ↔ w ∈ S) :
    triangleValue S u v w x y z = 1/2 ↔
      ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ x = 1/2 ∧ y = t/2 ∧ z = (1-t)/2 := by
  classical
  have level : triangleValue S u v w x y z = 1/2 ↔ x = 1/2 := by
    by_cases hv : v ∈ S
    · have hu : u ∉ S := fun hu => opposite ⟨fun _ => hv,fun _ => hu⟩
      have hw := same.mp hv
      norm_num [triangleValue,cutValue,hu,hv,hw]
      constructor <;> intro h <;> linarith
    · have hu : u ∈ S := by
        by_contra hu
        exact opposite ⟨fun mem => (hu mem).elim,fun mem => (hv mem).elim⟩
      have hw : w ∉ S := fun hw => hv (same.mpr hw)
      norm_num [triangleValue,cutValue,hu,hv,hw]
  rw [level]
  constructor
  · intro xeq
    exact ⟨2*y,⟨by linarith,by linarith⟩,xeq,by linarith,by linarith⟩
  · rintro ⟨_,_,xeq,_,_⟩
    exact xeq

/-- Each crossed edge has one midpoint, indexed by its two endpoints with
the endpoint in the cut first. -/
def crossingEdges (D : SimpleGraph V) (S : Set V) : Set (V × V) :=
  {p | D.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S}

theorem FiniteCut.finite_crossingEdges {S : Set V} (cut : FiniteCut D S) :
    (crossingEdges D S).Finite := by
  apply (cut.finiteFrontier.prod cut.finiteFrontier).subset
  rintro ⟨u,v⟩ ⟨uv,hu,hv⟩
  exact ⟨FiniteCut.crossing_mem uv (fun same => hv (same.mp hu)),
    FiniteCut.crossing_mem uv.symm (fun same => hv (same.mpr hu))⟩

private lemma triangle_swap (u v w : V) : ({u,w,v} : Set V) = {u,v,w} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma triangle_rotate (u v w : V) : ({v,w,u} : Set V) = {u,v,w} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Join two crossed midpoints when their edges lie in a specified triangular face. -/
def normalMidpointGraphOn (D : SimpleGraph V) (S : Set V) (faces : Set (Set V)) :
    SimpleGraph (crossingEdges D S) where
  Adj p q :=
    (p.val.1 = q.val.1 ∧ D.Adj p.val.2 q.val.2 ∧ {p.val.1,p.val.2,q.val.2} ∈ faces) ∨
      (p.val.2 = q.val.2 ∧ D.Adj p.val.1 q.val.1 ∧ {p.val.2,p.val.1,q.val.1} ∈ faces)
  symm := ⟨fun p q h => by
    rcases h with ⟨eq,adj,face⟩ | ⟨eq,adj,face⟩
    · exact Or.inl ⟨eq.symm, adj.symm, by rw [← eq, triangle_swap]; exact face⟩
    · exact Or.inr ⟨eq.symm, adj.symm, by rw [← eq, triangle_swap]; exact face⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => D.loopless.irrefl _ h.2.1)
    (fun h => D.loopless.irrefl _ h.2.1)⟩

/-- Specialization to all three-cliques of the graph. -/
abbrev normalMidpointGraph (D : SimpleGraph V) (S : Set V) :
    SimpleGraph (crossingEdges D S) :=
  normalMidpointGraphOn D S Set.univ

/-- Count only the crossings at the selected midpoints. -/
noncomputable def selectedCrossing (S : Set V) (A : Set (V × V)) (u v : V) : ℤ :=
  open Classical in
  if u ∈ S ∧ v ∉ S ∧ (u,v) ∈ A then -1
  else if v ∈ S ∧ u ∉ S ∧ (v,u) ∈ A then 1 else 0

/-- Selecting a union of components of the midpoint graph preserves
the zero signed sum on the boundary of every specified face. -/
theorem selectedCrossing_on_face {S : Set V} {faces : Set (Set V)} (A : Set (V × V))
    (constant : ∀ {p q : crossingEdges D S}, (normalMidpointGraphOn D S faces).Adj p q →
      (p.val ∈ A ↔ q.val ∈ A))
    {u v w : V} (uv : D.Adj u v) (vw : D.Adj v w) (wu : D.Adj w u)
    (face : {u,v,w} ∈ faces) :
    selectedCrossing S A u v + selectedCrossing S A v w + selectedCrossing S A w u = 0 := by
  classical
  have oneInside (x y z : V) (xy : D.Adj x y) (yz : D.Adj y z) (zx : D.Adj z x)
      (hx : x ∈ S) (hy : y ∉ S) (hz : z ∉ S) (cell : {x,y,z} ∈ faces) :
      selectedCrossing S A x y + selectedCrossing S A y z + selectedCrossing S A z x = 0 := by
    have same : (x,y) ∈ A ↔ (x,z) ∈ A :=
      constant (p := ⟨(x,y),xy,hx,hy⟩) (q := ⟨(x,z),zx.symm,hx,hz⟩)
        (Or.inl ⟨rfl,yz,cell⟩)
    by_cases has : (x,y) ∈ A
    · simp [selectedCrossing,hx,hy,hz,has,same.mp has]
    · have lacks : (x,z) ∉ A := fun h => has (same.mpr h)
      simp [selectedCrossing,hx,hy,hz,has,lacks]
  have oneOutside (x y z : V) (xy : D.Adj x y) (yz : D.Adj y z) (zx : D.Adj z x)
      (hx : x ∉ S) (hy : y ∈ S) (hz : z ∈ S) (cell : {x,y,z} ∈ faces) :
      selectedCrossing S A x y + selectedCrossing S A y z + selectedCrossing S A z x = 0 := by
    have same : (y,x) ∈ A ↔ (z,x) ∈ A :=
      constant (p := ⟨(y,x),xy.symm,hy,hx⟩) (q := ⟨(z,x),zx,hz,hx⟩)
        (Or.inr ⟨rfl,yz,cell⟩)
    by_cases has : (y,x) ∈ A
    · simp [selectedCrossing,hx,hy,hz,has,same.mp has]
    · have lacks : (z,x) ∉ A := fun h => has (same.mpr h)
      simp [selectedCrossing,hx,hy,hz,has,lacks]
  have rotate (x y z : ℤ) (h : y + z + x = 0) : x + y + z = 0 := by
    omega
  have face₁ : {v,w,u} ∈ faces := by rw [triangle_rotate]; exact face
  have face₂ : {w,u,v} ∈ faces := by rw [triangle_rotate]; exact face₁
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · by_cases hw : w ∈ S
      · simp [selectedCrossing,hu,hv,hw]
      · exact rotate _ _ _ (rotate _ _ _ (oneOutside w u v wu uv vw hw hu hv face₂))
    · by_cases hw : w ∈ S
      · exact rotate _ _ _ (oneOutside v w u vw wu uv hv hw hu face₁)
      · exact oneInside u v w uv vw wu hu hv hw face
  · by_cases hv : v ∈ S
    · by_cases hw : w ∈ S
      · exact oneOutside u v w uv vw wu hu hv hw face
      · exact rotate _ _ _ (oneInside v w u vw wu uv hv hw hu face₁)
    · by_cases hw : w ∈ S
      · exact rotate _ _ _ (rotate _ _ _ (oneInside w u v wu uv vw hw hu hv face₂))
      · simp [selectedCrossing,hu,hv,hw]

theorem selectedCrossing_triangle {S : Set V} (A : Set (V × V))
    (constant : ∀ {p q : crossingEdges D S}, (normalMidpointGraph D S).Adj p q →
      (p.val ∈ A ↔ q.val ∈ A))
    {u v w : V} (uv : D.Adj u v) (vw : D.Adj v w) (wu : D.Adj w u) :
    selectedCrossing S A u v + selectedCrossing S A v w + selectedCrossing S A w u = 0 :=
  selectedCrossing_on_face A constant uv vw wu (Set.mem_univ _)

/-- Crossed edges represented in one component of the midpoint graph. -/
def componentCrossingEdges {S : Set V} {H : SimpleGraph (crossingEdges D S)}
    (C : H.ConnectedComponent) :
    Set (V × V) :=
  Subtype.val '' C.supp

theorem mem_componentCrossingEdges_iff {S : Set V} {H : SimpleGraph (crossingEdges D S)}
    (C : H.ConnectedComponent) (p : crossingEdges D S) :
    p.val ∈ componentCrossingEdges C ↔ C = H.connectedComponentMk p := by
  constructor
  · rintro ⟨q,hq,eq⟩
    have same : q = p := Subtype.ext eq
    subst q
    exact ((C.mem_supp_iff p).mp hq).symm
  · intro eq
    exact ⟨p,(C.mem_supp_iff p).mpr eq.symm,rfl⟩

theorem componentCrossing_on_face {S : Set V} {faces : Set (Set V)}
    (C : (normalMidpointGraphOn D S faces).ConnectedComponent)
    {u v w : V} (uv : D.Adj u v) (vw : D.Adj v w) (wu : D.Adj w u)
    (face : {u,v,w} ∈ faces) :
    selectedCrossing S (componentCrossingEdges C) u v +
      selectedCrossing S (componentCrossingEdges C) v w +
      selectedCrossing S (componentCrossingEdges C) w u = 0 := by
  apply selectedCrossing_on_face _ _ uv vw wu face
  intro p q adj
  have same : (normalMidpointGraphOn D S faces).connectedComponentMk p =
      (normalMidpointGraphOn D S faces).connectedComponentMk q := Quot.sound adj.reachable
  rw [mem_componentCrossingEdges_iff _ p,mem_componentCrossingEdges_iff _ q,same]

theorem componentCrossing_triangle {S : Set V}
    (C : (normalMidpointGraph D S).ConnectedComponent)
    {u v w : V} (uv : D.Adj u v) (vw : D.Adj v w) (wu : D.Adj w u) :
    selectedCrossing S (componentCrossingEdges C) u v +
      selectedCrossing S (componentCrossingEdges C) v w +
      selectedCrossing S (componentCrossingEdges C) w u = 0 :=
  componentCrossing_on_face C uv vw wu (Set.mem_univ _)

/-- One component of any graph on the crossed midpoints accounts for a
nonzero part of the signed count on a walk with nonzero total count. -/
theorem FiniteCut.exists_crossing_component {S : Set V} (cut : FiniteCut D S)
    (H : SimpleGraph (crossingEdges D S))
    {u v : V} (p : D.Walk u v)
    (crosses : (p.darts.map (fun d => crossingNumber S d.fst d.snd)).sum ≠ 0) :
    ∃ C : H.ConnectedComponent,
      (p.darts.map (fun d => selectedCrossing S (componentCrossingEdges C) d.fst d.snd)).sum ≠ 0 := by
  classical
  let _ : Finite (crossingEdges D S) := cut.finite_crossingEdges.to_subtype
  let _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk (fun C => C.ind (fun x => ⟨x,rfl⟩))
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let signed (C : H.ConnectedComponent) (d : D.Dart) :=
    selectedCrossing S (componentCrossingEdges C) d.fst d.snd
  have edge (d : D.Dart) : (∑ C : H.ConnectedComponent, signed C d) =
      crossingNumber S d.fst d.snd := by
    by_cases hu : d.fst ∈ S
    · by_cases hv : d.snd ∈ S
      · simp [signed,selectedCrossing,crossingNumber,cutValue,hu,hv]
      · let x : crossingEdges D S := ⟨(d.fst,d.snd),d.adj,hu,hv⟩
        calc
          _ = ∑ C : H.ConnectedComponent, if C = H.connectedComponentMk x then (-1 : ℤ) else 0 := by
            apply Finset.sum_congr rfl
            intro C _
            have mem := mem_componentCrossingEdges_iff C x
            simp only [signed,selectedCrossing,hu,hv,not_true_eq_false,not_false_eq_true,
              true_and,false_and,ite_false]
            rw [show (d.fst,d.snd) ∈ componentCrossingEdges C ↔
              C = H.connectedComponentMk x from mem]
          _ = _ := by simp [crossingNumber,cutValue,hu,hv]
    · by_cases hv : d.snd ∈ S
      · let x : crossingEdges D S := ⟨(d.snd,d.fst),d.adj.symm,hv,hu⟩
        calc
          _ = ∑ C : H.ConnectedComponent, if C = H.connectedComponentMk x then (1 : ℤ) else 0 := by
            apply Finset.sum_congr rfl
            intro C _
            have mem := mem_componentCrossingEdges_iff C x
            simp only [signed,selectedCrossing,hu,hv,not_true_eq_false,not_false_eq_true,
              true_and,false_and,ite_false]
            rw [show (d.snd,d.fst) ∈ componentCrossingEdges C ↔
              C = H.connectedComponentMk x from mem]
          _ = _ := by simp [crossingNumber,cutValue,hu,hv]
      · simp [signed,selectedCrossing,crossingNumber,cutValue,hu,hv]
  have entire {a b : V} (q : D.Walk a b) :
      (q.darts.map (fun d => crossingNumber S d.fst d.snd)).sum =
        ∑ C : H.ConnectedComponent, (q.darts.map (signed C)).sum := by
    induction q with
    | nil => simp
    | @cons a b _ adj q ih =>
      simp only [Walk.darts_cons,List.map_cons,List.sum_cons]
      rw [← edge ⟨(a,b),adj⟩,ih,Finset.sum_add_distrib]
  by_contra! missing
  apply crosses
  rw [entire]
  have vanishes (C : H.ConnectedComponent) : (p.darts.map (signed C)).sum = 0 := missing C
  simp [vanishes]

/-- Specialization to the midpoint graph of the clique complex. -/
theorem FiniteCut.exists_midpoint_component_crossing {S : Set V} (cut : FiniteCut D S)
    {u v : V} (p : D.Walk u v)
    (crosses : (p.darts.map (fun d => crossingNumber S d.fst d.snd)).sum ≠ 0) :
    ∃ C : (normalMidpointGraph D S).ConnectedComponent,
      (p.darts.map (fun d => selectedCrossing S (componentCrossingEdges C) d.fst d.snd)).sum ≠ 0 :=
  cut.exists_crossing_component (normalMidpointGraph D S) p crosses

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.finite_mixed_triangles
#print axioms WellNestedWordProblem.GraphEnds.triangle_half_iff_segment
#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.finite_crossingEdges
#print axioms WellNestedWordProblem.GraphEnds.selectedCrossing_triangle
#print axioms WellNestedWordProblem.GraphEnds.componentCrossing_triangle
#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.exists_midpoint_component_crossing

import WNNormalPatternVertexLink
import WNVoltageIntegralCocycle

/-! The link of a lifted vertex in the incidence complex determines a
signed crossing on the lifted one-skeleton. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WNExternal.OpenAI.Polyhedron.Voltage (rightAct rightAct_mul rightAct_one)

variable {V G A : Type} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

private theorem neighbor_base_injective (x : V × A) :
    Function.Injective (fun y : (v.sheetGraph A).neighborSet x => y.val.1) := by
  intro a b same
  change a.val.1 = b.val.1 at same
  have ha := a.property.2
  have hb := b.property.2
  rw [same, hb] at ha
  exact Subtype.ext (Prod.ext same ha.symm)

private def directionEdge (x : V × A) (y : (v.sheetGraph A).neighborSet x) : LinkVertex v x :=
  let edge : Cell K 2 := ⟨{x.1,y.val.1},y.property.1.2,Finset.card_pair y.property.1.ne⟩
  let corner : edge.val := ⟨x.1,by simp [edge]⟩
  ⟨atSheet v edge corner x.2, ⟨corner.property, atSheet_root v edge corner x.2⟩⟩

private theorem directionEdge_base {x : V × A} (y : (v.sheetGraph A).neighborSet x) :
    (directionEdge x y).val.base.val = {x.1,y.val.1} := rfl

private theorem directionEdge_injective (x : V × A) : Function.Injective (directionEdge (v := v) x) := by
  intro y z eq
  apply neighbor_base_injective x
  have same : ({x.1,y.val.1} : Finset V) = {x.1,z.val.1} :=
    congrArg (fun e : LinkVertex v x => e.val.base.val) eq
  have inside : y.val.1 ∈ ({x.1,z.val.1} : Finset V) := by rw [← same]; simp
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp inside).resolve_left y.property.1.ne.symm)

private theorem directionEdge_surjective (x : V × A) : Function.Surjective (directionEdge (v := v) x) := by
  intro e
  obtain ⟨a,b,different,base⟩ := Finset.card_eq_two.mp e.val.base.property.2
  have hx := e.property.member
  rw [base, Finset.mem_insert, Finset.mem_singleton] at hx
  have other : ∃ j : V, x.1 ≠ j ∧ e.val.base.val = {x.1,j} := by
    rcases hx with hx | hx
    · exact ⟨b,hx.trans_ne different,by rw [base,hx]⟩
    · exact ⟨a,hx.trans_ne different.symm,by rw [base,hx,Finset.pair_comm]⟩
  obtain ⟨j, ne, pair⟩ := other
  have hj : j ∈ e.val.base.val := by rw [pair]; simp
  let t := e.val.sheet ⟨j,hj⟩
  have follows : rightAct (v.value x.1 j) x.2 = t := by
    have agree := e.val.coherent ⟨x.1,e.property.member⟩ ⟨j,hj⟩
    rw [e.property.sheet] at agree
    exact agree.symm
  let y : (v.sheetGraph A).neighborSet x :=
    ⟨(j,t),⟨ne,pair ▸ e.val.base.property.1⟩,follows⟩
  refine ⟨y, Subtype.ext ?_⟩
  exact eq_of_base_and_sheet (Subtype.ext (pair.symm : {x.1,j} = e.val.base.val))
    (directionEdge x y).property.member e.property.member
    ((directionEdge x y).property.sheet.trans e.property.sheet.symm)

/-- The neighbors of a lifted vertex correspond to the lifted edges through it. -/
noncomputable def neighborEquivLink (x : V × A) :
    (v.sheetGraph A).neighborSet x ≃ LinkVertex v x :=
  Equiv.ofBijective (directionEdge x) ⟨directionEdge_injective x,directionEdge_surjective x⟩

private theorem base_eq_pair {e : LiftedCell v A 2} {x y : V × A}
    (ex : e.HasVertex x) (ey : e.HasVertex y) (different : x.1 ≠ y.1) :
    e.base.val = {x.1,y.1} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨ex.member,Finset.singleton_subset_iff.mpr ey.member⟩
  · rw [Finset.card_pair different,e.base.property.2]

private theorem eq_of_hasVertex_same_base {e : LiftedCell v A 2} {x y : V × A}
    (ex : e.HasVertex x) (ey : e.HasVertex y) (base : x.1 = y.1) : x = y := by
  apply Prod.ext base
  exact ex.sheet.symm.trans ((congrArg e.sheet (Subtype.ext base)).trans ey.sheet)

theorem eq_end_of_hasVertex {e : LiftedCell v A 2} {x y z : V × A}
    (ex : e.HasVertex x) (ey : e.HasVertex y) (ez : e.HasVertex z)
    (different : x.1 ≠ y.1) : z = x ∨ z = y := by
  have member := ez.member
  rw [base_eq_pair ex ey different, Finset.mem_insert, Finset.mem_singleton] at member
  exact member.imp (eq_of_hasVertex_same_base ez ex) (eq_of_hasVertex_same_base ez ey)

theorem neighborEquivLink_eq_edge_iff {x y : V × A} (xy : (v.sheetGraph A).Adj x y)
    (e : LiftedCell v A 2) :
    (neighborEquivLink x ⟨y,xy⟩).val = e ↔ e.HasVertex x ∧ e.HasVertex y := by
  let d := neighborEquivLink x ⟨y,xy⟩
  have endVertex : d.val.HasVertex y :=
    ⟨by change y.1 ∈ ({x.1,y.1} : Finset V); simp,xy.2⟩
  change d.val = e ↔ _
  refine ⟨fun eq => ⟨eq ▸ d.property,eq ▸ endVertex⟩, fun ⟨ex,ey⟩ => ?_⟩
  exact eq_of_base_and_sheet
    (Subtype.ext ((base_eq_pair d.property endVertex xy.1.ne).trans (base_eq_pair ex ey xy.1.ne).symm))
    d.property.member ex.member (d.property.sheet.trans ex.sheet.symm)

private theorem directionEdge_adj {x : V × A} (y z : (v.sheetGraph A).neighborSet x) :
    (linkGraph v x).Adj (directionEdge x y) (directionEdge x z) ↔
      y.val.1 ≠ z.val.1 ∧ {x.1,y.val.1,z.val.1} ∈ K.faces := by
  constructor
  · rintro ⟨ne, f, yf, zf⟩
    refine ⟨fun same => ne (congrArg (directionEdge x) (neighbor_base_injective x same)), ?_⟩
    apply (K.isRelLowerSet_faces f.base.property.1).2 _ (by simp)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact yf.base_subset (directionEdge x y).property.member
    · exact yf.base_subset (by rw [directionEdge_base]; simp)
    · exact zf.base_subset (by rw [directionEdge_base]; simp)
  · rintro ⟨ne, face⟩
    let cell : Cell K 3 := ⟨{x.1,y.val.1,z.val.1},face, by
      rw [Finset.card_insert_of_notMem (by simp [y.property.1.ne,z.property.1.ne]),
        Finset.card_pair ne]⟩
    let f := atSheet v cell ⟨x.1,by simp [cell]⟩ x.2
    have inFace (w : (v.sheetGraph A).neighborSet x)
        (inside : w.val.1 ∈ cell.val) : (directionEdge x w).val.Incidence f := by
      refine ⟨?_, fun _ => rfl⟩
      rw [directionEdge_base]
      exact Finset.insert_subset_iff.mpr ⟨by simp [f,atSheet,cell],Finset.singleton_subset_iff.mpr inside⟩
    refine ⟨fun eq => ne (congrArg (fun w : (v.sheetGraph A).neighborSet x => w.val.1)
      (directionEdge_injective x eq)), f, inFace y (by simp [cell]), inFace z (by simp [cell])⟩

theorem neighborEquivLink_adj {x : V × A} (y z : (v.sheetGraph A).neighborSet x) :
    (linkGraph v x).Adj (neighborEquivLink x y) (neighborEquivLink x z) ↔
      y.val.1 ≠ z.val.1 ∧ {x.1,y.val.1,z.val.1} ∈ K.faces :=
  directionEdge_adj y z

private theorem third_edge {x y z : V × A}
    (xy : (v.sheetGraph A).Adj x y) (xz : (v.sheetGraph A).Adj x z)
    (different : y.1 ≠ z.1) (face : {x.1,y.1,z.1} ∈ K.faces) : (v.sheetGraph A).Adj y z := by
  refine ⟨⟨different, ?_⟩, ?_⟩
  · apply (K.isRelLowerSet_faces face).2 _ (by simp)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  · rw [← xy.2, ← xz.2, ← rightAct_mul, v.triangle x.1 y.1 z.1 face]

private theorem neighbor_outside {x : V × A} (y : (v.sheetGraph A).neighborSet x) :
    y.val ∉ ({x} : Set (V × A)) := by
  have adj : (v.sheetGraph A).Adj x y.val := y.property
  exact fun same => adj.ne (Set.mem_singleton_iff.mp same).symm

/-- The opposite directions of a link edge are joined by the third side of
its lifted triangle, which avoids the vertex being linked. -/
noncomputable def linkToPunctured (x : V × A) :
    linkGraph v x →g (v.sheetGraph A).induce ({x} : Set (V × A))ᶜ where
  toFun e := let y := (neighborEquivLink x).symm e
             ⟨y.val,neighbor_outside y⟩
  map_rel' := by
    intro e f edge
    let y := (neighborEquivLink x).symm e
    let z := (neighborEquivLink x).symm f
    have adj : (linkGraph v x).Adj (neighborEquivLink x y) (neighborEquivLink x z) := by
      simpa only [y,z,Equiv.apply_symm_apply] using edge
    obtain ⟨different, face⟩ := (neighborEquivLink_adj y z).mp adj
    exact third_edge y.property z.property different face

/-- The vertices at the far ends of the lifted edges in a link component. -/
def linkDirections {x : V × A} (C : (linkGraph v x).ConnectedComponent) : Set (V × A) :=
  {y | ∃ xy : (v.sheetGraph A).Adj x y, neighborEquivLink x ⟨y,xy⟩ ∈ C.supp}

theorem mem_linkDirections {x y : V × A} (C : (linkGraph v x).ConnectedComponent)
    (xy : (v.sheetGraph A).Adj x y) :
    y ∈ linkDirections C ↔ neighborEquivLink x ⟨y,xy⟩ ∈ C.supp :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨xy,h⟩⟩

theorem exists_linkDirection {x : V × A} (C : (linkGraph v x).ConnectedComponent) :
    ∃ y, (v.sheetGraph A).Adj x y ∧ y ∈ linkDirections C := by
  obtain ⟨e,he⟩ := C.nonempty_supp
  let y := (neighborEquivLink x).symm e
  exact ⟨y.val, y.property, (mem_linkDirections C y.property).mpr (by
    change neighborEquivLink x y ∈ C.supp
    simpa only [y, Equiv.apply_symm_apply] using he)⟩

/-- Every direction in a connected link belongs to the same component of the
punctured one-skeleton. -/
theorem linkDirections_subset_punctured {x y : V × A} (C : (linkGraph v x).ConnectedComponent)
    (xy : (v.sheetGraph A).Adj x y) (hy : y ∈ linkDirections C) :
    linkDirections C ⊆ ((v.sheetGraph A).componentComplMk
      (show y ∉ ({x} : Set (V × A)) from fun eq => xy.ne (Set.mem_singleton_iff.mp eq).symm)).supp := by
  rintro z ⟨xz,hz⟩
  have same := ((ConnectedComponent.mem_supp_iff _ _).mp hz).trans
    ((ConnectedComponent.mem_supp_iff _ _).mp ((mem_linkDirections C xy).mp hy)).symm
  have walk := (ConnectedComponent.eq.mp same).map (linkToPunctured x)
  have points (w : (v.sheetGraph A).neighborSet x) :
      linkToPunctured x (neighborEquivLink x w) = ⟨w.val,neighbor_outside w⟩ := by
    apply Subtype.ext
    exact congrArg (fun y : (v.sheetGraph A).neighborSet x => y.val)
      ((neighborEquivLink x).symm_apply_apply w)
  rw [points ⟨z,xz⟩,points ⟨y,xy⟩] at walk
  exact ⟨_,ConnectedComponent.eq.mpr walk⟩

private theorem linkDirections_same_value {x y z : V × A}
    (C : (linkGraph v x).ConnectedComponent) (xy : (v.sheetGraph A).Adj x y)
    (xz : (v.sheetGraph A).Adj x z) (ne : y.1 ≠ z.1) (face : {x.1,y.1,z.1} ∈ K.faces) :
    cutValue (linkDirections C) y = cutValue (linkDirections C) z := by
  have adj := (neighborEquivLink_adj ⟨y,xy⟩ ⟨z,xz⟩).mpr ⟨ne,face⟩
  have side := C.mem_supp_congr_adj adj
  have same := (mem_linkDirections C xy).trans (side.trans (mem_linkDirections C xz).symm)
  by_cases hy : y ∈ linkDirections C
  · simp [cutValue,hy,same.mp hy]
  · have hz : z ∉ linkDirections C := fun h => hy (same.mpr h)
    simp [cutValue,hy,hz]

private theorem triangle_linkCrossing {x u y z : V × A} (C : (linkGraph v x).ConnectedComponent)
    (uy : (v.sheetGraph A).Adj u y) (uz : (v.sheetGraph A).Adj u z)
    (yz : (v.sheetGraph A).Adj y z) (face : {u.1,y.1,z.1} ∈ K.faces) :
    linkCrossing x (linkDirections C) u y + linkCrossing x (linkDirections C) y z =
      linkCrossing x (linkDirections C) u z := by
  let T := linkDirections C
  have atApex {u y z : V × A} (corner : u = x)
      (uy : (v.sheetGraph A).Adj u y) (uz : (v.sheetGraph A).Adj u z)
      (ne : y.1 ≠ z.1) (face : {u.1,y.1,z.1} ∈ K.faces) :
      linkCrossing x T u y + linkCrossing x T y z = linkCrossing x T u z := by
    subst u
    simp [linkCrossing, uy.ne.symm, uz.ne.symm, show cutValue T y = cutValue T z from
      linkDirections_same_value C uy uz ne face]
  by_cases hu : u = x
  · exact atApex hu uy uz yz.1.ne face
  by_cases hy : y = x
  · have rotate : {y.1,z.1,u.1} ∈ K.faces := by
      rwa [show ({y.1,z.1,u.1} : Finset V) = {u.1,y.1,z.1} by
        ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    have balance := atApex hy yz uy.symm uz.1.ne.symm rotate
    have rev₁ := linkCrossing_symm x T u y
    have rev₂ := linkCrossing_symm x T u z
    change linkCrossing x T u y + linkCrossing x T y z = linkCrossing x T u z
    omega
  by_cases hz : z = x
  · have rotate : {z.1,u.1,y.1} ∈ K.faces := by
      rwa [show ({z.1,u.1,y.1} : Finset V) = {u.1,y.1,z.1} by
        ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    have balance := atApex hz uz.symm yz.symm uy.1.ne rotate
    have rev₁ := linkCrossing_symm x T u z
    have rev₂ := linkCrossing_symm x T y z
    change linkCrossing x T u y + linkCrossing x T y z = linkCrossing x T u z
    omega
  simp [linkCrossing,hu,hy,hz]

/-- Each connected link component gives a cocycle on lifted triangles. -/
noncomputable def linkCocycle {x : V × A} (C : (linkGraph v x).ConnectedComponent) :
    v.IntegralCocycle A where
  value := linkCrossing x (linkDirections C)
  triangle := by
    intro i j k face s
    by_cases hi : i = j
    · subst j
      simp [v.self,rightAct_one,linkCrossing_diag]
    by_cases hj : j = k
    · subst k
      simp [linkCrossing_diag]
    by_cases hk : i = k
    · subst k
      simp [v.self,rightAct_one,linkCrossing_diag,linkCrossing_symm x (linkDirections C)
        (i,s) (j,rightAct (v.value i j) s)]
    have subface {a b : V} (ha : a ∈ ({i,j,k} : Finset V)) (hb : b ∈ ({i,j,k} : Finset V)) :
        {a,b} ∈ K.faces := by
      apply (K.isRelLowerSet_faces face).2 _ (by simp)
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ha
      · obtain rfl := Finset.mem_singleton.mp hp
        exact hb
    have ij : (v.sheetGraph A).Adj (i,s) (j,rightAct (v.value i j) s) :=
      ⟨⟨hi,subface (by simp) (by simp)⟩,rfl⟩
    have ik : (v.sheetGraph A).Adj (i,s) (k,rightAct (v.value i k) s) :=
      ⟨⟨hk,subface (by simp) (by simp)⟩,rfl⟩
    exact triangle_linkCrossing C ij ik (third_edge ij ik hj face) face

section SimplyConnected

variable [Fintype V] [TopologicalSpace A] [DiscreteTopology A]

/-- On a simply connected cover with at most one end, the signed crossing
of a link component, with any integer multiplicity, has a compact potential. -/
theorem linkCrossing_finitePotential_of_simplyConnected
    [SimplyConnectedSpace (v.TotalSpace (A := A))]
    (connected : (v.sheetGraph A).Preconnected)
    (oneEnd : Subsingleton (v.sheetGraph A).end) {x : V × A}
    (C : (linkGraph v x).ConnectedComponent) (k : ℤ) :
    ∃ height : V × A → ℤ, {a | height a ≠ 0}.Finite ∧
      ∀ ⦃a b⦄, (v.sheetGraph A).Adj a b →
        k * linkCrossing x (linkDirections C) a b = height b - height a := by
  let _ : (v.sheetGraph A).LocallyFinite := fun x =>
    ((Set.finite_range (fun j : V => (j,rightAct (v.value x.1 j) x.2))).subset
      (fun y edge => ⟨y.1,Prod.ext rfl edge.2⟩)).fintype
  obtain ⟨y, xy, direction⟩ := exists_linkDirection C
  have outside : y ∉ ({x} : Set (V × A)) := fun eq => xy.ne (Set.mem_singleton_iff.mp eq).symm
  exact WellNestedWordProblem.GraphEnds.linkCrossing_finite_potential connected oneEnd xy direction
    (fun q => (linkCocycle C).walkIntegral_loop q) ((v.sheetGraph A).componentComplMk outside)
    ((v.sheetGraph A).componentComplMk_mem outside) (linkDirections_subset_punctured C xy direction) k

end SimplyConnected

end WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

#print axioms WellNestedWordProblem.Geometry.NormalPattern.LiftedCell.neighborEquivLink_adj
#print axioms WellNestedWordProblem.Geometry.NormalPattern.LiftedCell.linkDirections_subset_punctured
#print axioms WellNestedWordProblem.Geometry.NormalPattern.LiftedCell.linkCrossing_finitePotential_of_simplyConnected

import WNGeometrySchreierFiniteCuts
import WNGeometryMultibandHalfspaces

/-! Beyond a finite Schreier obstacle, the component containing a
projected geodesic ray is locally constant in its nonpolar direction.
Every infinite component is realized by such a ray. -/

namespace WellNestedWordProblem.Geometry.Schreier

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Walls.Product Set SimpleGraph
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {G T : Type} [GroupLaw G] {ev : T → G} (m : Marking ev)

def cosetRadius (g : G) (x : Vertex g) : ℕ := (wordDistance m).d 1 (normal m g x)

private theorem cosetRadius_le_dist_to_power (g : G) (x : G) (j : ℤ) :
    cosetRadius m g (vertex g x) ≤ (wordDistance m).d (g^j) x := by
  have same : vertex g x = vertex g ((g^j)⁻¹*x) :=
    (same_coset g _ _).mpr ⟨-j,by rw [zpow_neg]⟩
  have shortest := minimal m g _ ((g^j)⁻¹*x) same.symm
  have shift := translated m (g^j)⁻¹ (g^j) x
  rw [inv_mul_cancel] at shift
  exact shortest.trans shift.le

private theorem cosetRadius_le_add (g x y : G) :
    cosetRadius m g (vertex g x) ≤ cosetRadius m g (vertex g y) + (wordDistance m).d x y := by
  let v := vertex g y
  obtain ⟨j,equal⟩ := (same_coset g (normal m g v) y).mp (normal_coset m g v)
  have length_y : (wordDistance m).d (g^j) y = cosetRadius m g v := by
    rw [equal]
    simpa [cosetRadius] using translated m (g^j) 1 (normal m g v)
  rw [← length_y,(wordDistance m).symm x y]
  exact (cosetRadius_le_dist_to_power m g x j).trans ((wordDistance m).triangle (g^j) y x)

private theorem projected_step (g : G) {u v : G} (adj : (wordDistance m).d u v = 1) :
    vertex g u = vertex g v ∨ (graph m g).Adj (vertex g u) (vertex g v) := by
  by_cases same : vertex g u = vertex g v
  · exact Or.inl same
  · obtain ⟨t,h⟩ := OrdinaryHyperbolicity.edge m u v adj
    exact Or.inr ⟨same,u,v,rfl,rfl,t,h.symm⟩

private def obstacleRadius (g : G) (F : Finset (Vertex g)) : ℕ := F.sup (cosetRadius m g)

private theorem outside_of_radius {g : G} {F : Finset (Vertex g)} {v : Vertex g}
    (deep : obstacleRadius m g F < cosetRadius m g v) : v ∉ F :=
  fun hit => deep.not_ge (Finset.le_sup (f := cosetRadius m g) hit)

private theorem component_eq_of_close_vertices (g : G) (F : Finset (Vertex g))
    {x y : G} {L : ℕ}
    (deep : obstacleRadius m g F + L < cosetRadius m g (vertex g x))
    (near : (wordDistance m).d x y ≤ L) :
    ∃ (hx : vertex g x ∉ F) (hy : vertex g y ∉ F),
      (graph m g).componentComplMk hx = (graph m g).componentComplMk hy := by
  obtain ⟨a,ax,ay,length⟩ := OrdinaryHyperbolicity.geodesic m x y
  let proj (i : ℕ) := vertex g (a.v i)
  have safe (i : ℕ) (hi : i ≤ a.n) : proj i ∉ F := by
    apply outside_of_radius m
    have short := cosetRadius_le_add m g x (a.v i)
    have segment : (wordDistance m).d x (a.v i) = i := by rw [← ax,a.from_first i hi]
    rw [segment] at short
    change obstacleRadius m g F < cosetRadius m g (vertex g (a.v i))
    omega
  have eq := componentComplMk_eq_along (D := graph m g) F (r := proj) (Nat.zero_le a.n)
    (fun i _ hi => safe i hi) (fun i _ hi => by
      apply projected_step m
      rw [a.iso i (i+1) (Nat.le_succ _) hi]
      omega)
  change ∃ hx : vertex g x ∉ F, ∃ hy : vertex g y ∉ F,
    (graph m g).componentComplMk hx = (graph m g).componentComplMk hy
  have hx : proj 0 = vertex g x := congrArg (vertex g) ax
  have hy : proj a.n = vertex g y := congrArg (vertex g) ay
  exact ⟨hx ▸ safe 0 (Nat.zero_le _),hy ▸ safe a.n le_rfl,by simpa only [hx,hy] using eq⟩

private theorem radius_of_projected_ray {g : G} {s : Boundary (wordDistance m) (1 : G)} {B : ℕ}
    (bounded : ∀ i : ℕ, ∀ j : ℤ, (wordDistance m).d (g^j) ((repr s).pt i) ≤ i →
      (wordDistance m).d 1 (g^j) ≤ B) (i : ℕ) :
    i ≤ B + cosetRadius m g (vertex g ((repr s).pt i)) := by
  let O := wordDistance m
  let x := (repr s).pt i
  let u := vertex g x
  let y := normal m g u
  obtain ⟨j,aligned⟩ := (same_coset g y x).mp (normal_coset m g u)
  have radius : O.d 1 x = i := (repr s).rad i
  have short : O.d 1 y ≤ i := (minimal m g u x rfl).trans radius.le
  have dist : O.d (g^j) x = O.d 1 y := by
    rw [aligned]
    simpa using translated m (g^j) 1 y
  have limit := bounded i j (dist.le.trans short)
  have triangle := O.triangle 1 (g^j) x
  rw [radius,dist] at triangle
  exact triangle.trans (Nat.add_le_add_right limit _)

variable (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
variable {g : G} {p q : Boundary (wordDistance m) (1 : G)}
variable (pos : Shadows m (repr p) (fun n => g^n)) (neg : Shadows m (repr q) (fun n => g⁻¹^n))

abbrev puncturedBoundary (p q : Boundary (wordDistance m) (1 : G)) :
    Set (Boundary (wordDistance m) (1 : G)) := ({p,q} : Set _)ᶜ

private theorem nonpolar (s : puncturedBoundary m p q) : s.val ≠ p ∧ s.val ≠ q := by
  have h : s.val ∉ ({p,q} : Set _) := s.property
  exact not_or.mp (by simpa only [mem_insert_iff,mem_singleton_iff] using h)

include hyp pos neg

/-- The projection of a nonpolar ordinary geodesic ray is proper in the
ordinary Schreier graph. -/
def projectBoundaryPath (s : puncturedBoundary m p q) : ProperPath (graph m g) where
  atV i := vertex g ((repr s.val).pt i)
  step i := by
    apply projected_step m
    rw [(repr s.val).iso i (i+1) (Nat.le_succ _)]
    omega
  escape F := by
    obtain ⟨B,bound⟩ := projected_ray m C hyp (nonpolar m s).1 (nonpolar m s).2 pos neg
    refine ⟨obstacleRadius m g F + B + 1,fun i hi => outside_of_radius m ?_⟩
    have radius := radius_of_projected_ray m bound i
    change obstacleRadius m g F < cosetRadius m g (vertex g ((repr s.val).pt i))
    omega

/-- Eventual component of a nonpolar ray outside a fixed finite
Schreier obstacle. -/
def projectBoundaryComponent (F : Finset (Vertex g)) (s : puncturedBoundary m p q) :
    (graph m g).ComponentCompl F :=
  (projectBoundaryPath m C hyp pos neg s).toEnd.val (Opposite.op F)

private theorem projectBoundaryComponent_at (F : Finset (Vertex g)) (s : puncturedBoundary m p q) {B n : ℕ}
    (bound : ∀ i : ℕ, ∀ j : ℤ, (wordDistance m).d (g^j) ((repr s.val).pt i) ≤ i →
      (wordDistance m).d 1 (g^j) ≤ B)
    (far : obstacleRadius m g F + B < n) :
    ∃ hx : vertex g ((repr s.val).pt n) ∉ F,
      projectBoundaryComponent m C hyp pos neg F s = (graph m g).componentComplMk hx := by
  have tail : ∀ i, n ≤ i → (projectBoundaryPath m C hyp pos neg s).atV i ∉ F := by
    intro i hi
    apply outside_of_radius m
    have rad := radius_of_projected_ray m bound i
    change obstacleRadius m g F < cosetRadius m g (vertex g ((repr s.val).pt i))
    omega
  exact ⟨tail n le_rfl,(projectBoundaryPath m C hyp pos neg s).toEnd_component_of_tail F n tail⟩

/-- A boundary direction has a cone on which its eventual Schreier
component is constant. -/
theorem projectBoundaryComponent_locally_constant (F : Finset (Vertex g)) (s : puncturedBoundary m p q) :
    ∃ k : ℕ, ∀ t : Boundary (wordDistance m) (1 : G), Close s.val t k →
      ∃ ht : t ∈ puncturedBoundary m p q, projectBoundaryComponent m C hyp pos neg F ⟨t,ht⟩ =
        projectBoundaryComponent m C hyp pos neg F s := by
  let X := Boundary (wordDistance m) (1 : G)
  let _ : T2Space X := hausdorff_boundary m C hyp
  obtain ⟨r,hr⟩ := (isClosed_singleton.isOpen_compl (s := ({s.val} : Set X))) p (nonpolar m s).1.symm
  obtain ⟨t,ht⟩ := (isClosed_singleton.isOpen_compl (s := ({s.val} : Set X))) q (nonpolar m s).2.symm
  let d := max r t + C
  have away {z : X} (close : Close s.val z d) : ¬ Close p z d ∧ ¬ Close q z d := by
    have back := close_symm close
    refine ⟨fun near => hr s.val (both_mono (Nat.le_max_left _ _)
      (both_comp C hyp 1 (max r t) near back)) rfl,
      fun near => ht s.val (both_mono (Nat.le_max_right _ _)
        (both_comp C hyp 1 (max r t) near back)) rfl⟩
  obtain ⟨B,proj⟩ := projected_ray_of_not_close m C hyp pos neg d
  let n := max d (obstacleRadius m g F + B + 2*C + 1)
  refine ⟨n,fun z close => ?_⟩
  have sep := away (both_mono (Nat.le_max_left _ _) close)
  have here := away (close_self s.val d)
  have inY : z ∈ puncturedBoundary m p q := by
    simp only [puncturedBoundary,mem_compl_iff,mem_insert_iff,mem_singleton_iff]
    rintro (eq|eq)
    · exact sep.1 (by rw [eq]; exact close_self p d)
    · exact sep.2 (by rw [eq]; exact close_self q d)
  have source := proj s.val here.1 here.2
  have towards := proj z sep.1 sep.2
  have bound := radius_of_projected_ray m source n
  have large : obstacleRadius m g F + B + 2*C + 1 ≤ n := Nat.le_max_right _ _
  have deep : obstacleRadius m g F + 2*C < cosetRadius m g (vertex g ((repr s.val).pt n)) := by omega
  have near := synchronized C hyp (repr s.val) (repr z) n close
  obtain ⟨_,_,same⟩ := component_eq_of_close_vertices m g F deep near
  obtain ⟨_,first⟩ := projectBoundaryComponent_at m C hyp pos neg F s source (by omega : _ < n)
  obtain ⟨_,second⟩ := projectBoundaryComponent_at m C hyp pos neg F ⟨z,inY⟩ towards (by omega : _ < n)
  exact ⟨inY,second.trans (same.symm.trans first.symm)⟩

/-- The inverse image of any set of Schreier components is open in the
punctured boundary. -/
theorem isOpen_preimage_projectBoundaryComponent (F : Finset (Vertex g))
    (components : Set ((graph m g).ComponentCompl F)) :
    IsOpen (projectBoundaryComponent m C hyp pos neg F ⁻¹' components) := by
  let Y := puncturedBoundary m p q
  let U := {s | ∃ hs : s ∈ Y, projectBoundaryComponent m C hyp pos neg F ⟨s,hs⟩ ∈ components}
  have opened : IsOpen U := by
    rintro s ⟨hs,member⟩
    obtain ⟨k,near⟩ := projectBoundaryComponent_locally_constant m C hyp pos neg F ⟨s,hs⟩
    refine ⟨k,fun t close => ?_⟩
    obtain ⟨ht,eq⟩ := near t close
    exact ⟨ht,eq.symm ▸ member⟩
  have preimage : Subtype.val ⁻¹' U = projectBoundaryComponent m C hyp pos neg F ⁻¹' components := by
    ext s
    change (∃ hs : s.val ∈ Y, projectBoundaryComponent m C hyp pos neg F ⟨s.val,hs⟩ ∈ components) ↔
      projectBoundaryComponent m C hyp pos neg F s ∈ components
    exact ⟨fun ⟨_,member⟩ => member,fun member => ⟨s.property,member⟩⟩
  rw [← preimage]
  exact opened.preimage continuous_subtype_val

theorem projectBoundaryComponent_eq_of_connectedComponentIn_eq (F : Finset (Vertex g))
    (s t : puncturedBoundary m p q)
    (eq : connectedComponentIn (puncturedBoundary m p q) s.val =
      connectedComponentIn (puncturedBoundary m p q) t.val) :
    projectBoundaryComponent m C hyp pos neg F s = projectBoundaryComponent m C hyp pos neg F t := by
  let colour := projectBoundaryComponent m C hyp pos neg F
  let fiber := colour ⁻¹' ({colour s} : Set _)
  have cl : IsClopen fiber := by
    refine ⟨?_,isOpen_preimage_projectBoundaryComponent m C hyp pos neg F _⟩
    apply isOpen_compl_iff.mp
    exact isOpen_preimage_projectBoundaryComponent m C hyp pos neg F ({colour s} : Set _)ᶜ
  have hit : t.val ∈ connectedComponentIn (puncturedBoundary m p q) s.val :=
    eq.symm ▸ mem_connectedComponentIn t.property
  rw [connectedComponentIn_eq_image s.property] at hit
  obtain ⟨u,component,same⟩ := hit
  have us : u = t := Subtype.ext same
  have smem : s ∈ fiber := rfl
  have tmem := cl.connectedComponent_subset smem (us ▸ component)
  exact (show colour t = colour s from tmem).symm

variable (inj : Function.Injective (fun z : ℤ => g^z))

include inj in
/-- Every infinite component outside a finite Schreier obstacle is the
eventual component of a projected nonpolar boundary ray. -/
theorem projectBoundaryComponent_hits_infinite (F : Finset (Vertex g))
    (U : (graph m g).ComponentCompl F) (large : U.supp.Infinite) :
    ∃ s : puncturedBoundary m p q, projectBoundaryComponent m C hyp pos neg F s = U := by
  classical
  let O := wordDistance m
  have unbounded : Unbounded m := by
    intro R
    obtain ⟨i,h⟩ := powers_diverge m inj R
    exact ⟨g^i,h i le_rfl⟩
  choose σ visible using visual m C hyp unbounded
  let Q := 4*C
  obtain ⟨N,away⟩ := visual_directions_away_from_poles m C hyp inj pos neg σ Q visible
  obtain ⟨B,proj⟩ := projected_ray_of_not_close m C hyp pos neg N
  let top := max N (obstacleRadius m g F + B + Q + 1)
  obtain ⟨u,member,out⟩ := (large.sdiff (finite_ball m g top)).nonempty
  let x := normal m g u
  let n := O.d 1 x
  let s := σ x
  have high : top < n := lt_of_not_ge out
  have desired : obstacleRadius m g F + B + Q + 1 ≤ n := (Nat.le_max_right _ _).trans high.le
  have sep : ¬ Close p s N ∧ ¬ Close q s N := away u ((Nat.le_max_left _ _).trans high.le)
  have hs : s ∈ puncturedBoundary m p q := by
    simp only [puncturedBoundary,mem_compl_iff,mem_insert_iff,mem_singleton_iff]
    rintro (eq|eq)
    · exact sep.1 (by rw [eq]; exact close_self p N)
    · exact sep.2 (by rw [eq]; exact close_self q N)
  obtain ⟨_,arrive⟩ := projectBoundaryComponent_at m C hyp pos neg F ⟨s,hs⟩ (proj s sep.1 sep.2)
    (by omega : _ < n)
  have start : vertex g x = u := normal_coset m g u
  have deep : obstacleRadius m g F + Q < cosetRadius m g (vertex g x) := by
    rw [start]
    change obstacleRadius m g F + Q < n
    omega
  obtain ⟨hx,_,eq⟩ := component_eq_of_close_vertices m g F deep (visible x)
  have inU : (graph m g).componentComplMk hx = U := by
    obtain ⟨safe,inU⟩ := (SimpleGraph.ComponentCompl.mem_supp_iff).mp member
    simpa only [start] using inU
  exact ⟨⟨s,hs⟩,arrive.trans (eq.symm.trans inU)⟩

include inj in
/-- Three infinite Schreier components give three different connected
components of the punctured ordinary boundary. -/
theorem threeComponents_of_three_infinite_schreier_components (F : Finset (Vertex g))
    (components : Fin 3 → (graph m g).ComponentCompl F) (distinct : Function.Injective components)
    (large : ∀ i, (components i).supp.Infinite) : ThreeComponents p q := by
  choose s realized using
    fun i => projectBoundaryComponent_hits_infinite m C hyp pos neg inj F (components i) (large i)
  have apart {i j : Fin 3} (ne : i ≠ j) :
      connectedComponentIn (puncturedBoundary m p q) (s i).val ≠
        connectedComponentIn (puncturedBoundary m p q) (s j).val := by
    intro eq
    have same := projectBoundaryComponent_eq_of_connectedComponentIn_eq m C hyp pos neg F (s i) (s j) eq
    exact ne (distinct ((realized i).symm.trans (same.trans (realized j))))
  exact ⟨(s 0).val,(s 1).val,(s 2).val,(s 0).property,(s 1).property,(s 2).property,
    apart (by decide),apart (by decide),apart (by decide)⟩

end

end WellNestedWordProblem.Geometry.Schreier

#print axioms WellNestedWordProblem.Geometry.Schreier.projectBoundaryComponent_locally_constant
#print axioms WellNestedWordProblem.Geometry.Schreier.projectBoundaryComponent_hits_infinite
#print axioms WellNestedWordProblem.Geometry.Schreier.threeComponents_of_three_infinite_schreier_components

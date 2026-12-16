import WNGeometryWallOrbits
import WNGeometryOrdinaryHyperbolicity

/-! The actual translated complementary sides form a discrete wallspace:
there are only finitely many distinct oriented sides separating any
prescribed pair of vertices. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Layers (Edge)
open MullerSchupp.PathGrowth (SubgroupPredicate)
variable {G T:Type} [GroupLaw G] {ev:T→G}
attribute [local instance] Electric.Combing.toGroup

def shifted (g:G) (U:Set G) : Set G := fun x=>g⁻¹*x∈U

def orbits (seeds:List (Set G)) : Set (Set G) := fun U=>
  ∃A∈seeds,∃g:G,U=shifted g A ∨ U=(shifted g A)ᶜ

theorem shift_orbit (seeds:List (Set G)) (z:G) {U:Set G} (member:U∈orbits seeds) :
    shifted z U∈orbits seeds := by
  obtain ⟨B,hB,g,split⟩ := member
  refine ⟨B,hB,z*g,?_⟩
  rcases split with rfl|rfl
  · left; ext x; change g⁻¹*(z⁻¹*x)∈B ↔ (z*g)⁻¹*x∈B; simp [mul_assoc]
  · right; ext x; change g⁻¹*(z⁻¹*x)∉B ↔ (z*g)⁻¹*x∉B; simp [mul_assoc]

def changes (x y:G) (U:Set G) := ¬ (x∈U ↔ y∈U)

private theorem finite_steps (m:Marking ev) (family:Set (Set G))
    (each:∀x y,Edge ev x y → {U | U∈family ∧ changes x y U}.Finite) (x y:G) :
    {U | U∈family ∧ changes x y U}.Finite := by
  have along (x:G) (w:List T) : {U | U∈family ∧ changes x (x*MullerSchupp.GrammarDifferences.read ev w) U}.Finite := by
    induction w generalizing x with
    | nil =>
      have eq : x*MullerSchupp.GrammarDifferences.read ev []=x := mul_one x
      rw [eq]; simp [changes]
    | cons a w ih =>
      have h := (each x (x*ev a) ⟨a,rfl⟩).union (ih (x*ev a))
      apply h.subset
      rintro U ⟨mem,ch⟩
      by_cases first : changes x (x*ev a) U
      · exact .inl ⟨mem,first⟩
      · refine .inr ⟨mem,?_⟩
        intro same
        apply ch
        change (x∈U ↔ x*(ev a*MullerSchupp.GrammarDifferences.read ev w)∈U)
        rw [←mul_assoc]
        exact (Classical.not_not.mp first).trans same
  obtain ⟨w,eq⟩ := m.generates (x⁻¹*y)
  simpa [eq] using along x w

open Classical in
/-- The side stabilizer has finitely many orbits on its actual edge
frontier. Consequently each edge belongs to only finitely many translates. -/
private theorem seed_edge (U:Set G) (xs:List G)
    (cover:∀x,Support ev (fun z=>decide (z∈U)) x →
      ∃k:G,(∀v,k*v∈U ↔ v∈U) ∧ ∃b∈xs,x=k*b)
    (x y:G) (edge:Edge ev x y) :
    {V:Set G | (∃g,V=shifted g U ∨ V=(shifted g U)ᶜ) ∧ changes x y V}.Finite := by
  classical
  let pts := xs.flatMap fun b=>[shifted (x*b⁻¹) U,(shifted (x*b⁻¹) U)ᶜ]
  apply (Set.toFinite (α:={z // z∈pts}) Set.univ).image Subtype.val |>.subset
  rintro V ⟨⟨g,split⟩,cut⟩
  have ch : changes x y (shifted g U) := by
    rcases split with rfl|rfl
    · exact cut
    · intro eq; apply cut; exact not_congr eq
  have crossing : Support ev (fun z=>decide (z∈U)) (g⁻¹*x) := by
    obtain ⟨t,et⟩ := edge
    refine ⟨g⁻¹*y,⟨t,by change g⁻¹*y=(g⁻¹*x)*ev t; change y=x*ev t at et; rw [et,mul_assoc]⟩,?_⟩
    intro same
    apply ch
    change (g⁻¹*x∈U ↔ g⁻¹*y∈U)
    simpa using same
  obtain ⟨k,stab,b,hb,e⟩ := cover (g⁻¹*x) crossing
  have sg : g=x*b⁻¹*k⁻¹ := by
    calc g = x*(g⁻¹*x)⁻¹ := by group
         _ = x*b⁻¹*k⁻¹ := by rw [e]; group
  have identical : shifted g U=shifted (x*b⁻¹) U := by
    ext v
    change g⁻¹*v∈U ↔ (x*b⁻¹)⁻¹*v∈U
    rw [sg,show (x*b⁻¹*k⁻¹)⁻¹*v=k*((x*b⁻¹)⁻¹*v) by group,stab]
  have member : V∈pts := by
    apply List.mem_flatMap.mpr
    refine ⟨b,hb,?_⟩
    rcases split with rfl|rfl <;> simp [identical]
  exact ⟨⟨V,member⟩,Set.mem_univ _,rfl⟩

/-- Finite wall-orbit representatives are selected from the actual outside
components, and all their translates locally separate with finite multiplicity. -/
theorem discrete_wallspace (m:Marking ev) (low H:G→Prop) (sub:SubgroupPredicate H)
    (preserve:∀h,H h → ∀z,low (h*z) ↔ low z) (a:G) (inside:low a)
    (rs:List G) (cover:∀x,low x → ∃h,H h ∧ ∃b∈rs,x=h*b) :
    ∃sides:List (Set G),(∀o,¬low o → (Outer ev low o:Set G)∈orbits sides) ∧
      (∀U∈sides,∃o,¬low o ∧ U=Outer ev low o) ∧
      ∀x y:G,{U | U∈orbits sides ∧ changes x y U}.Finite := by
  classical
  obtain ⟨seeds,orbit⟩ := finite_outer_orbits m low H sub preserve a inside rs cover
  let good := seeds.filter (fun x=>¬low x)
  let sides : List (Set G) := good.map (fun o=>(Outer ev low o:Set G))
  have came (U) (h:U∈sides) : ∃o,¬low o ∧ U=Outer ev low o := by
    obtain ⟨o,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨o,by simpa using (List.mem_filter.mp mem).2,rfl⟩
  refine ⟨sides,?_,came,finite_steps m _ ?_⟩
  · intro o high
    obtain ⟨b,hb,h,hh,highB,id⟩ := orbit o high
    refine ⟨Outer ev low b,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,by simpa using highB⟩),h,.inl ?_⟩
    ext v
    change Outer ev low o v ↔ Outer ev low b (h⁻¹*v)
    have e := id (h⁻¹*v)
    change Outer ev low o (h*(h⁻¹*v)) ↔ Outer ev low b (h⁻¹*v) at e
    simpa using e
  · intro x y edge
    let S (U:Set G) := {V:Set G | (∃g,V=shifted g U ∨ V=(shifted g U)ᶜ) ∧ changes x y V}
    have each (U:Set G) (mem:U∈sides) : (S U).Finite := by
      obtain ⟨o,h,rfl⟩ := came U mem
      obtain ⟨_,pool,bound⟩ := outer_frontier_cover m low H sub preserve a o inside h rs cover
      exact seed_edge (Outer ev low o:Set G) pool (fun x hx=>by
        obtain ⟨k,stab,bs,rep,id⟩ := bound x hx; exact ⟨k,stab.2,bs,rep,id⟩) x y edge
    have unionFin := (sides.toFinset.finite_toSet).biUnion (fun U mem=>each U (List.mem_toFinset.mp mem))
    apply unionFin.subset
    rintro U ⟨⟨b,hb,g,eq⟩,cut⟩
    exact Set.mem_iUnion₂.mpr ⟨b,List.mem_toFinset.mpr hb,⟨⟨g,eq⟩,cut⟩⟩

#print axioms discrete_wallspace
end WellNestedWordProblem.Geometry.Walls

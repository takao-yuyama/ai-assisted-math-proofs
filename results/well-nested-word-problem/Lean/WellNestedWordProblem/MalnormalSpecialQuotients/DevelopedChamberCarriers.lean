import WellNestedWordProblem.MalnormalSpecialQuotients.ChamberExactTraceDevelopments
import WellNestedWordProblem.MalnormalSpecialQuotients.ChartCollarMetricTransfer
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks

/-! A developed chamber gives an exact metric and action chart
for each of its convex boundary banks. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} {S : Set (Vertices seeds)} {A : Subgroup G}
variable {disc : Discrete seeds}
variable {keeps : letI := vertexAction disc; ∀ (h : A) {x : Vertices seeds}, x∈S → h.val • x∈S}
variable {D : Subgroup A} {root : S} (P : DevelopedChamber disc keeps D root)
variable (B : Set (Vertices seeds)) (inside : B⊆S)

def DevelopedChamber.boundaryInSites : Set (sites P.localModel P.base) :=
  P.siteChart '' (Subtype.val ⁻¹' B)

def DevelopedChamber.boundaryChart :
    B ≃ P.boundaryInSites B := by
  let f (b : B) : P.boundaryInSites B :=
    ⟨P.siteChart ⟨b.val,inside b.property⟩,⟨⟨b.val,inside b.property⟩,b.property,rfl⟩⟩
  have injective : Function.Injective f := fun x y eq =>
    Subtype.ext (congrArg (fun t : S => t.val) (P.siteChart.injective (congrArg Subtype.val eq)))
  have onto : Function.Surjective f := by
    rintro ⟨x,⟨y,hy,rfl⟩⟩
    exact ⟨⟨y.val,hy⟩,rfl⟩
  exact Equiv.ofBijective f ⟨injective,onto⟩

theorem DevelopedChamber.boundary_isometric (x y : B) :
    (metric P.localModel P.base).d (P.boundaryChart B inside x).val (P.boundaryChart B inside y).val =
      (regionDistance (principal seeds 1)).d x.val y.val :=
  P.isometric ⟨x.val,inside x.property⟩ ⟨y.val,inside y.property⟩

theorem DevelopedChamber.boundary_contains_base (atRoot : root.val∈B) :
    baseSite P.localModel P.base ∈ P.boundaryInSites B :=
  ⟨root,atRoot,P.based⟩

theorem DevelopedChamber.boundary_chart_convex
    (convex : Convex (regionDistance (principal seeds 1)) B) :
    Convex (metric P.localModel P.base) (P.boundaryInSites B) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z between
  obtain ⟨t,rfl⟩ := P.siteChart.surjective z
  rw [P.isometric,P.isometric,P.isometric] at between
  exact ⟨t,convex x.val hx y.val hy t.val between,rfl⟩

def DevelopedChamber.deckInAmbient : loops P.localModel P.base →* G :=
  (A.subtype.comp D.subtype).comp P.groupChart.symm.toMonoidHom

theorem DevelopedChamber.deck_in_ambient_injective : Function.Injective P.deckInAmbient :=
  A.subtype_injective.comp (D.subtype_injective.comp P.groupChart.symm.injective)

include inside in
theorem DevelopedChamber.boundary_chart_intertwines (h : loops P.localModel P.base) (x y : B) :
    letI := vertexAction disc
    letI := Development.deck P.localModel P.base
    P.deckInAmbient h • x.val=y.val ↔
      h • (P.boundaryChart B inside x).val=(P.boundaryChart B inside y).val := by
  let _ := vertexAction disc
  let _ := Development.deck P.localModel P.base
  let _ := dualSubsetAction disc A keeps
  let p : S := ⟨x.val,inside x.property⟩
  let q : S := ⟨y.val,inside y.property⟩
  let k := P.groupChart.symm h
  have read : P.siteChart (k • p)=h • P.siteChart p := by
    apply Subtype.ext
    have nat := P.moves k p
    rw [P.groupChart.apply_symm_apply] at nat
    exact nat
  change P.deckInAmbient h • p.val=q.val ↔ h • P.siteChart p=P.siteChart q
  rw [←read,P.siteChart.injective.eq_iff]
  constructor
  · intro eq
    apply Subtype.ext
    change P.deckInAmbient h • p.val=q.val
    exact eq
  · intro eq
    change (k • p).val=q.val
    exact congrArg (fun z : S => z.val) eq

include inside in
theorem DevelopedChamber.boundary_stabilizer_reads (h : loops P.localModel P.base) :
    letI := vertexAction disc
    letI := Development.deck P.localModel P.base
    h ∈ MulAction.stabilizer (loops P.localModel P.base) (P.boundaryInSites B) ↔
      P.deckInAmbient h ∈ MulAction.stabilizer G B := by
  let _ := vertexAction disc
  let _ := Development.deck P.localModel P.base
  let c := P.boundaryChart B inside
  let a := P.deckInAmbient h
  have move (x y : B) : a • x.val = y.val ↔ h • (c x).val = (c y).val :=
    P.boundary_chart_intertwines B inside h x y
  rw [MulAction.mem_stabilizer_iff,MulAction.mem_stabilizer_iff]
  change h • P.boundaryInSites B=P.boundaryInSites B ↔ a • B=B
  constructor
  · intro eq
    have preEq : h⁻¹ • P.boundaryInSites B=P.boundaryInSites B :=
      (congrArg (h⁻¹ • ·) eq.symm).trans (inv_smul_smul _ _)
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      let y' : B := ⟨y,hy⟩
      have hY : h • (c y').val ∈ P.boundaryInSites B :=
        Eq.mp (congrArg (fun bank => h • (c y').val ∈ bank) eq)
          (Set.smul_mem_smul_set (c y').property)
      obtain ⟨z,whereZ⟩ := c.surjective ⟨_,hY⟩
      have read := (move y' z).mpr ((congrArg Subtype.val whereZ).symm)
      change a • y'.val ∈ B
      rw [read]
      exact z.property
    · intro x hx
      let x' : B := ⟨x,hx⟩
      have pre : h⁻¹ • (c x').val ∈ P.boundaryInSites B :=
        Eq.mp (congrArg (fun bank => h⁻¹ • (c x').val ∈ bank) preEq)
          (Set.smul_mem_smul_set (c x').property)
      obtain ⟨u,read⟩ := c.surjective ⟨_,pre⟩
      refine ⟨u.val,u.property,(move u x').mpr ?_⟩
      have valEq : (c u).val=h⁻¹ • (c x').val := congrArg Subtype.val read
      rw [valEq,smul_inv_smul]
  · intro eq
    have preEq : a⁻¹ • B=B :=
      (congrArg (a⁻¹ • ·) eq.symm).trans (inv_smul_smul _ _)
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz⟩ := c.surjective ⟨y,hy⟩
      have above : a • z.val ∈ B :=
        Eq.mp (congrArg (fun bank => a • z.val ∈ bank) eq) (Set.smul_mem_smul_set z.property)
      let new : B := ⟨_,above⟩
      have read := (move z new).mp rfl
      have valEq : (c z).val=y := congrArg Subtype.val hz
      change h • y ∈ P.boundaryInSites B
      rw [←valEq,read]
      exact (c new).property
    · intro x hx
      obtain ⟨z,read⟩ := c.surjective ⟨x,hx⟩
      have before : a⁻¹ • z.val ∈ B :=
        Eq.mp (congrArg (fun bank => a⁻¹ • z.val ∈ bank) preEq) (Set.smul_mem_smul_set z.property)
      let old : B := ⟨_,before⟩
      refine ⟨(c old).val,(c old).property,?_⟩
      exact ((move old z).mp (smul_inv_smul _ _)).trans (congrArg Subtype.val read)


include inside in
theorem DevelopedChamber.boundary_has_deck_orbit_bank [D.FiniteIndex]
    (bank : letI := vertexAction disc
      letI := MulAction.compHom (Vertices seeds) A.subtype
      HasOrbitBank (MulAction.stabilizer A B) B) :
    letI := Development.deck P.localModel P.base
    HasOrbitBank (MulAction.stabilizer (loops P.localModel P.base) (P.boundaryInSites B))
      (P.boundaryInSites B) := by
  let _ := vertexAction disc
  let _ := MulAction.compHom (Vertices seeds) A.subtype
  let _ := Development.deck P.localModel P.base
  obtain ⟨I,fI,r,all⟩ := restrict_orbit_bank_group (MulAction.stabilizer A B) D B bank
  let c := P.boundaryChart B inside
  let root (i : I) : B := ⟨r i,all ▸ ⟨i,1,one_smul _ _⟩⟩
  let sample (i : I) := (c (root i)).val
  refine ⟨I,fI,sample,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,g,rfl⟩
    have eq : g.val • P.boundaryInSites B=P.boundaryInSites B := g.property
    exact Eq.mp (congrArg (fun bank => g.val • sample i ∈ bank) eq)
      (Set.smul_mem_smul_set (c (root i)).property)
  · intro x hx
    obtain ⟨z,hz⟩ := c.surjective ⟨x,hx⟩
    have hz' : z.val∈orbitBank (MulAction.stabilizer A B ⊓ D) r := by rw [all]; exact z.property
    obtain ⟨i,g,eq⟩ := hz'
    let k : D := ⟨g.val,g.property.2⟩
    let h := P.groupChart k
    have ambient : P.deckInAmbient h = g.val.val :=
      congrArg (fun t : D => t.val.val) (P.groupChart.symm_apply_apply k)
    have keeps : h∈MulAction.stabilizer (loops P.localModel P.base) (P.boundaryInSites B) := by
      apply (P.boundary_stabilizer_reads B inside h).mpr
      rw [ambient]
      exact g.property.1
    refine ⟨i,⟨h,keeps⟩,?_⟩
    have match_ := (P.boundary_chart_intertwines B inside h (root i) z).mp
      (by rw [ambient]; exact eq)
    exact match_.trans (congrArg Subtype.val hz)

variable {H : Type} [Group H] (f : H →* A) (K : Subgroup H) (exactTrace : D.comap f = K)

def DevelopedChamber.markedTraceToDeck : K →* loops P.localModel P.base :=
  P.groupChart.toMonoidHom.comp ((f.comp K.subtype).codRestrict D (fun h=>exactTrace.symm ▸ h.property))

theorem DevelopedChamber.marked_trace_value (h : K) :
    P.deckInAmbient (P.markedTraceToDeck f K exactTrace h) = (f h.val).val :=
  congrArg (fun x : D => x.val.val) (P.groupChart.symm_apply_apply _)

theorem DevelopedChamber.marked_trace_injective (inj : Function.Injective f) :
    Function.Injective (P.markedTraceToDeck f K exactTrace) := by
  intro h k eq
  apply Subtype.ext
  apply inj
  apply Subtype.ext
  exact (P.marked_trace_value f K exactTrace h).symm.trans
    ((congrArg P.deckInAmbient eq).trans (P.marked_trace_value f K exactTrace k))

include inside in
theorem DevelopedChamber.marked_trace_is_boundary_stabilizer
    (range : letI := vertexAction disc
      letI := MulAction.compHom (Vertices seeds) A.subtype
      f.range=MulAction.stabilizer A B) :
    letI := Development.deck P.localModel P.base
    (P.markedTraceToDeck f K exactTrace).range=MulAction.stabilizer (loops P.localModel P.base) (P.boundaryInSites B) := by
  let _ := vertexAction disc
  let _ := MulAction.compHom (Vertices seeds) A.subtype
  let _ := Development.deck P.localModel P.base
  ext g
  rw [P.boundary_stabilizer_reads B inside]
  constructor
  · rintro ⟨h,rfl⟩
    rw [P.marked_trace_value f K exactTrace]
    change f h.val∈MulAction.stabilizer A B
    rw [←range]
    exact ⟨h.val,rfl⟩
  · intro hg
    let k := P.groupChart.symm g
    have p : k.val∈f.range := range.symm ▸ (show k.val∈MulAction.stabilizer A B from hg)
    obtain ⟨h,read⟩ := p
    have hK : h∈K := by
      rw [←exactTrace]
      change f h∈D
      rw [read]
      exact k.property
    refine ⟨⟨h,hK⟩,P.deck_in_ambient_injective ?_⟩
    exact (P.marked_trace_value f K exactTrace ⟨h,hK⟩).trans (congrArg Subtype.val read)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.DevelopedChamber.boundary_stabilizer_reads

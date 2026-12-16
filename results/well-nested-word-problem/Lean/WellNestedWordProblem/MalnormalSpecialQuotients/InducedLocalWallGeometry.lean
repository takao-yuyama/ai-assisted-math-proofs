import WellNestedWordProblem.MalnormalSpecialQuotients.InducedWallSiteFamilies

/-! An induced family over a complete list of vertex orbits has
one local model in every fibre. Finiteness and stabilizers can
therefore be checked on the chosen local models. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {G V : Type} [Group G] [MulAction G V]
variable (F : Orbit G V → Type)
local notation "r" => (Quotient.out : Orbit G V → V)
local notation "H" => (fun i : Orbit G V=>MulAction.stabilizer G (Quotient.out i))
local notation "P" => (InducedFamily (G:=G) (Quotient.out : Orbit G V → V) F)
variable [∀ i : Orbit G V,MulAction (MulAction.stabilizer G (Quotient.out i)) (F i)]

def inducedFamilyBaseEmbedding (i : Orbit G V) : F i ↪ P where
  toFun := inducedFamilyBase (G:=G) r F i
  inj' := by
    intro x y eq
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)

private theorem induced_family_projection_has_tag (x : P) :
    vertexClass G (inducedFamilyVertex (G:=G) r F x)=x.1 :=
  (vertex_class_smul G _ _).trans (Quotient.out_eq _)

theorem induced_family_over_representative (i : Orbit G V) (x : P) :
    inducedFamilyVertex (G:=G) r F x=r i ↔
      x ∈ Set.range (inducedFamilyBaseEmbedding F i) := by
  constructor
  · intro h
    obtain ⟨j,q,y⟩ := x
    have eq := induced_family_projection_has_tag F ⟨j,q,y⟩
    rw [h] at eq
    have tags : i=j := (Quotient.out_eq i).symm.trans eq
    subst j
    have atBase : inducedVertexProjection (G:=G) (r i) (q,y)=r i := h
    have read := (induced_vertex_projection_eq_base (G:=G) (r i)).mp atBase
    change q=QuotientGroup.mk 1 at read
    subst q
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact induced_family_base_at_vertex r F i y

def inducedFamilyAtRepresentative (i : Orbit G V) :
    F i ≃ {x : P // inducedFamilyVertex (G:=G) r F x=r i} :=
  Equiv.ofBijective
    (fun x => ⟨inducedFamilyBaseEmbedding F i x,induced_family_base_at_vertex r F i x⟩)
    ⟨fun _ _ h => (inducedFamilyBaseEmbedding F i).injective (congrArg Subtype.val h),
      fun x => by
        obtain ⟨y,hy⟩ := (induced_family_over_representative F i x.val).mp x.property
        exact ⟨y,Subtype.ext hy⟩⟩

theorem induced_family_base_stabilizer (i : Orbit G V) (x : F i) :
    letI := inducedFamilyAction (G:=G) r F
    MulAction.stabilizer G (inducedFamilyBaseEmbedding F i x)=
      (MulAction.stabilizer (H i) x).map (H i).subtype := by
  let _ := inducedFamilyAction (G:=G) r F
  let _ := inducedFiberAction (W:=F i) (H i)
  rw [←induced_fiber_base_stabilizer (H i)]
  ext g
  change (⟨i,g • inducedFiberBase (H i) x⟩ : P)=⟨i,inducedFiberBase (H i) x⟩ ↔
    g • inducedFiberBase (H i) x=inducedFiberBase (H i) x
  exact ⟨fun h=>eq_of_heq (Sigma.mk.inj_iff.mp h).2,fun h=>congrArg (fun z=> (⟨i,z⟩ : P)) h⟩

theorem induced_family_has_orbit_bank [Finite (Orbit G V)]
    (bank : ∀ i,HasOrbitBank (⊤ : Subgroup (H i)) (Set.univ : Set (F i))) :
    letI := inducedFamilyAction (G:=G) r F
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set P) := by
  classical
  let _ := inducedFamilyAction (G:=G) r F
  have localBank (i : Orbit G V) :=
    induced_fiber_has_orbit_bank (H i) (bank i)
  choose J finite u read using localBank
  let _ (i : Orbit G V) : Finite (J i) := finite i
  refine ⟨Σ i,J i,inferInstance,(fun t=>⟨t.1,u t.1 t.2⟩),?_⟩
  apply Set.eq_univ_of_forall
  rintro ⟨i,y⟩
  obtain ⟨j,g,hit⟩ := (read i).symm ▸ Set.mem_univ y
  exact ⟨⟨i,j⟩,g,congrArg (Sigma.mk i) hit⟩

theorem induced_family_move_from_representative (x : P) :
    letI := inducedFamilyAction (G:=G) r F
    ∃ (i : Orbit G V) (g : G) (y : F i),g • inducedFamilyBaseEmbedding F i y=x := by
  let _ := inducedFamilyAction (G:=G) r F
  let v := inducedFamilyVertex (G:=G) r F x
  let g := vertexTransport G v
  have atR : inducedFamilyVertex (G:=G) r F (g⁻¹ • x)=r (vertexClass G v) := by
    rw [induced_family_vertex_moves (G:=G)]
    change g⁻¹ • v=r (vertexClass G v)
    exact (congrArg (g⁻¹ • ·) (vertex_transport_smul G v)).symm.trans (inv_smul_smul ..)
  obtain ⟨y,read⟩ := (induced_family_over_representative F (vertexClass G v) _).mp atR
  refine ⟨_,g,y,?_⟩
  rw [read,smul_inv_smul]

theorem induced_families_inhabited (inhabited : ∀ i,Nonempty (F i)) (v : V) :
    Nonempty {x : P // inducedFamilyVertex (G:=G) r F x=v} := by
  let _ := inducedFamilyAction (G:=G) r F
  let i := vertexClass G v
  obtain ⟨x⟩ := inhabited i
  refine ⟨⟨vertexTransport G v • inducedFamilyBaseEmbedding F i x,?_⟩⟩
  rw [induced_family_vertex_moves]
  change vertexTransport G v • inducedFamilyVertex (G:=G) r F (inducedFamilyBase r F i x)=v
  rw [induced_family_base_at_vertex,vertex_transport_smul]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_family_has_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_family_base_stabilizer

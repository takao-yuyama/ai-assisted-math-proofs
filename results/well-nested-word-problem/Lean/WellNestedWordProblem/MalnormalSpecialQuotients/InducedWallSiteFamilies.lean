import WellNestedWordProblem.MalnormalSpecialQuotients.InducedVertexWallSites
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates

/-! The local wall and site actions induce a total family over
the vertex orbits. The total sign is equivariant and reads the
specified local sign whenever both entries lie over one vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {G V I : Type} [Group G] [MulAction G V]
variable (r : I→V)
variable (F : I→Type)

abbrev InducedFamily := Σ i,InducedFiber (W:=F i) (MulAction.stabilizer G (r i))

variable [∀ i,MulAction (MulAction.stabilizer G (r i)) (F i)]

@[instance_reducible] def inducedFamilyAction : MulAction G (InducedFamily (G:=G) r F) where
  smul g p := ⟨p.1,(inducedFiberAction (W:=F p.1) (MulAction.stabilizer G (r p.1))).smul g p.2⟩
  one_smul p := by
    let _ := inducedFiberAction (W:=F p.1) (MulAction.stabilizer G (r p.1))
    exact congrArg (Sigma.mk p.1) (one_smul G p.2)
  mul_smul g h p := by
    let _ := inducedFiberAction (W:=F p.1) (MulAction.stabilizer G (r p.1))
    exact congrArg (Sigma.mk p.1) (mul_smul g h p.2)

def inducedFamilyVertex (p : InducedFamily (G:=G) r F) : V :=
  inducedVertexProjection (G:=G) (r p.1) p.2

theorem induced_family_vertex_moves (g : G) (p : InducedFamily (G:=G) r F) :
    letI := inducedFamilyAction (G:=G) r F
    inducedFamilyVertex (G:=G) r F (g • p)=g • inducedFamilyVertex (G:=G) r F p :=
  induced_vertex_projection_moves (G:=G) (r p.1) g p.2

def inducedFamilyBase (i : I) (x : F i) : InducedFamily (G:=G) r F :=
  ⟨i,inducedFiberBase (MulAction.stabilizer G (r i)) x⟩

theorem induced_family_base_at_vertex (i : I) (x : F i) :
    inducedFamilyVertex (G:=G) r F (inducedFamilyBase (G:=G) r F i x)=r i :=
  induced_vertex_projection_base (G:=G) (r i) x

theorem induced_family_base_moves (i : I) (h : MulAction.stabilizer G (r i)) (x : F i) :
    letI := inducedFamilyAction (G:=G) r F
    h.val • inducedFamilyBase (G:=G) r F i x=inducedFamilyBase (G:=G) r F i (h • x) :=
  congrArg (Sigma.mk i) (induced_fiber_base_moves (MulAction.stabilizer G (r i)) h x)

variable {W P : I→Type}
variable [∀ i,MulAction (MulAction.stabilizer G (r i)) (W i)]
variable [∀ i,MulAction (MulAction.stabilizer G (r i)) (P i)]
variable (side : ∀ i,W i→P i→Bool)

def inducedFamilySign (w : InducedFamily (G:=G) r W) (p : InducedFamily (G:=G) r P) : Bool := by
  classical
  rcases w with ⟨i,a,b⟩
  rcases p with ⟨j,c,d⟩
  exact if h : i=j then
    if a=(h.symm ▸ c : G⧸MulAction.stabilizer G (r i)) then side i b (h.symm ▸ d) else false
    else false

theorem induced_family_sign_in_one_position (i : I)
    (q : G⧸MulAction.stabilizer G (r i)) (w : W i) (x : P i) :
    inducedFamilySign (G:=G) r side ⟨i,q,w⟩ ⟨i,q,x⟩=side i w x := by
  simp [inducedFamilySign]

theorem induced_family_sign_moves
    (natural : ∀ i (h : MulAction.stabilizer G (r i)) (w : W i) (x : P i),side i (h • w) (h • x)=side i w x)
    (g : G) (w : InducedFamily (G:=G) r W) (p : InducedFamily (G:=G) r P) :
    letI := inducedFamilyAction (G:=G) r W
    letI := inducedFamilyAction (G:=G) r P
    inducedFamilySign (G:=G) r side (g • w) (g • p)=inducedFamilySign (G:=G) r side w p := by
  classical
  let _ := inducedFamilyAction (G:=G) r W
  let _ := inducedFamilyAction (G:=G) r P
  obtain ⟨i,q,w⟩ := w
  obtain ⟨j,z,x⟩ := p
  by_cases tag : i=j
  · subst j
    by_cases same : q=z
    · subst z
      change inducedFamilySign (G:=G) r side ⟨i,g • q,inducedTransport _ g q • w⟩
        ⟨i,g • q,inducedTransport _ g q • x⟩=inducedFamilySign (G:=G) r side ⟨i,q,w⟩ ⟨i,q,x⟩
      rw [induced_family_sign_in_one_position (G:=G),induced_family_sign_in_one_position (G:=G),natural]
    · have differ : g • q≠g • z := fun bad=>(same (MulAction.injective g bad))
      change inducedFamilySign (G:=G) r side ⟨i,g • q,inducedTransport _ g q • w⟩
        ⟨i,g • z,inducedTransport _ g z • x⟩=inducedFamilySign (G:=G) r side ⟨i,q,w⟩ ⟨i,z,x⟩
      simp only [inducedFamilySign,dif_pos rfl,if_neg differ,if_neg same]
  · change inducedFamilySign (G:=G) r side ⟨i,g • q,inducedTransport _ g q • w⟩
      ⟨j,g • z,inducedTransport _ g z • x⟩=inducedFamilySign (G:=G) r side ⟨i,q,w⟩ ⟨j,z,x⟩
    simp only [inducedFamilySign,dif_neg tag]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_family_sign_moves

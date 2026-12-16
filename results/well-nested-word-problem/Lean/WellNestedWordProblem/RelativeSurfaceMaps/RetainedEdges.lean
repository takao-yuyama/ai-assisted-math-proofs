import WellNestedWordProblem.RelativeSurfaceMaps.RetainedForest

/-! Edge-orbit coordinates for the forest obtained from a partial
matching in a finite-sheet cover. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function

noncomputable section

variable {G X Ω I : Type} [Group G] [MulAction G X] [MulAction G Ω]
variable (left right : I → X) (used : I → Set Ω)

local notation "Orbit" => MulAction.orbitRel.Quotient G

/-- A selected lift with the orientation chosen by its base edge
representative. -/
abbrev RetainedEdge := {p : Ω × X × X // edgeLifts (G := G) left right used p.1 p.2.1 p.2.2}

@[instance_reducible] def retainedEdgeAction : MulAction G (RetainedEdge (G := G) left right used) where
  smul g x := ⟨g • x.val, transports_lift left right used x.property g⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

variable (unflipped : ∀ i j (g : G), g • left i = right j → g • right i ≠ left j)

include unflipped in
theorem retained_edge_reverse_impossible {s : Ω} {x y : X}
    (xy : edgeLifts (G := G) left right used s x y) :
    ¬ edgeLifts (G := G) left right used s y x := by
  obtain ⟨i, g, r, hr, hs, hx, hy⟩ := xy
  rintro ⟨j, k, t, ht, ht', hy', hx'⟩
  have leftEq : (k⁻¹ * g) • left i = right j := by
    rw [mul_smul, hx, ← hx', inv_smul_smul]
  have rightEq : (k⁻¹ * g) • right i = left j := by
    rw [mul_smul, hy, ← hy', inv_smul_smul]
  exact unflipped i j _ leftEq rightEq

set_option maxHeartbeats 1200000 in
/-- Each selected base edge lift supplies exactly one orbit. The
separation of the base edges and the trivial sheet action of a vertex
stabilizer prevent different lifts from being identified. -/
def retainedEdgeOrbits {S : I → Type} (sheet : ∀ i, S i → Ω) (injective : ∀ i, Injective (sheet i))
    (separate : ∀ i j (g : G), g • left i = left j → g • right i = right j → i = j)
    (fixed : ∀ (i : I) (g : G), g • left i = left i → ∀ s : Ω, g • s = s) :
    letI := retainedEdgeAction (G := G) left right (fun i => Set.range (sheet i))
    (Σ i, S i) ≃ Orbit (RetainedEdge (G := G) left right (fun i => Set.range (sheet i))) := by
  let U (i : I) := Set.range (sheet i)
  let D := RetainedEdge (G := G) left right U
  letI := retainedEdgeAction (G := G) left right U
  let lift (r : Σ i, S i) : D :=
    ⟨(sheet r.1 r.2, left r.1, right r.1), ⟨r.1, 1, _, ⟨r.2, rfl⟩, one_smul .., one_smul .., one_smul ..⟩⟩
  let f (r : Σ i, S i) : Orbit D := ⟦lift r⟧
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ equal
    obtain ⟨g, eq⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.exact (show (⟦lift ⟨i, u⟩⟧ : Orbit D) = ⟦lift ⟨j, v⟩⟧ from equal)))
    have across := congrArg Subtype.val eq
    change (g • sheet j v, g • left j, g • right j) = (sheet i u, left i, right i) at across
    have hleft := congrArg (fun p : Ω × X × X => p.2.1) across
    have hright := congrArg (fun p : Ω × X × X => p.2.2) across
    have index : j = i := separate j i g hleft hright
    subst j
    have same := congrArg Prod.fst across
    change g • sheet i v = sheet i u at same
    rw [fixed i g hleft] at same
    exact congrArg (Sigma.mk i) ((injective i same).symm)
  · intro o
    obtain ⟨⟨⟨s, x, y⟩, hit⟩, rfl⟩ := Quotient.exists_rep o
    obtain ⟨i, g, u, ⟨j, rfl⟩, hs, hx, hy⟩ := hit
    refine ⟨⟨i, j⟩, Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ?_))⟩
    refine ⟨g⁻¹, Subtype.ext ?_⟩
    change (g⁻¹ • s, g⁻¹ • x, g⁻¹ • y) = (sheet i j, left i, right i)
    change g • sheet i j = s at hs
    change g • left i = x at hx
    change g • right i = y at hy
    rw [← hs, ← hx, ← hy, inv_smul_smul, inv_smul_smul, inv_smul_smul]


set_option maxHeartbeats 1800000 in
/-- The chosen orientation describes the ordinary undirected edges
of the retained forest bijectively. -/
def retainedEdgeGeometry (left right : I → X) (used : I → Set Ω)
    (unflipped : ∀ i j (g : G), g • left i = right j → g • right i ≠ left j)
    (T : SimpleGraph X) (pres : WNPlane.TreeAction.Preserves G T)
    (edge : ∀ i, T.Adj (left i) (right i))
    (frame : X → Equiv.Perm Ω) (keep : MulAction.orbitRel.Quotient G X → Set Ω)
    (inside : ∀ (e : RetainedEdge (G := G) left right used),
      (e.val.1, e.val.2.1) ∈ retained (G := G) frame keep ∧ (e.val.1, e.val.2.2) ∈ retained (G := G) frame keep) :
    RetainedEdge (G := G) left right used ≃
      (retainedGraph (G := G) frame keep (liftedSubgraph (G := G) left right used T pres edge)).edgeSet := by
  let D := retainedGraph (G := G) frame keep (liftedSubgraph (G := G) left right used T pres edge)
  let R := retained (G := G) frame keep
  let ends (p : RetainedEdge (G := G) left right used) : R × R :=
    (⟨(p.val.1, p.val.2.1), (inside p).1⟩, ⟨(p.val.1, p.val.2.2), (inside p).2⟩)
  let f (p : RetainedEdge (G := G) left right used) : D.edgeSet :=
    ⟨s((ends p).1, (ends p).2), D.mem_edgeSet.mpr ⟨rfl, Or.inl p.property⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q same
    have same' : s((ends p).1, (ends p).2) = s((ends q).1, (ends q).2) := congrArg Subtype.val same
    rcases Sym2.eq_iff.mp same' with ⟨l, r⟩ | ⟨l, r⟩
    · have l' := congrArg Subtype.val l
      have r' := congrArg Subtype.val r
      change (p.val.1, p.val.2.1) = (q.val.1, q.val.2.1) at l'
      change (p.val.1, p.val.2.2) = (q.val.1, q.val.2.2) at r'
      exact Subtype.ext (Prod.ext (congrArg (fun z : Ω × X => z.1) l')
        (Prod.ext (congrArg (fun z : Ω × X => z.2) l') (congrArg (fun z : Ω × X => z.2) r')))
    · have l' := congrArg Subtype.val l
      have r' := congrArg Subtype.val r
      change (p.val.1, p.val.2.1) = (q.val.1, q.val.2.2) at l'
      change (p.val.1, p.val.2.2) = (q.val.1, q.val.2.1) at r'
      have eqS : p.val.1 = q.val.1 := congrArg (fun z : Ω × X => z.1) l'
      have eqL : p.val.2.1 = q.val.2.2 := congrArg (fun z : Ω × X => z.2) l'
      have eqR : p.val.2.2 = q.val.2.1 := congrArg (fun z : Ω × X => z.2) r'
      have backwards : edgeLifts (G := G) left right used p.val.1 p.val.2.2 p.val.2.1 := by
        rw [eqS, eqR, eqL]
        exact q.property
      exact (retained_edge_reverse_impossible left right used unflipped p.property backwards).elim
  · rintro ⟨z, hz⟩
    induction z using Sym2.inductionOn with
    | _ x y =>
      have adj : D.Adj x y := D.mem_edgeSet.mp hz
      obtain ⟨sheet, h⟩ := adj
      change x.val.1 = y.val.1 at sheet
      rcases h with direct | reverse
      · let p : RetainedEdge (G := G) left right used := ⟨(x.val.1, x.val.2, y.val.2), direct⟩
        have one : (ends p).1 = x := Subtype.ext rfl
        have two : (ends p).2 = y := Subtype.ext (Prod.ext sheet rfl)
        exact ⟨p, Subtype.ext (by change s((ends p).1, (ends p).2) = s(x, y); rw [one, two])⟩
      · let p : RetainedEdge (G := G) left right used := ⟨(x.val.1, y.val.2, x.val.2), reverse⟩
        have one : (ends p).1 = y := Subtype.ext (Prod.ext sheet rfl)
        have two : (ends p).2 = x := Subtype.ext rfl
        exact ⟨p, Subtype.ext (by change s((ends p).1, (ends p).2) = s(x, y); rw [one, two]; exact Sym2.eq_swap)⟩

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.retainedEdgeOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.retainedEdgeGeometry

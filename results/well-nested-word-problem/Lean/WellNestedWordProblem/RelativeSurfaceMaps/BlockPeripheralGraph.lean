import WellNestedWordProblem.RelativeSurfaceMaps.BlockEdgePairing

/-! The physical peripheral graph obtained from a port matching. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E U : Type} {w : Multiword I E} (B : U → VertexBlock w)

abbrev RawDarts := Σ u, (B u).Dart
abbrev RawFlags := Σ u, activeFlag B u
abbrev Visits := Σ u, (B u).phases
abbrev PhysicalVertices := Σ u, (B u).Vertex
abbrev PhysicalEdges := SignedDarts B true

def physicalOwner (f : RawFlags B) : RawDarts B :=
  ⟨f.1,(B f.1).owner f.2⟩

def physicalSite (d : RawDarts B) : PhysicalVertices B :=
  ⟨d.1,(B d.1).origin d.2⟩

def physicalLabel (d : RawDarts B) : Direction E :=
  (B d.1).label d.2

def edgeLabel (e : PhysicalEdges B) : E :=
  (physicalLabel B e.val).1

def visitSite (s : Visits B) : PhysicalVertices B :=
  ⟨s.1,(B s.1).site s.2⟩

def visitFlag (s : Visits B) (b : Bool) : RawFlags B :=
  ⟨s.1,⟨(s.2.val,b),s.2.property⟩⟩

def flagVisit (f : RawFlags B) : Visits B :=
  ⟨f.1,⟨f.2.val.1,f.2.property⟩⟩

theorem visitFlag_flagVisit (f : RawFlags B) :
    visitFlag B (flagVisit B f) f.2.val.2 = f := by
  rcases f with ⟨u,⟨t,b⟩,used⟩
  rfl

private theorem physicalOwner_site (f : RawFlags B) :
    physicalSite B (physicalOwner B f) = visitSite B (flagVisit B f) :=
  congrArg (Sigma.mk f.1) ((B f.1).flag_origin f.2)

private def litSum (D : Type) : Lit D ≃ D ⊕ D where
  toFun
    | (d,true) => .inl d
    | (d,false) => .inr d
  invFun
    | .inl d => (d,true)
    | .inr d => (d,false)
  left_inv := by rintro ⟨d,b⟩; cases b <;> rfl
  right_inv := by rintro (d | d) <;> rfl

private noncomputable def bothEnds {D : U → Type} {dir : ∀ u, D u → Direction E}
    (matched : Signed D dir true ≃ Signed D dir false) :
    Lit (Signed D dir true) ≃ (Σ u, D u) := by
  classical
  let pos (d : Σ u, D u) := (dir d.1 d.2).2 = true
  let neg : Signed D dir false ≃ {d : (Σ u, D u) // ¬ pos d} :=
    Equiv.subtypeEquivRight (fun _ => Bool.eq_false_iff)
  exact (litSum _).trans (((Equiv.refl _).sumCongr (matched.trans neg)).trans (Equiv.sumCompl pos))

namespace Matching

variable {B} (M : Matching B)

noncomputable def rawDart : Lit (PhysicalEdges B) ≃ RawDarts B :=
  bothEnds M.dartMatch

noncomputable def rawFlag : Lit (SignedFlags B true) ≃ RawFlags B :=
  bothEnds M.flagMatch

theorem rawDart_pos (e : PhysicalEdges B) : M.rawDart (e,true) = e.val := rfl
theorem rawDart_neg (e : PhysicalEdges B) : M.rawDart (e,false) = (M.dartMatch e).val := rfl
theorem rawFlag_pos (f : SignedFlags B true) : M.rawFlag (f,true) = f.val := rfl
theorem rawFlag_neg (f : SignedFlags B true) : M.rawFlag (f,false) = (M.flagMatch f).val := rfl

noncomputable def oppositeDart (d : RawDarts B) : RawDarts B :=
  M.rawDart (flip (M.rawDart.symm d))

/-- The opposite flag at a physical edge follows the marked peripheral word. -/
noncomputable def oppositeFlag (f : RawFlags B) : RawFlags B :=
  M.rawFlag (flip (M.rawFlag.symm f))

@[simp] theorem oppositeFlag_twice (f : RawFlags B) : M.oppositeFlag (M.oppositeFlag f) = f := by
  simp only [oppositeFlag,Equiv.symm_apply_apply,flip_twice,Equiv.apply_symm_apply]

theorem oppositeFlag_cross (f : RawFlags B) :
    (M.oppositeFlag f).2.val = cross (cyclicNext w) f.2.val := by
  obtain ⟨⟨p,b⟩,rfl⟩ := M.rawFlag.surjective f
  cases b
  · change (M.rawFlag (flip (M.rawFlag.symm (M.rawFlag (p,false))))).2.val = _
    rw [Equiv.symm_apply_apply]
    change (M.rawFlag (p,true)).2.val = cross (cyclicNext w) (M.rawFlag (p,false)).2.val
    rw [M.rawFlag_pos,M.rawFlag_neg, M.flagMatch_cross, WellNestedWordProblem.GraphPair.cross_cross]
  · change (M.rawFlag (flip (M.rawFlag.symm (M.rawFlag (p,true))))).2.val = _
    rw [Equiv.symm_apply_apply]
    change (M.rawFlag (p,false)).2.val = cross (cyclicNext w) (M.rawFlag (p,true)).2.val
    rw [M.rawFlag_neg,M.rawFlag_pos]
    exact M.flagMatch_cross p

theorem oppositeFlag_sign (f : RawFlags B) :
    (M.oppositeFlag f).2.val.2 = !f.2.val.2 := by
  rw [M.oppositeFlag_cross]
  rcases f with ⟨u,⟨t,b⟩,used⟩
  cases b <;> rfl

private theorem physicalOwner_rawFlag (f : SignedFlags B true) (b : Bool) :
    physicalOwner B (M.rawFlag (f,b)) = M.rawDart (signedOwner B f,b) := by
  cases b
  · rw [M.rawFlag_neg,M.rawDart_neg]
    exact (congrArg Subtype.val (M.dartMatch_owner f)).symm
  · rfl

theorem oppositeFlag_owner (f : RawFlags B) :
    physicalOwner B (M.oppositeFlag f) = M.oppositeDart (physicalOwner B f) := by
  obtain ⟨⟨g,b⟩,rfl⟩ := M.rawFlag.surjective f
  simp only [oppositeFlag,M.physicalOwner_rawFlag,oppositeDart,Equiv.symm_apply_apply]
  cases b <;> rfl

private theorem next_back (s : Visits B) (b : Bool) :
    flagVisit B (M.oppositeFlag (visitFlag B
      (flagVisit B (M.oppositeFlag (visitFlag B s b))) (!b))) = s := by
  let f := M.oppositeFlag (visitFlag B s b)
  have sign : f.2.val.2 = !b := M.oppositeFlag_sign _
  change flagVisit B (M.oppositeFlag (visitFlag B (flagVisit B f) (!b))) = s
  rw [← sign,visitFlag_flagVisit]
  change flagVisit B (M.oppositeFlag (M.oppositeFlag (visitFlag B s b))) = s
  rw [M.oppositeFlag_twice]
  rfl

/-- Crossing the two flags gives a permutation, including when the
boundary returns to the same block. -/
noncomputable def next : Equiv.Perm (Visits B) where
  toFun s := flagVisit B (M.oppositeFlag (visitFlag B s true))
  invFun s := flagVisit B (M.oppositeFlag (visitFlag B s false))
  left_inv s := M.next_back s true
  right_inv s := M.next_back s false

noncomputable def source (e : PhysicalEdges B) : PhysicalVertices B :=
  physicalSite B (M.rawDart (e,true))

noncomputable def target (e : PhysicalEdges B) : PhysicalVertices B :=
  physicalSite B (M.rawDart (e,false))

theorem initial_rawDart (d : Lit (PhysicalEdges B)) :
    initialEnd M.source M.target d = physicalSite B (M.rawDart d) := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

theorem label_rawDart (d : Lit (PhysicalEdges B)) :
    (edgeLabel B d.1,d.2) = physicalLabel B (M.rawDart d) := by
  rcases d with ⟨e,b⟩
  cases b
  · rw [M.rawDart_neg]
    change (edgeLabel B e,false) = (B (M.dartMatch e).val.1).label (M.dartMatch e).val.2
    rw [M.dartMatch_label]
    refine Prod.ext rfl ?_
    change false = !((B e.val.1).label e.val.2).2
    exact (congrArg Bool.not e.property).symm
  · rw [M.rawDart_pos]
    exact Prod.ext rfl e.property.symm

noncomputable def visitDart (s : Visits B) : Lit (PhysicalEdges B) :=
  M.rawDart.symm (physicalOwner B (visitFlag B s true))

theorem visitDart_site (s : Visits B) :
    initialEnd M.source M.target (M.visitDart s) = visitSite B s := by
  rw [M.initial_rawDart,visitDart,Equiv.apply_symm_apply]
  exact physicalOwner_site B (visitFlag B s true)

theorem visitDart_step (s : Visits B) :
    initialEnd M.source M.target (flip (M.visitDart s)) =
      initialEnd M.source M.target (M.visitDart (M.next s)) := by
  rw [M.initial_rawDart,M.visitDart_site]
  change physicalSite B (M.oppositeDart (physicalOwner B (visitFlag B s true))) = _
  rw [← M.oppositeFlag_owner,physicalOwner_site]
  rfl

theorem next_phase (s : Visits B) : (M.next s).2.val = cyclicNext w s.2.val :=
  congrArg Prod.fst (M.oppositeFlag_cross (visitFlag B s true))

variable [Finite U]

/-- An integer gluing can be realised as a finite graph carrying actual
peripheral traces, with one visit per occupied marked turn of each block. -/
noncomputable def peripheral : PeripheralGraph w where
  V := PhysicalVertices B
  E' := PhysicalEdges B
  Visit := Visits B
  src := M.source
  dst := M.target
  label := edgeLabel B
  next := M.next
  dart := M.visitDart
  phase s := s.2.val
  step := M.visitDart_step
  phase_next := M.next_phase
  dart_label s := by
    rw [M.label_rawDart,visitDart,Equiv.apply_symm_apply]
    exact (B s.1).flag_label (visitFlag B s true).2
  separated := by
    rintro ⟨u,t⟩ ⟨v,r⟩ site phase
    rw [M.visitDart_site,M.visitDart_site] at site
    have bu : u = v := congrArg Sigma.fst site
    subst v
    obtain rfl : t = r := Subtype.ext phase
    rfl

theorem peripheral_flag_owner (s : Visits B) (b : Bool) :
    M.rawDart (M.peripheral.flagDart (s,b)) = physicalOwner B (visitFlag B s b) := by
  cases b
  · change M.oppositeDart (physicalOwner B (visitFlag B (M.next.symm s) true)) = _
    rw [← M.oppositeFlag_owner]
    let f := M.oppositeFlag (visitFlag B s false)
    have sign : f.2.val.2 = true := M.oppositeFlag_sign _
    change physicalOwner B (M.oppositeFlag (visitFlag B (flagVisit B f) true)) = _
    rw [← sign,visitFlag_flagVisit]
    change physicalOwner B (M.oppositeFlag (M.oppositeFlag (visitFlag B s false))) = _
    rw [M.oppositeFlag_twice]
  · exact M.rawDart.apply_symm_apply _

theorem peripheral_edgesRead : M.peripheral.EdgesRead := by
  intro e
  obtain ⟨f,h⟩ := (B e.val.1).owner_onto e.val.2
  let s : Visits B := ⟨e.val.1,⟨f.val.1,f.property⟩⟩
  have atDart : M.rawDart (M.peripheral.flagDart (s,f.val.2)) = e.val :=
    (M.peripheral_flag_owner s f.val.2).trans (congrArg (Sigma.mk e.val.1) h)
  have atEdge : (M.peripheral.flagDart (s,f.val.2)).1 = e :=
    congrArg Prod.fst (M.rawDart.injective (atDart.trans (M.rawDart_pos e).symm))
  cases sign : f.val.2
  · rw [sign] at atEdge
    exact ⟨M.next.symm s,atEdge⟩
  · rw [sign] at atEdge
    exact ⟨s,atEdge⟩

theorem peripheral_vertices_visited (v : M.peripheral.V) :
    ∃ s : M.peripheral.Visit, M.peripheral.vertex s = v := by
  obtain ⟨u,v⟩ := v
  obtain ⟨t,h⟩ := (B u).site_onto v
  exact ⟨⟨u,t⟩,(M.visitDart_site ⟨u,t⟩).trans (congrArg (Sigma.mk u) h)⟩

/-- The degree at a phase is the count in the corresponding boundary row. -/
def peripheralPhaseEquiv (t : Tag w) :
    {s : M.peripheral.Visit // M.peripheral.phase s = t} ≃ {u : U // t ∈ (B u).phases} where
  toFun s := ⟨s.val.1,by
    let r : Visits B := s.val
    have atPhase : r.2.val = t := s.property
    exact Eq.mp (congrArg (fun phase : Tag w => phase ∈ (B r.1).phases) atPhase) r.2.property⟩
  invFun u := ⟨⟨u.val,⟨t,u.property⟩⟩,rfl⟩
  left_inv := by rintro ⟨⟨u,k,used⟩,eq⟩; change k = t at eq; subst k; rfl
  right_inv := by rintro ⟨u,h⟩; rfl

end Matching

/-- Every solution has a finite peripheral realisation of the boundary
rows, with all physical edges and vertices read by the peripheral traces. -/
theorem exists_peripheral_of_equations {S : Type} [Fintype S]
    (blocks : S → VertexBlock w) (x : S → ℕ) (base : Tag w)
    (solution : x ∈ solutions (defect (stars blocks) base)) :
    ∃ m : Matching (fun u : Vertices x => blocks u.1),
      m.peripheral.EdgesRead ∧
      (∀ v : m.peripheral.V, ∃ s : m.peripheral.Visit, m.peripheral.vertex s = v) ∧
      ∀ t, Nat.card {s : m.peripheral.Visit // m.peripheral.phase s = t} =
        total (fun j => (stars blocks).turns j base) x := by
  have ⟨⟨m⟩,degree⟩ := (equations_iff_matching blocks x base).mp solution
  refine ⟨m,m.peripheral_edgesRead,m.peripheral_vertices_visited,?_⟩
  intro t
  calc
    _ = Nat.card {u : Vertices x // t ∈ (blocks u.1).phases} :=
      Nat.card_congr (m.peripheralPhaseEquiv t)
    _ = Nat.card {u : Vertices x // base ∈ (blocks u.1).phases} := degree t
    _ = Nat.card (Incidences x (fun j => (stars blocks).turns j base)) :=
      (Nat.card_congr (incidenceTurn blocks x base)).symm
    _ = _ := Nat.card_eq_fintype_card.trans (incidence_count x _)

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.peripheral
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.peripheral_flag_owner
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.peripheral_edgesRead
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.peripheralPhaseEquiv
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.exists_peripheral_of_equations

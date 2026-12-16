import WellNestedWordProblem.RelativeSurfaceMaps.BlockEquations

/-! The ports of an actual folded origami quotient satisfy the gluing equations. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} [Fintype I]
variable (A : Origami H) (global : A.Global) (separated : A.SeparatesVisits)
variable (essential : A.Essential)
variable (folded : Folded (A.quotient global separated).src (A.quotient global separated).dst
  (A.quotient global separated).label)
variable (read : H.EdgesRead) (visited : ∀ v : H.V, ∃ s : H.Visit, H.vertex s = v)

local notation "Q" => A.quotient global separated
local notation "B" => fun u => A.inducedBlock global separated u essential folded read visited

private noncomputable abbrev portSite (a : Lit A.PositiveEdge) : A.VertexComponent := initialEnd (Q).src (Q).dst a

private theorem hasPort_iff_quotient_dart (u : A.VertexComponent) (g : Direction E) :
    (B u).HasPort g ↔
      ∃ a : Lit A.PositiveEdge, A.portSite global separated a = u ∧ (Q).dartLabel a = g := by
  constructor
  · rintro ⟨f⟩
    let s := (Q).visitOf u f.val.val.1 f.val.property
    let a := (Q).flagDart (s,f.val.val.2)
    have where_ : (Q).vertex s = u := (Q).visit_site u f.val.val.1 f.val.property
    have phase : (Q).phase s = f.val.val.1 := (Q).visit_phase u f.val.val.1 f.val.property
    refine ⟨a,((Q).flag_origin _).trans where_,?_⟩
    change (Q).dartLabel ((Q).flagDart (s,f.val.val.2)) = g
    rw [(Q).flag_label,phase]
    exact f.property
  · rintro ⟨a,site,name⟩
    obtain ⟨s,seen⟩ := A.quotient_edgesRead global separated read a.1
    obtain ⟨f,hit,_⟩ := (Q).flag_over s a seen
    have where_ : (Q).vertex f.1 = u :=
      ((Q).flag_origin f).symm.trans ((congrArg (initialEnd (Q).src (Q).dst) hit).trans site)
    have phase : (Q).phase f.1 ∈ (B u).phases :=
      (Q).mem_used.mpr ⟨f.1,where_,rfl⟩
    have name' := ((Q).flag_label f).symm.trans ((congrArg (Q).dartLabel hit).trans name)
    exact ⟨⟨⟨((Q).phase f.1,f.2),phase⟩,name'⟩⟩

private noncomputable abbrev dartCode (a : Lit A.PositiveEdge) : EdgeBlockCode w :=
  (B (A.portSite global separated a)).portCode ((Q).dartLabel a)

private theorem dartCode_reverse (a : Lit A.PositiveEdge) :
    A.dartCode global separated essential folded read visited (flip a) =
      (A.dartCode global separated essential folded read visited a).reverse := by
  have pair := (A.inducedBlockPortMatch global separated folded essential read visited a).code_eq
  calc
    _ = (B (A.portSite global separated (flip a))).portCode (opposite ((Q).dartLabel a)) :=
      congrArg ((B (A.portSite global separated (flip a))).portCode) ((Q).label_flip a)
    _ = _ := pair.symm

private noncomputable def quotientDartsAt (c : EdgeBlockCode w) :
    {a : Lit A.PositiveEdge // A.dartCode global separated essential folded read visited a = c} ≃
      {u : A.VertexComponent // (B u).AtPort c} := by
  apply Equiv.ofBijective (fun a => ⟨A.portSite global separated a.val, by
    have direction : (Q).dartLabel a.val = c.direction := congrArg EdgeBlockCode.direction a.property
    refine ⟨(A.hasPort_iff_quotient_dart global separated essential folded read visited _ _).mpr
      ⟨a.val,rfl,direction⟩, ?_⟩
    rw [← direction]
    exact a.property⟩)
  constructor
  · intro a b eq
    apply Subtype.ext
    exact (Q).folded_dart_eq folded (congrArg Subtype.val eq)
      ((congrArg EdgeBlockCode.direction a.property).trans
        (congrArg EdgeBlockCode.direction b.property).symm)
  · intro u
    obtain ⟨a,site,direction⟩ :=
      (A.hasPort_iff_quotient_dart global separated essential folded read visited u.val c.direction).mp
        u.property.1
    refine ⟨⟨a,?_⟩,Subtype.ext site⟩
    change (B (A.portSite global separated a)).portCode ((Q).dartLabel a) = c
    rw [site,direction]
    exact u.property.2

/-- The actual quotient edges match the indicated positive and negative ports. -/
noncomputable def inducedBlockMatching : BlockGluing.Matching (fun u => B u) where
  matchPort k := by
    let pos := A.quotientDartsAt global separated essential folded read visited (k.side true)
    let neg := A.quotientDartsAt global separated essential folded read visited (k.side false)
    let reverse : Equiv.Perm (Lit A.PositiveEdge) :=
      ⟨flip,flip,WellNestedWordProblem.SurfaceGraph.Polygon.flip_twice,WellNestedWordProblem.SurfaceGraph.Polygon.flip_twice⟩
    have across (a : Lit A.PositiveEdge) :
        A.dartCode global separated essential folded read visited a = k.side true ↔
        A.dartCode global separated essential folded read visited (reverse a) = k.side false := by
      change A.dartCode global separated essential folded read visited a = k.val ↔
        A.dartCode global separated essential folded read visited (flip a) = k.val.reverse
      rw [A.dartCode_reverse global separated essential folded read visited a]
      constructor
      · exact congrArg EdgeBlockCode.reverse
      · intro eq
        simpa using congrArg EdgeBlockCode.reverse eq
    exact pos.symm.trans ((reverse.subtypeEquiv across).trans neg)

theorem inducedBlocks_satisfy_equations [Fintype A.VertexComponent] (base : Tag w) (n : ℕ)
    (degree : ∀ t, Nat.card {v : H.V // t ∈ H.used v} = n) :
    (fun _ => 1 : A.VertexComponent → ℕ) ∈
      solutions (defect (BlockGluing.stars (fun u => B u)) base) := by
  classical
  let x : A.VertexComponent → ℕ := fun _ => 1
  let single : Vertices x ≃ A.VertexComponent :=
    Equiv.ofBijective Sigma.fst ⟨by
      rintro ⟨u,i⟩ ⟨v,j⟩ eq
      change u = v at eq
      subst v
      rw [Subsingleton.elim i j],fun u => ⟨⟨u,0⟩,rfl⟩⟩
  have degree_at (t : Tag w) :
      Nat.card {u : Vertices x // t ∈ (B u.1).phases} = n := by
    let occ : {u : Vertices x // t ∈ (B u.1).phases} ≃
        {v : (Q).V // t ∈ (Q).used v} := single.subtypeEquiv (fun _ => Iff.rfl)
    exact (Nat.card_congr occ).trans ((A.quotient_phase_count global separated t).trans (degree t))
  let M := A.inducedBlockMatching global separated essential folded read visited
  let port (k : PositiveEdgeBlock w) (b : Bool) :
      BlockGluing.Ports (fun u : Vertices x => B u.1) k b ≃ BlockGluing.Ports (fun u => B u) k b :=
    single.subtypeEquiv (fun _ => Iff.rfl)
  let m : BlockGluing.Matching (fun u : Vertices x => B u.1) :=
    ⟨fun k => (port k true).trans ((M.matchPort k).trans (port k false).symm)⟩
  exact (BlockGluing.equations_iff_matching (fun u => B u) x base).mpr
    ⟨⟨m⟩,fun t => (degree_at t).trans (degree_at base).symm⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.inducedBlockMatching
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.inducedBlocks_satisfy_equations

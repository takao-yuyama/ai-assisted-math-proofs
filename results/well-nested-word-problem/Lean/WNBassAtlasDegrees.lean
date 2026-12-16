import WNBassCylinderAtlas
namespace WellNestedWordProblem.BassSerre.CyclicVertex.CylinderAtlas
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G} (A:CylinderAtlas G)
abbrev Old:={o:Orbit A.a // A.side o=true}
theorem finite_orbits:Finite (Orbit A.a):=by
  obtain ⟨vs,cover⟩:=A.vertices
  apply WNPlane.finite_of_list (vs.map (orbitOf A.a))
  intro q
  obtain ⟨x,mem,g,eq⟩:=cover (A.d.point q)
  exact List.mem_map.mpr ⟨x,mem,(orbit_act A.a g x).symm.trans ((congrArg (orbitOf A.a) eq).trans (A.d.class_point q))⟩
noncomputable instance oldFintype:Fintype A.Old:=by let _:=A.finite_orbits; exact Fintype.ofFinite _
noncomputable instance circlesFintype:Fintype (Residues.Circles A.side):=by let _:=A.finite_orbits; exact Fintype.ofFinite _
noncomputable instance portsFintype (o:Orbit A.a):Fintype (Ports A.d o):=by let _:=finite_edge_classes A.edges; exact Fintype.ofFinite _
noncomputable def chosen (l:A.Old):Built A.d l.val:=(A.chart l.val l.property).choose
theorem shared (l:A.Old):(A.chosen l).leaf.generator=A.z:=(A.chart l.val l.property).choose_spec
noncomputable def target (l:A.Old) (i:Ports A.d l.val):Residues.Circles A.side:=
  ⟨far A.d l.val i,by rw [A.alternate,l.property]; rfl⟩
noncomputable def weight (l:A.Old) (i:Ports A.d l.val):ℕ:=
  A.index (A.target l i) (opposite A.d l.val i)
theorem attaches (l:A.Old) (i:Ports A.d l.val):Ratio.Same ((A.chosen l).leaf.marking.embed (value FreeGroup.of ((A.chosen l).leaf.words i)))
    ((A.base (A.target l i):G)^(A.weight l i)):=by
  apply (A.chosen l).leaf.attachment_degree i (A.base (A.target l i)) (A.weight l i)
  rw [A.shared]
  exact A.power (A.target l i) (opposite A.d l.val i)

variable (two:∀l:A.Old,(system (A.chosen l).leaf.words).MiddleTwoRegular (A.chosen l).leaf.maximum.gluing)
abbrev Pieces:=Piece A.d Subtype.val A.chosen two
abbrev Rim (p:A.Pieces two):=Boundaries A.d Subtype.val A.chosen two p
noncomputable abbrev lands (p:A.Pieces two) (j:A.Rim two p):Residues.Circles A.side:=at_ A.d Subtype.val A.chosen A.target two p j
noncomputable abbrev winding (p:A.Pieces two) (j:A.Rim two p):ℕ:=deg A.d Subtype.val A.chosen A.weight two p j
noncomputable abbrev row (p:A.Pieces two) (j:A.Rim two p):=periph A.d Subtype.val A.chosen two p j
theorem covered_pieces (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}):
    ∃K:Residues.Circles A.side→ℕ,(∀c,0<K c) ∧
      (∀(p:A.Pieces two) (j:A.Rim two p),A.winding two p j∣K (A.lands two p j) ∧ 3≤K (A.lands two p j)/A.winding two p j) ∧
      ∀p:A.Pieces two,∃(N:Subgroup (FreeGroup (Basis A.d Subtype.val A.chosen two p))) (_:N.Normal) (_:N.FiniteIndex),
        ∀(j:A.Rim two p) (s:FreeGroup (Basis A.d Subtype.val A.chosen two p)) (n:ℕ),s*(value FreeGroup.of (A.row two p j))^n*s⁻¹∈N ↔
          K (A.lands two p j)/A.winding two p j∣n:=
  simultaneous_degrees A.d Subtype.val A.chosen A.target (fun c=>(A.base c:G)) A.weight two A.attaches m wp A.infinite
    (fun l j=>A.positive _ _)
#print axioms covered_pieces
end WellNestedWordProblem.BassSerre.CyclicVertex.CylinderAtlas

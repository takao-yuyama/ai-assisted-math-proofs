import WellNestedWordProblem.RelativeSurfaceMaps.BlockPeripheralGraph
import WellNestedWordProblem.RelativeSurfaceMaps.VertexBlockLinks

/-! The physical links in the glued peripheral graph are exactly those of
the specified vertex blocks. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E U : Type} {w : Multiword I E} {B : U → VertexBlock w} [Finite U]
variable (M : Matching B) (u : U) (v : (B u).Vertex)

private theorem atLink_iff_atGraph [Fintype I] (t : Tag w) :
    t ∈ (B u).linkPhases v ↔ t ∈ M.peripheral.used ⟨u,v⟩ := by
  constructor
  · intro h
    obtain ⟨used,atSite⟩ := (B u).mem_linkPhases.mp h
    apply M.peripheral.mem_used.mpr
    let s : Visits B := ⟨u,⟨t,used⟩⟩
    exact ⟨s,(M.visitDart_site s).trans (congrArg (Sigma.mk u) atSite),rfl⟩
  · intro h
    obtain ⟨⟨z,r⟩,place,phase⟩ := M.peripheral.mem_used.mp h
    have site : (⟨z,(B z).site r⟩ : PhysicalVertices B) = ⟨u,v⟩ :=
      (M.visitDart_site ⟨z,r⟩).symm.trans place
    have same : z = u := congrArg Sigma.fst site
    subst z
    obtain ⟨r,used⟩ := r
    change r = t at phase
    subst r
    exact (B u).mem_linkPhases.mpr ⟨used,eq_of_heq (Sigma.mk.inj_iff.mp site).2⟩

private theorem read_atPhysical (d : Lit M.peripheral.E')
    (site : initialEnd M.peripheral.src M.peripheral.dst d = ⟨u,v⟩) :
    ∃ f : WellNestedWordProblem.GraphPair.Flag M.peripheral.Visit, M.peripheral.vertex f.1 = ⟨u,v⟩ ∧
      M.peripheral.flagDart f = d := by
  obtain ⟨s,read⟩ := M.peripheral_edgesRead d.1
  obtain ⟨f,hit,_⟩ := M.peripheral.flag_over s d read
  exact ⟨f,(M.peripheral.flag_origin f).symm.trans ((congrArg
    (initialEnd M.peripheral.src M.peripheral.dst) hit).trans site),hit⟩

private theorem localDart_site (d : {a : (B u).Dart // (B u).origin a = v}) :
    initialEnd M.peripheral.src M.peripheral.dst (M.rawDart.symm ⟨u,d.val⟩) = ⟨u,v⟩ := by
  change initialEnd M.source M.target (M.rawDart.symm ⟨u,d.val⟩) = _
  rw [M.initial_rawDart,Equiv.apply_symm_apply]
  exact congrArg (Sigma.mk u) d.property

/-- Changing coordinates from a local dart to the glued graph preserves its
physical vertex, even for loops and parallel edges. -/
noncomputable def localDarts :
    {a : (B u).Dart // (B u).origin a = v} ≃ M.peripheral.Darts ⟨u,v⟩ := by
  apply Equiv.ofBijective (fun a =>
    ⟨M.rawDart.symm ⟨u,a.val⟩,M.read_atPhysical u v _ (M.localDart_site u v a)⟩)
  constructor
  · intro a d eq
    have raw := congrArg Subtype.val eq
    have same : (⟨u,a.val⟩ : RawDarts B) = ⟨u,d.val⟩ := M.rawDart.symm.injective raw
    exact Subtype.ext (Sigma.mk.inj_iff.mp same).2.eq
  · intro d
    have there := (M.initial_rawDart d.val).symm.trans (M.peripheral.dart_origin ⟨u,v⟩ d)
    rcases raw : M.rawDart d.val with ⟨z,a⟩
    rw [raw] at there
    have atSite : (⟨z,(B z).origin a⟩ : PhysicalVertices B) = ⟨u,v⟩ := there
    have block : z = u := congrArg Sigma.fst atSite
    subst z
    let k : {a : (B u).Dart // (B u).origin a = v} := ⟨a,(Sigma.mk.inj_iff.mp atSite).2.eq⟩
    refine ⟨k,Subtype.ext ?_⟩
    apply M.rawDart.injective
    rw [Equiv.apply_symm_apply]
    exact raw.symm

@[simp] theorem localDarts_val (d : {a : (B u).Dart // (B u).origin a = v}) :
    (M.localDarts u v d).val = M.rawDart.symm ⟨u,d.val⟩ := rfl

variable [Fintype I]

/-- The reference to every individual marked turn and each of its two
flags is preserved by the gluing. -/
noncomputable def localTurnEquiv :
    LocalPiece.TurnEquiv ((B u).link v) (M.peripheral.localPiece ⟨u,v⟩) := by
  have phases : ((B u).link v).used = (M.peripheral.localPiece ⟨u,v⟩).used :=
    Finset.ext (M.atLink_iff_atGraph u v)
  refine ⟨phases,M.localDarts u v,?_⟩
  intro t h b
  let s : M.peripheral.Visit := ⟨u,⟨t,((B u).mem_linkPhases.mp h).choose⟩⟩
  have site : M.peripheral.vertex s = ⟨u,v⟩ :=
    (M.visitDart_site s).trans (congrArg (Sigma.mk u) ((B u).mem_linkPhases.mp h).choose_spec)
  let used : t ∈ M.peripheral.used ⟨u,v⟩ := (M.atLink_iff_atGraph u v t).mp h
  have read := M.peripheral.visit_eq ⟨u,v⟩ t used s site rfl
  apply Subtype.ext
  apply M.rawDart.injective
  let d := ((B u).link v).endpoint t h b
  calc
    M.rawDart (M.localDarts u v d).val = ⟨u,d.val⟩ :=
      M.rawDart.apply_symm_apply _
    _ = physicalOwner B (visitFlag B s b) := congrArg (Sigma.mk u) ((B u).link_owner v t h b)
    _ = M.rawDart (M.peripheral.flagDart (s,b)) := (M.peripheral_flag_owner s b).symm
    _ = M.rawDart (M.peripheral.flagDart (M.peripheral.visitOf ⟨u,v⟩ t used,b)) :=
      congrArg (fun s : M.peripheral.Visit => M.rawDart (M.peripheral.flagDart (s,b))) read.symm

theorem local_links (uncut : ((B u).link v).Uncut)
    (connected : ∀ d e : ((B u).link v).V, ((B u).link v).component d = ((B u).link v).component e) :
    let L := M.peripheral.localPiece ⟨u,v⟩
    L.Uncut ∧ ∀ d e : L.V, L.component d = L.component e :=
  ⟨(M.localTurnEquiv u v).uncut uncut,(M.localTurnEquiv u v).connected connected⟩

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.localTurnEquiv
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.local_links

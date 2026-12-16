import WellNestedWordProblem.AnnulusSplitting.EdgePathApproximation

/-! The finite simplicial presentation has the intended fundamental group.
Its monodromy is inverse to the map supplied by the presentation's relations. -/

namespace WellNestedWordProblem.AnnulusSplitting.Presentation

open SimpleGraph WNExternal.OpenAI.Polyhedron
open Path.Homotopic.Quotient (mk_trans mk_refl refl_trans trans_refl trans_symm symm_trans trans_assoc)
open WellNestedWordProblem.Geometry.Electric.Combing (ordinaryWord)

noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {K : AbstractSimplicialComplex V}

local notation "pc" => Path.Homotopic.Quotient.mk

private abbrev VertexPath (K : AbstractSimplicialComplex V) (x y : V) :=
  Path.Homotopic.Quotient (vertex K x) (vertex K y)

private def edgeClass {x y : V} (e : {x,y} ∈ K.faces) : VertexPath K x y :=
  pc (edgePath e)

omit [Fintype V] in
private lemma triangle_edge {s : Finset V} (f : s ∈ K.faces) {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    {x,y} ∈ K.faces :=
  (K.isRelLowerSet_faces f).2 (by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption) (by simp)

private theorem edgeClass_trans {x y z : V} (face : {x,y,z} ∈ K.faces)
    (xy : {x,y} ∈ K.faces) (yz : {y,z} ∈ K.faces) (xz : {x,z} ∈ K.faces) :
    (edgeClass xy).trans (edgeClass yz) = edgeClass xz := by
  rw [edgeClass, edgeClass, edgeClass, ← mk_trans]
  exact Path.Homotopic.Quotient.eq.mpr (edgePath_triangle face)

private theorem edgeClass_refl (x : V) (f : {x,x} ∈ K.faces) :
    edgeClass f = Path.Homotopic.Quotient.refl (vertex K x) :=
  Path.Homotopic.Quotient.eq.mpr (edgePath_homotopic_refl x f)

variable {b : V}

private def basedClass (access : ∀ x, VertexPath K b x) {x y : V} (p : VertexPath K x y) :
    (FundamentalGroup (Carrier K) (vertex K b))ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (((access x).trans p).trans (access y).symm))

omit [DecidableEq V] in
private theorem basedClass_trans (access : ∀ x, VertexPath K b x) {x y z : V}
    (p : VertexPath K x y) (q : VertexPath K y z) :
    basedClass access p * basedClass access q = basedClass access (p.trans q) := by
  apply MulOpposite.unop_injective
  change (((access x).trans p).trans (access y).symm).trans
    (((access y).trans q).trans (access z).symm) =
      ((access x).trans (p.trans q)).trans (access z).symm
  simp only [trans_assoc]
  rw [← trans_assoc (access y).symm (access y) _, symm_trans, refl_trans]

omit [DecidableEq V] in
private theorem basedClass_unit (access : ∀ x, VertexPath K b x) {x y : V}
    (p : VertexPath K x y) (h : (access x).trans p = access y) :
    basedClass access p = 1 := by
  apply MulOpposite.unop_injective
  change ((access x).trans p).trans (access y).symm = Path.Homotopic.Quotient.refl (vertex K b)
  rw [h, trans_symm]

/-- Label an edge by the loop obtained by going from the base vertex to
its origin, traversing the edge, and returning from its destination. -/
private def voltageFromPaths (access : ∀ x, VertexPath K b x) :
    Voltage K (FundamentalGroup (Carrier K) (vertex K b))ᵐᵒᵖ := by
  classical
  refine
    { value := fun x y => if e : {x,y} ∈ K.faces then basedClass access (edgeClass e) else 1
      self := ?_
      triangle := ?_ }
  · intro x
    have f : {x,x} ∈ K.faces := by simpa using K.singleton_mem x
    rw [dite_eq_left f, edgeClass_refl]
    exact basedClass_unit access _ (trans_refl _)
  · intro x y z f
    have xy : {x,y} ∈ K.faces := triangle_edge f (by simp) (by simp)
    have yz : {y,z} ∈ K.faces := triangle_edge f (by simp) (by simp)
    have xz : {x,z} ∈ K.faces := triangle_edge f (by simp) (by simp)
    rw [dite_eq_left xy, dite_eq_left yz, dite_eq_left xz, basedClass_trans, edgeClass_trans f xy yz xz]

private theorem voltageFromPaths_edge (access : ∀ x, VertexPath K b x) {x y : V}
    (e : {x,y} ∈ K.faces) : (voltageFromPaths access).value x y = basedClass access (edgeClass e) := by
  classical
  exact dite_eq_left e

private theorem voltageFromPaths_unit (access : ∀ x, VertexPath K b x) {x y : V}
    (e : {x,y} ∈ K.faces) (h : (access x).trans (edgeClass e) = access y) :
    (voltageFromPaths access).value x y = 1 :=
  (voltageFromPaths_edge access e).trans (basedClass_unit access _ h)

private theorem walkValue_voltageFromPaths (access : ∀ x, VertexPath K b x)
    {x y : V} (p : (baseGraph K).Walk x y) :
    walkValue (voltageFromPaths access) p = basedClass access (pc (walkPath p)) := by
  induction p with
  | nil =>
    rw [walkValue_nil, walkPath, mk_refl, basedClass_unit access _ (trans_refl _)]
  | cons e p ih =>
    rw [walkValue_cons, voltageFromPaths_edge access e.2, ih, basedClass_trans, walkPath, mk_trans]
    rfl

variable {T : Type} [DecidableEq T] [Fintype T]

private def firstAccess (words : List (List (T × Bool))) (t : T) :
    VertexPath (markedComplex words) (markedRoot words) (old (attachingWalks words) (Generators.first T t)) :=
  edgeClass ((oldGraphHom (attachingWalks words)).map_rel' (Generators.startAdj t)).2

private def oldAccess (words : List (List (T × Bool))) :
    ∀ x : Generators.Vertex T, VertexPath (markedComplex words) (markedRoot words) (old (attachingWalks words) x)
  | .inl () => Path.Homotopic.Quotient.refl _
  | .inr (.inl t) => firstAccess words t
  | .inr (.inr t) => (firstAccess words t).trans
      (edgeClass ((oldGraphHom (attachingWalks words)).map_rel' (Generators.middleAdj t)).2)

private def rimAccess (words : List (List (T × Bool))) (r : RelatorIndex words)
    (i : Fin ((attachingWalks words) r).path.length) :
    VertexPath (markedComplex words) (markedRoot words) (rim (attachingWalks words) r i) :=
  (oldAccess words (((attachingWalks words) r).baseVertex i)).trans
    (edgeClass (rim_adj_old (attachingWalks words) r i).2).symm

private def markedAccess (words : List (List (T × Bool))) :
    ∀ x : MarkedVertex words, VertexPath (markedComplex words) (markedRoot words) x
  | .inl x => oldAccess words x
  | .inr (.inl ⟨r, i⟩) => rimAccess words r i
  | .inr (.inr r) => (rimAccess words r ((attachingWalks words) r).first).trans
      (edgeClass (center_adj_rim (attachingWalks words) r ((attachingWalks words) r).first).2).symm

private theorem markedAccess_normalized (words : List (List (T × Bool))) :
    DiskNormalized (attachingWalks words) (voltageFromPaths (markedAccess words)) where
  rim_to_old r i := by
    let e := (rim_adj_old (attachingWalks words) r i).2
    apply voltageFromPaths_unit _ e
    change ((oldAccess words _).trans (edgeClass e).symm).trans (edgeClass e) = oldAccess words _
    rw [trans_assoc, symm_trans, trans_refl]
  center_to_first r := by
    let i := ((attachingWalks words) r).first
    let e := (center_adj_rim (attachingWalks words) r i).2
    apply voltageFromPaths_unit _ e
    change ((rimAccess words r i).trans (edgeClass e).symm).trans (edgeClass e) = rimAccess words r i
    rw [trans_assoc, symm_trans, trans_refl]

private theorem markedAccess_start_unit (words : List (List (T × Bool))) (t : T) :
    (voltageFromPaths (markedAccess words)).value
      (markedRoot words) (old (attachingWalks words) (Generators.first T t)) = 1 := by
  apply voltageFromPaths_unit _ ((oldGraphHom (attachingWalks words)).map_rel' (Generators.startAdj t)).2
  exact refl_trans _

private theorem markedAccess_middle_unit (words : List (List (T × Bool))) (t : T) :
    (voltageFromPaths (markedAccess words)).value
      (old (attachingWalks words) (Generators.first T t)) (old (attachingWalks words) (Generators.second T t)) = 1 := by
  apply voltageFromPaths_unit _ ((oldGraphHom (attachingWalks words)).map_rel' (Generators.middleAdj t)).2
  rfl

private theorem walkValue_markedAccess (words : List (List (T × Bool)))
    (p : (baseGraph (markedComplex words)).Walk (markedRoot words) (markedRoot words)) :
    walkValue (voltageFromPaths (markedAccess words)) p =
      MulOpposite.op (FundamentalGroup.fromPath (pc (walkPath p))) := by
  rw [walkValue_voltageFromPaths, basedClass]
  change MulOpposite.op (FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.refl _).trans (pc (walkPath p))).trans
      (Path.Homotopic.Quotient.refl _))) = _
  rw [refl_trans, trans_refl]

variable {G : Type} [Group G]

/-- Null words in the signed presentation give null-homotopic geometric
edge loops. The path classes themselves provide the extending labels. -/
theorem marked_edge_loop_null (ev : T → G) (words : List (List (T × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift ev (ordinaryWord w) = 1)
    (surjective : Function.Surjective (FreeGroup.lift ev))
    (kernel : (FreeGroup.lift ev).ker = Subgroup.normalClosure (relatorSet words))
    (p : (baseGraph (markedComplex words)).Walk (markedRoot words) (markedRoot words))
    (label : walkValue (markedVoltage ev words valid) p = 1) :
    (walkPath p).Homotopic (Path.refl (vertex (markedComplex words) (markedRoot words))) := by
  let A := attachingWalks words
  let W := voltageFromPaths (markedAccess words)
  let lab (t : T) := W.value (old A (Generators.second T t)) (markedRoot words)
  have agrees {x y : Generators.Vertex T} (e : (baseGraph (Generators.complex T)).Adj x y) :
      W.value (old A x) (old A y) = (Generators.voltage lab).value x y :=
    Generators.voltage_agrees_of_generator_edges A W lab (markedAccess_start_unit words)
      (markedAccess_middle_unit words) (fun _ => rfl) e
  obtain ⟨f, hf, _⟩ := (marked_voltage_iff_hom ev words surjective kernel lab).mp ⟨W, fun e => agrees e⟩
  let v := markedVoltage ev words valid
  let W' := mapVoltage f v
  have nv : DiskNormalized A v := extendVoltage_diskNormalized A (Generators.voltage ev) _
  have nv' : DiskNormalized A W' :=
    ⟨fun r i => (congrArg f (nv.rim_to_old r i)).trans (map_one f),
      fun r => (congrArg f (nv.center_to_first r)).trans (map_one f)⟩
  have oldEq {x y} (e : (baseGraph (Generators.complex T)).Adj x y) :
      W.value (old A x) (old A y) = W'.value (old A x) (old A y) := by
    change W.value (old A x) (old A y) = f ((Generators.voltage ev).value x y)
    rw [agrees e, ← Generators.voltage_value_map f ev x y, funext hf]
  have zero : walkValue W p = 1 := by
    rw [walkValue_congr (diskNormalized_agree_on_edges A (markedAccess_normalized words) nv' oldEq) p]
    exact (walkValue_mapVoltage f v p).trans ((congrArg f label).trans (map_one f))
  exact Path.Homotopic.Quotient.eq.mp (MulOpposite.op_injective
    ((walkValue_markedAccess words p).symm.trans zero))

theorem marked_fundamentalGroupToGroup_injective (ev : T → G) (words : List (List (T × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift ev (ordinaryWord w) = 1)
    (surjective : Function.Surjective (FreeGroup.lift ev))
    (kernel : (FreeGroup.lift ev).ker = Subgroup.normalClosure (relatorSet words)) :
    Function.Injective (fundamentalGroupToGroup (markedVoltage ev words valid) (markedRoot words)) :=
  injective_of_null_edge_walks _ _ (marked_edge_loop_null ev words valid surjective kernel)

/-- The monodromy realizes the chosen finite presentation as the fundamental group. -/
def markedFundamentalGroupEquiv (ev : T → G) (words : List (List (T × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift ev (ordinaryWord w) = 1)
    (surjective : Function.Surjective (FreeGroup.lift ev))
    (kernel : (FreeGroup.lift ev).ker = Subgroup.normalClosure (relatorSet words)) :
    FundamentalGroup (Carrier (markedComplex words)) (vertex (markedComplex words) (markedRoot words))
      ≃* Gᵐᵒᵖ :=
  MulEquiv.ofBijective _ ⟨marked_fundamentalGroupToGroup_injective ev words valid surjective kernel,
    marked_fundamentalGroupToGroup_surjective ev words valid surjective⟩

end

end WellNestedWordProblem.AnnulusSplitting.Presentation

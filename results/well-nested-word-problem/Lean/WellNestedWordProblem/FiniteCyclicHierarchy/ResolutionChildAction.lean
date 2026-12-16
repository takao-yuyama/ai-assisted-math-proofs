import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionMoves
import WellNestedWordProblem.FiniteCyclicHierarchy.ConnectedPiece

/-! The stabilizer of a resolution vertex acts on the corresponding
connected component of the local complex. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open SimpleGraph
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)
variable (faces : Nonempty P.Face)

local instance instMulActionV_wNCyclicHierarchyResolutionChildAction : MulAction G P.V := P.action
local instance instMulActionV_wNCyclicHierarchyResolutionChildAction_1 : MulAction G S.V := S.vertexAction
noncomputable abbrev ChildStab (u : L.Node) : Subgroup G :=
  let _ := L.nodeAction faces
  MulAction.stabilizer G u

abbrev ChildVertex (u : L.Node) := u.snd.supp

noncomputable def childComplex (u : L.Node) : Complex (L.ChildVertex u) :=
  (L.localComplex u.fst).connectedPiece u.snd

def pack (u : L.Node) (x : L.ChildVertex u) : L.Site := ⟨u.fst, x.val⟩

theorem pack_injective (u : L.Node) : Function.Injective (L.pack u) := by
  intro x y same
  exact Subtype.ext (eq_of_heq (Sigma.ext_iff.mp same).2)

theorem pack_node (u : L.Node) (v : L.ChildVertex u) : L.toNode (L.pack u v) = u :=
  congrArg (Sigma.mk u.fst) v.property

def unpack (u : L.Node) (s : L.Site) (h : L.toNode s = u) : L.ChildVertex u := by
  obtain ⟨m, c⟩ := u
  obtain ⟨n, v⟩ := s
  have eq : n = m := congrArg Sigma.fst h
  subst n
  exact ⟨v, eq_of_heq (Sigma.ext_iff.mp h).2⟩

theorem pack_unpack (u : L.Node) (s : L.Site) (h : L.toNode s = u) :
    L.pack u (L.unpack u s h) = s := by
  obtain ⟨m, c⟩ := u
  obtain ⟨n, v⟩ := s
  have eq : n = m := congrArg Sigma.fst h
  subst n
  rfl

private noncomputable def moveChild (u : L.Node) (g : L.ChildStab faces u) (v : L.ChildVertex u) :
    L.ChildVertex u :=
  L.unpack u (L.moveSite g.val (L.pack u v)) (by
    rw [← L.toNode_move, L.pack_node]
    exact g.property)

theorem pack_moveChild (u : L.Node) (g : L.ChildStab faces u) (v : L.ChildVertex u) :
    L.pack u (L.moveChild faces u g v) = L.moveSite g.val (L.pack u v) :=
  L.pack_unpack u _ _

@[instance_reducible] noncomputable def childAction (u : L.Node) :
    MulAction (L.ChildStab faces u) (L.ChildVertex u) where
  smul := L.moveChild faces u
  one_smul v := by
    let _ := L.siteAction faces
    apply L.pack_injective u
    change L.pack u (L.moveChild faces u 1 v) = L.pack u v
    exact (L.pack_moveChild faces u 1 v).trans (one_smul G _)
  mul_smul g h v := by
    let _ := L.siteAction faces
    apply L.pack_injective u
    change L.pack u (L.moveChild faces u (g * h) v) =
      L.pack u (L.moveChild faces u g (L.moveChild faces u h v))
    rw [L.pack_moveChild, L.pack_moveChild, L.pack_moveChild]
    exact mul_smul g.val h.val _

theorem pack_smul (u : L.Node) (g : L.ChildStab faces u) (v : L.ChildVertex u) :
    let _ := L.childAction faces u
    L.pack u (g • v) = L.moveSite g.val (L.pack u v) :=
  L.pack_moveChild faces u g v

private theorem local_adj_of_pack {u : L.Node} {x y : L.ChildVertex u}
    {m : S.V} {v w : L.LocalVertex m} (adj : (L.localComplex m).graph.Adj v w)
    (left : (⟨m, v⟩ : L.Site) = L.pack u x) (right : (⟨m, w⟩ : L.Site) = L.pack u y) :
    (L.childComplex u).graph.Adj x y := by
  have pos : m = u.fst := congrArg Sigma.fst left
  subst m
  have vx : v = x.val := eq_of_heq (Sigma.ext_iff.mp left).2
  have wy : w = y.val := eq_of_heq (Sigma.ext_iff.mp right).2
  change (L.localComplex u.fst).graph.Adj x.val y.val
  rwa [vx, wy] at adj

theorem local_face_of_pack {u : L.Node} {x y z : L.ChildVertex u}
    {m : S.V} {v w p : L.LocalVertex m} (tri : (L.localComplex m).face v w p)
    (left : (⟨m, v⟩ : L.Site) = L.pack u x) (mid : (⟨m, w⟩ : L.Site) = L.pack u y)
    (right : (⟨m, p⟩ : L.Site) = L.pack u z) : (L.childComplex u).face x y z := by
  have pos : m = u.fst := congrArg Sigma.fst left
  subst m
  have vx : v = x.val := eq_of_heq (Sigma.ext_iff.mp left).2
  have wy : w = y.val := eq_of_heq (Sigma.ext_iff.mp mid).2
  have pz : p = z.val := eq_of_heq (Sigma.ext_iff.mp right).2
  change (L.localComplex u.fst).face x.val y.val z.val
  rwa [vx, wy, pz] at tri

theorem child_preserves (u : L.Node) :
    let _ := L.childAction faces u
    (L.childComplex u).Preserves (G := L.ChildStab faces u) := by
  dsimp only
  let _ := L.childAction faces u
  constructor
  · intro g x y adj
    exact L.local_adj_of_pack (L.moveLocal_adj g.val adj)
      (L.pack_smul faces u g x).symm (L.pack_smul faces u g y).symm
  · intro g x y z tri
    exact L.local_face_of_pack (L.moveLocal_face g.val tri)
      (L.pack_smul faces u g x).symm (L.pack_smul faces u g y).symm (L.pack_smul faces u g z).symm

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement

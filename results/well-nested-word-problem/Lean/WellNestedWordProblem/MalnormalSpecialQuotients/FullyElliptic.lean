import WellNestedWordProblem.MalnormalSpecialQuotients.EllipticSplitting
import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleKernels

/-! Full peripheral ellipticity on the edge groups of a tree splitting
implies fullness on the vertex groups, and therefore compatibility
of all these groups with every choice of peripheral filling. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open SimpleGraph
open WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G V I:Type} [Group G] [MulAction G V] {X:SimpleGraph V}

private theorem distance_invariant (tree:X.IsTree)
    (mv:∀g:G,∀{x y},X.Adj x y→X.Adj (g•x) (g•y)) (g:G) (a b:V) :
    X.dist (g•a) (g•b)=X.dist a b := by
  have short (g:G) (a b:V) : X.dist (g•a) (g•b) ≤ X.dist a b := by
    let f:X→g X := ⟨(g•·), fun h=>mv g h⟩
    obtain ⟨p,_,len⟩ := tree.connected.exists_path_of_dist a b
    exact (X.dist_le (p.map f)).trans (by rw [Walk.length_map,len])
  exact le_antisymm (short g a b) (by simpa using short g⁻¹ (g•a) (g•b))

/-- The common stabilizer of two distinct vertices fixes the edge
from the second vertex towards the first. -/
theorem common_stabilizer_at_incident_edge
    (tree : X.IsTree) (mv : ∀ g : G, ∀ {x y}, X.Adj x y → X.Adj (g • x) (g • y))
    (A : Subgroup G) (o v : V) (fix : A ≤ MulAction.stabilizer G o) (same : v ≠ o) :
    ∃ w, X.Adj v w ∧ A ⊓ MulAction.stabilizer G v ≤ MulAction.stabilizer G w := by
  obtain ⟨w,edge,dist⟩ := WNPlane.TreeAction.down tree o v same
  refine ⟨w,edge,?_⟩
  intro g hg
  have eo : g•o=o := fix hg.1
  have ev : g•v=v := hg.2
  apply WNPlane.TreeAction.down_unique tree o v (g•w) w _ edge _ dist
  · simpa only [ev] using mv g edge
  · have eq := distance_invariant tree mv g o w
    rw [eo] at eq
    omega

theorem vertex_full_of_edge_full (tree:X.IsTree) (mv:∀g:G,∀{x y},X.Adj x y→X.Adj (g•x) (g•y))
    (A:Subgroup G) (o:V) (fix:A≤MulAction.stabilizer G o)
    (full:∀x y:V,X.Adj x y → Infinite (A⊓(MulAction.stabilizer G x⊓MulAction.stabilizer G y) : Subgroup G) →
      A≤MulAction.stabilizer G x⊓MulAction.stabilizer G y) (v:V)
    (live:Infinite (A⊓MulAction.stabilizer G v : Subgroup G)) : A≤MulAction.stabilizer G v := by
  by_cases same:v=o
  · exact same ▸ fix
  obtain ⟨w,edge,at_w⟩ := common_stabilizer_at_incident_edge tree mv A o v fix same
  have all : A⊓(MulAction.stabilizer G v⊓MulAction.stabilizer G w) = A⊓MulAction.stabilizer G v := by
    apply le_antisymm (fun _ h=>⟨h.1,h.2.1⟩)
    intro g hg
    exact ⟨hg.1,hg.2,at_w hg⟩
  exact (full v w edge (all ▸ live)).trans inf_le_left

def Full (P:I→Subgroup G) (H:Subgroup G) : Prop :=
  ∀i (x:G),Infinite (P i⊓H.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) →
    ∀n:P i,x*n.val*x⁻¹∈H

theorem vertex_full (tree:X.IsTree) (mv:∀g:G,∀{x y},X.Adj x y→X.Adj (g•x) (g•y))
    (P:I→Subgroup G) (at_:∀i,∃o:V,P i≤MulAction.stabilizer G o)
    (edge:∀x y:V,X.Adj x y → Full P (MulAction.stabilizer G x⊓MulAction.stabilizer G y)) (v:V) :
    Full P (MulAction.stabilizer G v) := by
  intro i x live
  have conj (z:V) : (MulAction.stabilizer G z).map (MulAut.conj x⁻¹).toMonoidHom=MulAction.stabilizer G (x⁻¹•z) :=
    (MulAction.stabilizer_smul_eq_stabilizer_map_conj ..).symm
  rw [conj] at live
  obtain ⟨o,fix⟩ := at_ i
  have f (u w:V) (e:X.Adj u w) (l:Infinite (P i⊓(MulAction.stabilizer G u⊓MulAction.stabilizer G w) : Subgroup G)) :
      P i≤MulAction.stabilizer G u⊓MulAction.stabilizer G w := by
    have same : (MulAction.stabilizer G u⊓MulAction.stabilizer G w).map (MulAut.conj (1:G)⁻¹).toMonoidHom=
      MulAction.stabilizer G u⊓MulAction.stabilizer G w := by
      ext a
      constructor
      · rintro ⟨b,hb,rfl⟩; simpa [MulAut.conj_apply] using hb
      · exact fun ha=>⟨a,ha,by simp⟩
    have h := edge u w e i 1 (by rw [same]; exact l)
    intro g hg
    simpa only [one_mul,inv_one,mul_one] using h ⟨g,hg⟩
  have covers := vertex_full_of_edge_full tree mv (P i) o fix f (x⁻¹•v) live
  intro p
  have e : p.val•(x⁻¹•v)=x⁻¹•v := covers p.property
  change (x*p.val*x⁻¹)•v=v
  simp only [mul_smul,e,smul_inv_smul]

#print axioms common_stabilizer_at_incident_edge
#print axioms vertex_full
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling


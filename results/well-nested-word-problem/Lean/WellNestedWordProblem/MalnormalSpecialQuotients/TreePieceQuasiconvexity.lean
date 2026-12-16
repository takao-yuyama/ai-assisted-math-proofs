import WellNestedWordProblem.MalnormalSpecialQuotients.OrderedWordEdgeVisits
import WNGeometryQuasiconvexEdgeChains

/-! A family of quasiconvex wall pieces on a subtree gives
quasiconvexity of the group near that family. Along an ambient
geodesic the actual edge transporter cosets supply the ordered
windows for the proof. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))

set_option maxHeartbeats 640000 in
theorem quasiconvex_group_near_pieces_on_tree_path (tree : X.IsTree) (m : Marking ev)
    (C Q K B J R : ℕ) (hyp : Rips.FourPoint (wordDistance m) C) (base : V) (e : X.Dart)
    (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty)
    (H : Subgroup G) (S : Set V) (P : V → Set G)
    (starts : ∀ h∈H,h • base∈S ∧ h∈P (h • base))
    (paths : ∀ x∈S,∀ y∈S,∃ p : X.Walk x y,p.IsPath ∧ ∀ z∈p.support,z∈S)
    (pieceConvex : ∀ v∈S,SetConvex (wordDistance m) (P v) K)
    (edgeConvex : ∀ d : X.Dart,SetConvex (wordDistance m) (edgeTransporters moves e d) Q)
    (overlap : ∀ d e' : X.Dart, d.edge≠e'.edge →
      ∀ u∈edgeTransporters moves e e',∀ v∈edgeTransporters moves e e',
        NearSet (wordDistance m) (edgeTransporters moves e d) u (Q+12*C+Q+1) →
        NearSet (wordDistance m) (edgeTransporters moves e d) v (Q+12*C+Q+1) →
        (wordDistance m).d u v≤B)
    (meets : ∀ d : X.Dart,d.fst∈S → d.snd∈S →
      (edgeTransporters moves e d∩P d.fst).Nonempty ∧ (edgeTransporters moves e d∩P d.snd).Nonempty)
    (transfer : ∀ d : X.Dart,d.fst∈S → d.snd∈S →
      ∀ z∈edgeTransporters moves e d,NearSet (wordDistance m) (P d.fst) z (Q+6*C+1+K) →
        NearSet (wordDistance m) (P d.snd) z J)
    (nearby : ∀ v∈S,∀ a∈P v,NearSet (wordDistance m) H a R) :
    ∃ bound,IsQuasiconvex m H bound := by
  classical
  obtain ⟨M,visits⟩ := ordered_visits_to_edge_transporters moves tree m base e one
  let Z := 3*M+C+(max (2*(Q+8*C+1)) (max B (2*(Q+12*C+Q+1)))+Q+6*C+1)+max (Q+6*C+1+K) J
  refine ⟨3*Z+C+K+R,?_⟩
  intro p inH atH k kk
  obtain ⟨pStart,inP⟩ := starts p.first inH
  obtain ⟨pEnd,inP'⟩ := starts p.last atH
  obtain ⟨path,simple,inside⟩ := paths (p.first • base) pStart (p.last • base) pEnd
  let n := path.darts.length
  let Q' (i : ℕ) := P (path.getVert i)
  let A (i : ℕ) := if h : i<n then edgeTransporters moves e path.darts[i] else ∅
  have within (i : ℕ) (_ : i≤n) : path.getVert i∈S :=
    inside _ (path.getVert_mem_support i)
  have asEdge (i : ℕ) (hi : i<n) : A i=edgeTransporters moves e path.darts[i] := dite_eq_left hi
  have info (i : ℕ) (hi : i<n) :
      path.darts[i].fst=path.getVert i ∧ path.darts[i].snd=path.getVert (i+1) :=
    by rw [Walk.darts_getElem_eq_getVert i hi]; exact ⟨rfl,rfl⟩
  have qc (i : ℕ) (hi : i≤n) : SetConvex (wordDistance m) (Q' i) K := pieceConvex _ (within i hi)
  have qe (i : ℕ) (hi : i<n) : SetConvex (wordDistance m) (A i) Q := by rw [asEdge i hi];exact edgeConvex _
  have co (i : ℕ) (hi : i+1<n) (u : G) (hu : u∈A (i+1)) (v : G) (hv : v∈A (i+1))
      (nearU : NearSet (wordDistance m) (A i) u (Q+12*C+Q+1))
      (nearV : NearSet (wordDistance m) (A i) v (Q+12*C+Q+1)) : (wordDistance m).d u v≤B := by
    have edgeRead := path.edges_eq_map_darts
    have nodup := simple.isTrail.edges_nodup
    rw [edgeRead,List.nodup_iff_pairwise_ne,List.pairwise_map] at nodup
    have diff := (List.pairwise_iff_getElem.mp nodup) i (i+1) (by omega) hi (by omega)
    rw [asEdge (i+1) hi] at hu hv
    rw [asEdge i (by omega)] at nearU nearV
    exact overlap _ _ diff u hu v hv nearU nearV
  have fst : p.first∈Q' 0 := by change p.first∈P (path.getVert 0);rw [path.getVert_zero];exact inP
  have lst : p.last∈Q' n := by
    change p.last∈P (path.getVert path.darts.length)
    rw [path.length_darts,path.getVert_length]
    exact inP'
  have hit (i : ℕ) (hi : i<n) : (A i∩Q' i).Nonempty ∧ (A i∩Q' (i+1)).Nonempty := by
    obtain ⟨l,r⟩ := info i hi
    have step := meets path.darts[i] (l.symm ▸ within i hi.le) (r.symm ▸ within (i+1) (by omega))
    rw [l,r] at step
    rw [asEdge i hi]
    exact step
  have across (i : ℕ) (hi : i<n) (z : G) (hz : z∈A i)
      (near : NearSet (wordDistance m) (Q' i) z (Q+6*C+1+K)) :
      NearSet (wordDistance m) (Q' (i+1)) z J := by
    obtain ⟨l,r⟩ := info i hi
    have step := transfer path.darts[i] (l.symm ▸ within i hi.le) (r.symm ▸ within (i+1) (by omega))
    rw [l,r] at step
    exact step z (asEdge i hi ▸ hz) near
  obtain ⟨t,zero,order,limit,cross⟩ := visits p path simple
  have reaches (i : ℕ) (hi : i<n) : NearSet (wordDistance m) (A i) (p.v (t (i+1))) M := by
    rw [asEdge i hi]; exact cross i hi
  obtain ⟨i,hi,near⟩ := geodesic_near_quasiconvex_pieces_along_edge_chain (OrdinaryHyperbolicity.geodesic m)
    C Q K B M J hyp Q' A n p qc qe co fst lst (fun i h=>(hit i h).1) (fun i h=>(hit i h).2)
    across t zero order limit reaches k kk
  obtain ⟨v,hv,close⟩ := near
  exact near_set_of_near_point close (nearby _ (within i hi) v hv)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.quasiconvex_group_near_pieces_on_tree_path

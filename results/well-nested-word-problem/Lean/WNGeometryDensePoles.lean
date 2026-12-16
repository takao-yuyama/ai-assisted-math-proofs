import WNGeometryBoundaryTriples
import WNGeometryLinkedPairs

/-! On the actual word-metric boundary, a full group-invariant set
containing two distinct points is dense. In particular a connected
orbit of crossing rational cuts gives a dense family all of whose pairs
are cut pairs. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.Walls.Product
variable {Y:Type} [TopologicalSpace Y]

def PoleCut.map (A:PoleCut Y) (f:Y≃ₜY):PoleCut Y where
  p:=f A.p
  q:=f A.q
  ne:=f.injective.ne A.ne
  cut:=by
    intro con; apply A.cut; apply f.isPreconnected_image.mp
    rw [f.image_compl]; simpa [Set.image_insert_eq] using con
  pNoncut:=by
    have con:=f.isPreconnected_image.mpr A.pNoncut
    simpa [f.image_compl] using con
  qNoncut:=by
    have con:=f.isPreconnected_image.mpr A.qNoncut
    simpa [f.image_compl] using con

theorem PoleCut.map_points (A:PoleCut Y) (f:Y≃ₜY):(A.map f).points=f '' A.points:=by
  simp [PoleCut.map,PoleCut.points]

attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

include hyp in
theorem two_separate (a b:X) (ab:a≠b):∃k:Nat,∀z:X,¬Close z a k ∨ ¬Close z b k:=by
  let _ : T2Space X:=hausdorff_boundary m C hyp
  obtain ⟨k₀,sparse⟩:=(isClosed_singleton.isOpen_compl (s:=({b}:Set X))) a ab
  let k:=k₀+C
  have rare (z:X):¬Close z a k ∨ ¬Close z b k:=by
    by_cases za:Close z a k
    · right; intro zb
      have az:Close a z k:=by
        obtain ⟨n,f⟩:=za; refine ⟨n,fun i j hi hj=>?_⟩
        have f':=f j i hj hi; unfold SequenceBoundary.Deep at f' ⊢
        rw [(wordDistance m).symm]; omega
      exact sparse b (both_comp C hyp 1 k₀ az zb) rfl
    · exact Or.inl za
  exact ⟨k,rare⟩

theorem dense_invariant (S:Set X) (a b:X) (ab:a≠b) (sa:a∈S) (sb:b∈S)
    (inv:∀g:G,∀x∈S,α g x∈S):Dense S:=by
  apply dense_iff_inter_open.mpr
  rintro U op ⟨p,hp⟩
  obtain ⟨j,ball⟩:=op p hp
  obtain ⟨k,rare⟩:=two_separate m C hyp a b ab
  let O:=wordDistance m
  let L:=j+2*(k+2*C)+2*(4*C)+2*C
  let g:=(repr p).pt L
  have gl:O.d 1 g=L:=(repr p).rad L
  have gr:O.d 1 g⁻¹=L:=by rw [←gl,←O.symm g 1]; simpa using (translated m g 1 g⁻¹).symm
  have unb:Unbounded m:=fun n=>⟨(repr p).pt n,((repr p).rad n).ge⟩
  obtain ⟨q,tracked⟩:=visual m C hyp unb g⁻¹
  have pos:O.d ((repr p).pt (O.d 1 g)) g≤0:=by rw [gl]; exact (O.refl g).le
  change O.d g⁻¹ ((repr q).pt (O.d 1 g⁻¹))≤4*C at tracked
  have neg:O.d g⁻¹ ((repr q).pt (O.d 1 g))≤4*C:=by rwa [gl,←gr]
  have towards (x:X) (far:¬Close q x k):α g x∈U:=ball _
    (direction_after_translation m C hyp p q x g j k 0 (4*C) pos neg (by change _≤O.d 1 g; rw [gl]; dsimp [L]; omega) far)
  rcases rare q with h|h
  · exact ⟨_,towards a h,inv g _ sa⟩
  · exact ⟨_,towards b h,inv g _ sb⟩

theorem connected_cut_orbit [LocallyConnectedSpace X] (A:PoleCut X)
    (connected:let P:=fun g:G=>A.map (α g)
      ∀g:G,Relation.ReflTransGen (fun i j=>(P i).Linked (P j)) 1 g):
    let P:=fun g:G=>A.map (α g)
    let E:=componentEnds P 1
    Dense E ∧ PairwiseCuts E ∧ ∀x∈E,IsPreconnected ({x}:Set X)ᶜ := by
  classical
  let _ : T2Space X:=hausdorff_boundary m C hyp
  let P:=fun g:G=>A.map (α g)
  let E:=componentEnds P 1
  change Dense E ∧ PairwiseCuts E ∧ _
  have includes (g:G):α g '' A.points⊆E:=by
    intro z hz; exact ⟨g,connected g,(A.map_points _).symm ▸ hz⟩
  have base:A.points⊆E:=fun z hz=>includes 1 ⟨z,hz,by rw [map_one]; rfl⟩
  have ap:A.p∈A.points:=by simp [PoleCut.points]
  have aq:A.q∈A.points:=by simp [PoleCut.points]
  refine ⟨dense_invariant m C hyp E A.p A.q A.ne (base ap) (base aq) ?_,component_pairwise P 1,?_⟩
  · rintro g z ⟨i,_,mem⟩
    rw [show (P i).points=α i '' A.points from A.map_points _] at mem
    obtain ⟨v,hv,rfl⟩:=mem
    exact includes (g*i) ⟨v,hv,by rw [map_mul,Homeomorph.mul_apply]⟩
  · rintro z ⟨i,_,mem⟩; exact ((P i).reorder mem).choose_spec.2.2.1

#print axioms dense_invariant
#print axioms connected_cut_orbit
end WellNestedWordProblem.Geometry.RayBoundary

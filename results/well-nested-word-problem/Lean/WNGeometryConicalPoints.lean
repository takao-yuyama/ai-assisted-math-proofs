import WNGeometryRecenterPair
import Mathlib.Topology.Sequences

/-! Each point of the ordinary word-metric boundary is a conical limit
point for the actual group action, with recenterings by inverse vertices
of its own based geodesic ray. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Filter Topology WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

private theorem visual_swap (x y:Y) (k:Nat) (near:Close x y k):Close y x k:=by
  obtain ⟨n,h⟩:=near;refine ⟨n,fun i j hi hj=>?_⟩
  have h':=h j i hj hi
  unfold SequenceBoundary.Deep at h' ⊢
  rw [(wordDistance m).symm];omega

theorem conical_recenter (p:Y):
    ∃(a b:Y) (φ:Nat→Nat),a≠b ∧ StrictMono φ ∧
      Tendsto (fun n=>β ((repr p).pt (φ n))⁻¹ p) atTop (𝓝 a) ∧
      ∀x:Y,x≠p→Tendsto (fun n=>β ((repr p).pt (φ n))⁻¹ x) atTop (𝓝 b):=by
  classical
  let O:=wordDistance m;let g (n:Nat):=((repr p).pt n)⁻¹
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  let _ : SecondCountableTopology Y:=second_countable_boundary m C hyp
  let unb:Unbounded m:=fun n=>⟨(repr p).pt n,((repr p).rad n).ge⟩
  let _ : Nontrivial Y:=nontrivial_boundary m C hyp unb
  have rad (n:Nat):O.d 1 (g n)=n:=by
    have back:O.d (g n) 1=O.d 1 ((repr p).pt n):=by simpa [g] using (translated m (g n) 1 ((repr p).pt n))
    rw [O.symm,back,(repr p).rad]
  choose q visual_ using fun n:Nat=>visual m C hyp unb (g n)
  let seq (n:Nat):Y×Y:=(β (g n) p,q n)
  obtain ⟨⟨a,b⟩,φ,mono,con⟩:=CompactSpace.tendsto_subseq seq
  have ap:Tendsto (fun n=>β (g (φ n)) p) atTop (𝓝 a):=(continuous_fst.tendsto (a,b)).comp con
  have bq:Tendsto (fun n=>q (φ n)) atTop (𝓝 b):=(continuous_snd.tendsto (a,b)).comp con
  have towards (x:Y) (ne:x≠p):Tendsto (fun n=>β (g (φ n)) x) atTop (𝓝 b):=by
    obtain ⟨k,neg⟩:=(isClosed_singleton.isOpen_compl (s:=({x}:Set Y))) p ne.symm
    have no:¬Close p x k:=fun same=>neg _ same rfl
    apply tendsto_nhds.mpr
    intro U uo bu
    obtain ⟨j,ball⟩:=uo b bu
    let t:=j+C;let D:=t+2*(k+2*C)+4*C+2*C
    have near:∀ᶠ n in atTop,Close b (q (φ n)) t:=bq (cone_nhds C hyp b t)
    have long:∀ᶠ n in atTop,D≤φ n:=mono.tendsto_atTop (eventually_ge_atTop D)
    filter_upwards [near,long] with n close big
    let i:=φ n
    have ps:O.d ((repr (q i)).pt (O.d 1 (g i))) (g i)≤4*C:=by rw [O.symm];exact visual_ i
    have ng:O.d (g i)⁻¹ ((repr p).pt (O.d 1 (g i)))≤0:=by rw [rad];simp [g,O.refl]
    have at':Close (q i) (β (g i) x) t:=direction_after_translation m C hyp (q i) p x (g i) t k (4*C) 0 ps ng
      (by rw [rad];dsimp [D] at big;omega) no
    exact ball _ (both_comp C hyp 1 j close at')
  obtain ⟨x,hx⟩:=exists_ne p
  obtain ⟨k,neg⟩:=(isClosed_singleton.isOpen_compl (s:=({x}:Set Y))) p hx.symm
  have rare:¬Close p x k:=fun same=>neg _ same rfl
  have diff:a≠b:=by
    rintro rfl
    let L:=0+k+4*C+1
    have a1:∀ᶠ n in atTop,Close a (β (g (φ n)) p) (L+C):=ap (cone_nhds C hyp a _)
    have a2:∀ᶠ n in atTop,Close a (β (g (φ n)) x) (L+C):=towards x hx (cone_nhds C hyp a _)
    obtain ⟨n,np,nx⟩:=(a1.and a2).exists
    have same:=both_comp C hyp 1 L (visual_swap m _ _ _ np) nx
    exact recentered_separation m C hyp k 0 rare (φ n) ((repr p).pt (φ n)) (by rw [O.refl]) same
  exact ⟨a,b,φ,diff,mono,ap,towards⟩

#print axioms conical_recenter
end WellNestedWordProblem.Geometry.RayBoundary

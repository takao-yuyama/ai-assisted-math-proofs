import WellNestedWordProblem.CubicalGeometry.HalfspaceCutSupport
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking

/-! An oriented wall stabilizer acts with finitely many orbits
on the endpoints of marking edges cut by the wall. This turns
word-metric quasiconvexity of the stabilizer into quasiconvexity
of both sides, without a metric on the full wallspace. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {G T W : Type} [GroupLaw G] [MulAction G W] {ev : T → G}
variable (m : Marking ev) (side : W → G → Bool)
variable (moves : ∀ (g : G) (w : W) (x : G), side (g • w) (g*x)=side w x)

def cutSupport (w : W) : Set G :=
  {g | ∃ h, (wordDistance m).d g h=1 ∧ side w g≠side w h}

include moves in
theorem cut_support_stable (w : W) (g : MulAction.stabilizer G w) {x : G}
    (inCut : x∈cutSupport m side w) : g.val*x∈cutSupport m side w := by
  obtain ⟨y,len,separates⟩ := inCut
  have fix : g.val • w=w := g.property
  refine ⟨g.val*y,(MullerSchupp.CenterGeometry.dist_translate m.norm g.val x y).trans len,?_⟩
  have a := moves g.val w x
  have b := moves g.val w y
  rw [fix] at a b
  rwa [a,b]

include moves in
theorem finite_cut_support_orbits (w : W)
    (finite : ∀ h : G, {u : W | side u 1≠side u h}.Finite) :
    ∃ (F : Type) (_ : Finite F) (p : F → G),
      (∀ i,p i∈cutSupport m side w) ∧
      (∀ x∈cutSupport m side w, ∃ (i : F) (k : MulAction.stabilizer G w),x=k.val*p i) := by
  classical
  let D := wordDistance m
  have translate (g x y : G) : D.d (g*x) (g*y)=D.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  let I := {h : G // D.d 1 h=1}
  let _ : Finite I := ((marked_unit_ball_finite m).subset
    (show {h : G | D.d 1 h=1}⊆{h | D.d 1 h≤1} from fun _ h=>h.le)).to_subtype
  let F := {u : W // (∃ h : I, side u 1≠side u h.val) ∧ ∃ g : G,g • u=w}
  have finiteLabels : {u : W | ∃ h : I, side u 1≠side u h.val}.Finite := by
    simp only [Set.ofPred_exists]
    exact Set.finite_iUnion (fun h=>finite h.val)
  let _ : Finite F := (finiteLabels.subset
    (show {u : W | (∃ h : I,side u 1≠side u h.val) ∧ ∃ g : G,g • u=w}⊆_
      from fun _ h=>h.1)).to_subtype
  let p (u : F) := u.property.2.choose
  have read (u : F) : p u • u.val=w := u.property.2.choose_spec
  have nearby (u : F) : p u ∈ cutSupport m side w := by
    obtain ⟨h,neq⟩ := u.property.1
    refine ⟨p u*h.val,?_,?_⟩
    · simpa only [mul_one] using (translate (p u) 1 h.val).trans h.property
    · have a := moves (p u) u.val 1
      have b := moves (p u) u.val h.val
      rw [read,mul_one] at a
      rw [read] at b
      rwa [a,b]
  refine ⟨F,inferInstance,p,nearby,?_⟩
  intro x hx
  obtain ⟨y,len,neq⟩ := hx
  let h : I := ⟨x⁻¹*y,by
    simpa only [inv_mul_cancel] using (translate x⁻¹ x y).trans len⟩
  have shift : x • (x⁻¹ • w)=w := smul_inv_smul x w
  have transported : side (x⁻¹ • w) 1≠side (x⁻¹ • w) h.val := by
    have a := moves x (x⁻¹ • w) 1
    have b := moves x (x⁻¹ • w) h.val
    rw [shift,mul_one] at a
    change side (x • (x⁻¹ • w)) (x*(x⁻¹*y))=side (x⁻¹ • w) h.val at b
    rw [shift,mul_inv_cancel_left] at b
    rwa [←a,←b]
  let u : F := ⟨x⁻¹ • w,⟨h,transported⟩,x,shift⟩
  let k : MulAction.stabilizer G w := ⟨x*(p u)⁻¹,by
    change (x*(p u)⁻¹) • w=w
    have back : (p u)⁻¹ • w=u.val := by
      have equal := congrArg ((p u)⁻¹ • ·) (read u).symm
      rwa [inv_smul_smul] at equal
    rw [mul_smul,back]
    exact shift⟩
  exact ⟨u,k,(inv_mul_cancel_right x (p u)).symm⟩

include moves in
theorem halfspaces_quasiconvex_of_finite_cuts_and_quasiconvex_stabilizer (w : W)
    (C Q : ℕ) (hyper : Rips.FourPoint (wordDistance m) C)
    (qc : SetConvex (wordDistance m) (MulAction.stabilizer G w : Set G) Q)
    (finite : ∀ h : G, {u : W | side u 1≠side u h}.Finite) :
    ∃ R,∀ b : Bool,SetConvex (wordDistance m) {x | side w x=b} R := by
  classical
  let S := cutSupport m side w
  let D := wordDistance m
  have translate (g x y : G) : D.d (g*x) (g*y)=D.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  obtain ⟨F,finiteF,p,inside,cover⟩ := finite_cut_support_orbits m side moves w finite
  let _ := finiteF
  let _ : Fintype F := Fintype.ofFinite F
  let R := Finset.univ.sup (fun i : F => D.d 1 (p i))
  have small (i : F) : D.d 1 (p i)≤R := Finset.le_sup (f:=fun i => D.d 1 (p i)) (Finset.mem_univ i)
  have fromCut (x : G) (mem : x∈S) : ∃ k∈MulAction.stabilizer G w,D.d x k≤R := by
    obtain ⟨i,k,read⟩ := cover x mem
    refine ⟨k.val,k.property,?_⟩
    rw [read,D.symm]
    have eq := translate k.val 1 (p i)
    rw [mul_one] at eq
    exact eq.trans_le (small i)
  by_cases empty : S.Nonempty
  · obtain ⟨x,mem⟩ := empty
    obtain ⟨i,_,_⟩ := cover x mem
    have fromStab (k : G) (hk : k∈MulAction.stabilizer G w) : ∃ a∈S,D.d k a≤R := by
      refine ⟨k*(p i),cut_support_stable m side moves w ⟨k,hk⟩ (inside i),?_⟩
      have eq := translate k 1 (p i)
      rw [mul_one] at eq
      exact eq.trans_le (small i)
    have qS := hausdorff (OrdinaryHyperbolicity.geodesic m) C hyper _ S Q R qc fromCut fromStab
    have nearSide : ∀ v∈S,∀ b : Bool,∃ z,side w z=b ∧ D.d v z≤1 := by
      intro v hv b
      by_cases here : side w v=b
      · exact ⟨v,here,(D.refl _).le.trans (by decide)⟩
      · obtain ⟨z,len,different⟩ := hv
        have there : side w z=b := by cases b <;> cases hv : side w v <;> cases hz : side w z <;> simp_all
        exact ⟨z,there,len.le⟩
    exact ⟨Q+4*R+C+1,fun b=>halfspace_quasiconvex_from_cut_support (side w) S 1 _ qS
      (fun x y len diff=>Or.inl ⟨y,len,diff⟩) nearSide b⟩
  · have qS : SetConvex D S 0 := by
      intro p hp
      exact (empty ⟨p.first,hp⟩).elim
    exact ⟨0+0,fun b=>halfspace_quasiconvex_from_cut_support (side w) S 0 0 qS
      (fun x y len diff=>Or.inl ⟨y,len,diff⟩) (fun v h=>(empty ⟨v,h⟩).elim) b⟩

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.halfspaces_quasiconvex_of_finite_cuts_and_quasiconvex_stabilizer

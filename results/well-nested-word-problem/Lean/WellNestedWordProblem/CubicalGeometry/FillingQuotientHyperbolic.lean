import WellNestedWordProblem.CubicalGeometry.FillingProjectedPolygons

/-! Hyperbolicity of a sufficiently long peripherally finite filling.
Four quotient geodesics bounding a quadrilateral lift as one closed
quadrilateral. The projection contracts both diagonals and preserves
the four side lengths. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

theorem quotient_hyperbolic [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃ B δ : Nat, ∀ {J : Type} [GroupLaw J] {N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) →
      Deep m N B → ∀ (π : G→*J), π.ker=Subgroup.normalClosure (relations P N) →
      ∀v : Marking (Subtype.val : generators m P π→J), Rips.FourPoint (wordDistance v) δ := by
  classical
  obtain ⟨D,lift_⟩ := lift_projected C Q hyp qc am
  obtain ⟨δ,four⟩ := coned_hyperbolic m C Q hyp P qc
  refine ⟨D*10,δ,?_⟩
  intro J _ N normal deep π ker v p y x o
  have shortest (a b : J) : ∃r : List (generators m P π),
      (r.map Subtype.val).prod=a⁻¹*b ∧ r.length=(wordDistance v).d a b := by
    obtain ⟨r,e,h⟩ := v.shortest (a⁻¹*b)
    exact ⟨r,(group_read _ _).symm.trans e,h⟩
  obtain ⟨s1,e1,l1⟩ := shortest p x
  obtain ⟨s2,e2,l2⟩ := shortest x y
  obtain ⟨s3,e3,l3⟩ := shortest y o
  obtain ⟨s4,e4,l4⟩ := shortest o p
  let S := [s1,s2,s3,s4]
  have short (r) (mem : r∈S) : v.norm.len (r.map Subtype.val).prod=r.length := by
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · rw [e1,l1]; rfl
    · rw [e2,l2]; rfl
    · rw [e3,l3]; rfl
    · rw [e4,l4]; rfl
  have closed : (S.flatten.map Subtype.val).prod=1 := by
    simp only [S,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_append,List.prod_append,e1,e2,e3,e4]
    group
  obtain ⟨W,closedW,match_,small⟩ := lift_ normal π ker v S deep short closed
  obtain ⟨a,r,rfl,q1,tail⟩ := List.map_eq_cons_iff.mp match_
  obtain ⟨b,r,rfl,q2,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨c,r,rfl,q3,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨d,r,rfl,q4,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain rfl : r=[] := List.map_eq_nil_iff.mp tail
  change projected π a=s1.map Subtype.val at q1
  change projected π b=s2.map Subtype.val at q2
  change projected π c=s3.map Subtype.val at q3
  change projected π d=s4.map Subtype.val at q4
  let X := read a
  let Y := X*read b
  let O := Y*read c
  have loop_ : O*read d=1 := by simpa [O,Y,X,mul_assoc] using closedW
  have value (w : List (Letter P)) (r : List (generators m P π)) (q : projected π w=r.map Subtype.val) :
      π (read w)=(r.map Subtype.val).prod := (projected_prod π w).symm.trans (congrArg List.prod q)
  let f (g : G) := p*π g
  have fp : f 1=p := by simp [f]
  have fx : f X=x := by simp only [f,X,value _ _ q1,e1]; group
  have fy : f Y=y := by simp only [f,Y,X,map_mul,value _ _ q1,value _ _ q2,e1,e2]; group
  have fo : f O=o := by simp only [f,O,Y,X,map_mul,value _ _ q1,value _ _ q2,value _ _ q3,e1,e2,e3]; group
  have contract (z z' : G) : (wordDistance v).d (f z) (f z')≤(electricDistance m P).d z z' := by
    have tr : (wordDistance v).d (f z) (f z')=(wordDistance v).d (π z) (π z') :=
      MullerSchupp.CenterGeometry.dist_translate v.norm p (π z) (π z')
    rw [tr]; exact image_contract m P π v z z'
  have lengths (w : List (Letter P)) (r : List (generators m P π)) (q : projected π w=r.map Subtype.val)
      (hw : w∈[a,b,c,d]) (z : G) : (electricDistance m P).d z (z*read w)≤r.length := by
    have le := word_length_bound z w (fun t ht => small t (List.mem_flatten.mpr ⟨w,hw,ht⟩))
    have eq : w.length=r.length := by simpa [projected] using congrArg List.length q
    exact le.trans eq.le
  have px : (electricDistance m P).d 1 X≤(wordDistance v).d p x := by simpa [X,l1] using lengths _ _ q1 (by simp) 1
  have xy := (lengths _ _ q2 (by simp) X).trans l2.le
  have yo := (lengths _ _ q3 (by simp) Y).trans l3.le
  have op := (lengths _ _ q4 (by simp) O).trans l4.le
  change (electricDistance m P).d X Y≤_ at xy
  change (electricDistance m P).d Y O≤_ at yo
  rw [loop_,(electricDistance m P).symm O 1,(wordDistance v).symm o p] at op
  have diag1 := contract 1 Y
  have diag2 := contract X O
  rw [fp,fy] at diag1
  rw [fx,fo] at diag2
  have bound := four 1 Y X O
  exact (Nat.add_le_add diag1 diag2).trans (bound.trans (Nat.add_le_add_right
    (max_le_max (Nat.add_le_add px yo) (Nat.add_le_add op xy)) δ))

#print axioms quotient_hyperbolic
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexWallCoordinates

/-! An edge and an incident vertex can use relative coordinates that
agree exactly on the edge orbit, once the vertex finite-index subgroup
meets the edge in the prescribed finite-index subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G H : Type} [GroupLaw G] [GroupLaw H]
variable (P : Subgroup G) (f : H→*G)

def edgeIntoFiniteIndex : P.comap f →* P where
  toFun x := ⟨f x.val,x.property⟩
  map_one' := Subtype.ext f.map_one
  map_mul' _ _ := Subtype.ext (f.map_mul ..)

def finiteIndexOrbitEmbedding :
    letI := finiteIndexLeftAction P
    letI := finiteIndexLeftAction (P.comap f)
    Orbit (P.comap f) H ↪ Orbit P G := by
  let _ := finiteIndexLeftAction P
  let _ := finiteIndexLeftAction (P.comap f)
  let showOrbit (x : H) : Orbit P G := point P (f x)
  refine ⟨Quotient.lift showOrbit ?_,?_⟩
  · intro x y eq
    obtain ⟨q,move⟩ := eq
    exact Quotient.sound ⟨edgeIntoFiniteIndex P f q,
      (f.map_mul q.val y).symm.trans (congrArg f move)⟩
  · intro a b eq
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
    change showOrbit x=showOrbit y at eq
    obtain ⟨p,move⟩ := Quotient.exact eq
    have read : p.val*f y=f x := move
    have val : f (x*y⁻¹)=p.val := by
      rw [map_mul,map_inv,←read,mul_inv_cancel_right]
    have q : x*y⁻¹∈P.comap f := by
      change f (x*y⁻¹)∈P
      rw [val]
      exact p.property
    exact Quotient.sound ⟨⟨x*y⁻¹,q⟩,inv_mul_cancel_right ..⟩

theorem finite_index_reading_agrees_on_edge
    (read : H→P.comap f)
    (natural : ∀ (q : P.comap f) (x : H),read (q.val*x)=q*read x)
    (base : read 1=1) : ∃ ρ : G→P,
      (∀ (g : P) (x : G),ρ (g.val*x)=g*ρ x) ∧
      (∀ x : H,ρ (f x)=edgeIntoFiniteIndex P f (read x)) ∧ ρ 1=1 := by
  classical
  let Q := P.comap f
  let _ := finiteIndexLeftAction P
  let _ := finiteIndexLeftAction Q
  let i := finiteIndexOrbitEmbedding P f
  let r (a : Orbit Q H) : H := (read a.out).val⁻¹*a.out
  have rClass (a : Orbit Q H) : point Q (r a)=a :=
    (orbit_move (read a.out)⁻¹ a.out).trans (Quotient.out_eq a)
  have rRead (a : Orbit Q H) : read (r a)=1 := by
    change read (((read a.out)⁻¹).val*a.out)=1
    rw [natural,inv_mul_cancel]
  let s (a : Orbit P G) : G := if h : ∃ a' : Orbit Q H,i a'=a then f (r h.choose) else a.out
  have sClass (a : Orbit P G) : point P (s a)=a := by
    unfold s
    split
    · rename_i h
      calc
        point P (f (r h.choose)) = i (point Q (r h.choose)) := rfl
        _ = a := (congrArg i (rClass h.choose)).trans h.choose_spec
    · exact Quotient.out_eq a
  have sAt (a : Orbit Q H) : s (i a)=f (r a) := by
    have live : ∃ b,i b=i a := ⟨a,rfl⟩
    unfold s
    rw [dite_eq_left live,i.injective live.choose_spec]
  have existsRead (x : G) : ∃ p : P,p • s (point P x)=x :=
    Quotient.exact (sClass (point P x)).symm
  choose ρ rule using existsRead
  have equivariant (g : P) (x : G) : ρ (g.val*x)=g*ρ x := by
    have same := rule (g • x)
    rw [orbit_move] at same
    apply Subtype.ext
    apply mul_right_cancel (b:=s (point P x))
    exact same.trans (show g.val*x=(g.val*(ρ x).val)*s (point P x) by
      rw [mul_assoc,show (ρ x).val*s (point P x)=x from rule x])
  have onEdge (x : H) : ρ (f x)=edgeIntoFiniteIndex P f (read x) := by
    have represented : (read x).val*r (point Q x)=x := by
      obtain ⟨q,move⟩ := Quotient.exact (rClass (point Q x)).symm
      have mul : q.val*r (point Q x)=x := move
      have qr : read x=q := by
        rw [←mul,natural,rRead,mul_one]
      rwa [qr]
    have sEq : s (point P (f x))=f (r (point Q x)) := sAt (point Q x)
    apply Subtype.ext
    apply mul_right_cancel (b:=s (point P (f x)))
    exact (rule (f x)).trans (by
      change f x=f (read x).val*s (point P (f x))
      rw [sEq,←map_mul,represented])
  have one := onEdge 1
  rw [f.map_one,base,map_one] at one
  exact ⟨ρ,equivariant,onEdge,one⟩

variable {A B : Type} {ev : A→G} {gen : B→P}

set_option maxHeartbeats 950000 in
theorem finite_index_coordinates_of_reading [P.FiniteIndex] (m : Marking ev)
    (n : letI := WNPlane.projectLaw P; Marking gen) (read : G→P)
    (natural : ∀ (g : P) x,read (g.val*x)=g*read x) (base : read 1=1) :
    letI := WNPlane.projectLaw P
    letI := finiteIndexLeftAction P
    ∃ C : CarrierOrbitCoordinates (wordDistance n) (wordDistance m) (1 : G),C.read=read := by
  classical
  let _ := WNPlane.projectLaw P
  let _ := finiteIndexLeftAction P
  let _ : Finite (Orbit P G) := finite_index_left_action_has_finite_orbits P
  let _ : Fintype (Orbit P G) := Fintype.ofFinite _
  obtain ⟨old⟩ := finite_index_word_coordinates P m n
  let d := wordDistance n
  let D := wordDistance m
  let off := Finset.univ.sup (fun a : Orbit P G=>D.d a.out (read a.out).val)
  let R := Finset.univ.sup (fun a : Orbit P G=>d.d (read a.out) (old.read a.out))
  have offset (x : G) : D.d x (read x • (1 : G))≤off := by
    obtain ⟨g,atX⟩ := Quotient.exact (Quotient.out_eq (point P x)).symm
    have value : g.val*(point P x).out=x := atX
    have target : (read x).val=g.val*(read (point P x).out).val := by
      nth_rw 1 [←value]
      exact congrArg Subtype.val (natural g _)
    change D.d x ((read x).val*1)≤off
    rw [mul_one,target]
    nth_rw 1 [←value]
    exact (MullerSchupp.CenterGeometry.dist_translate m.norm _ _ _).trans_le
      (Finset.le_sup (f:=fun a : Orbit P G=>D.d a.out (read a.out).val) (Finset.mem_univ _))
  have shift (x : G) : d.d (read x) (old.read x)≤R := by
    obtain ⟨g,atX⟩ := Quotient.exact (Quotient.out_eq (point P x)).symm
    have value : g.val*(point P x).out=x := atX
    have left : read x=g*read (point P x).out := (congrArg read value).symm.trans (natural g _)
    have right : old.read x=g*old.read (point P x).out :=
      (congrArg old.read value).symm.trans (old.equivariant g _)
    rw [left,right]
    exact (MullerSchupp.CenterGeometry.dist_translate n.norm _ _ _).trans_le
      (Finset.le_sup (f:=fun a : Orbit P G=>d.d (read a.out) (old.read a.out)) (Finset.mem_univ _))
  refine ⟨⟨read,natural,?_,off,offset,R+old.stepBound+R,?_⟩,rfl⟩
  · intro g
    change read (g.val*1)=g
    rw [natural,base,mul_one]
  · intro x y short
    calc
      d.d (read x) (read y) ≤ d.d (read x) (old.read x)+d.d (old.read x) (read y) := d.triangle ..
      _ ≤ d.d (read x) (old.read x)+(d.d (old.read x) (old.read y)+d.d (old.read y) (read y)) :=
        Nat.add_le_add_left (d.triangle ..) _
      _ ≤ R+old.stepBound+R := by
        rw [d.symm (old.read y) (read y),Nat.add_assoc]
        exact Nat.add_le_add (shift x) (Nat.add_le_add (old.edge x y short) (shift y))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.finite_index_reading_agrees_on_edge
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.finite_index_coordinates_of_reading

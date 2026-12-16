import WellNestedWordProblem.CubicalGeometry.PolygonArcCuts

/-! Bookkeeping of the two selected sides in a finite cyclic list. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

noncomputable def TaggedArc.point (m : Marking ev) (P : I → Subgroup G) (x : G) : TaggedArc m P where
  path := Arc.point _ x
  tag _ := none
  step _ h := by change _ < 0 at h; omega

noncomputable def extend (z : G) : List (TaggedArc m P) → Nat → TaggedArc m P
  | [],_ => TaggedArc.point m P z
  | a::_,0 => a
  | _::s,i+1 => extend z s i

theorem extend_start {x y : G} (s : List (TaggedArc m P)) (h : Chain x y s) :
    (extend y s 0).path.first=x := by
  cases s with
  | nil => exact h.symm
  | cons => exact h.1

theorem extend_end (y : G) (s : List (TaggedArc m P)) : extend y s s.length = TaggedArc.point m P y := by
  induction s with
  | nil => rfl
  | cons a s ih => exact ih

theorem extend_next {x y : G} (s : List (TaggedArc m P)) (h : Chain x y s) (i : Nat) :
    (extend y s i).path.last=(extend y s (i+1)).path.first := by
  induction s generalizing x i with
  | nil => rfl
  | cons a s ih =>
    cases i with
    | zero => exact (extend_start s h.2).symm
    | succ i => exact ih h.2 i

theorem split_at_side (y : G) (s : List (TaggedArc m P)) (i : Nat) (hi : i<s.length) :
    ∃l r, s=l++(extend y s i)::r ∧ l.length=i := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero => exact ⟨[],s,rfl,rfl⟩
    | succ i =>
      obtain ⟨l,r,eq,len⟩ := ih i (by simp at hi; omega)
      exact ⟨a::l,r,congrArg (a::·) eq,by simp [len]⟩

theorem split_at_sides (y : G) (s : List (TaggedArc m P)) (i j : Nat) (ij : i<j) (jn : j<s.length) :
    ∃l h r, s=l++(extend y s i)::(h++(extend y s j)::r) ∧ l.length=i ∧ l.length+1+h.length=j := by
  induction s generalizing i j with
  | nil => simp at jn
  | cons a s ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        obtain ⟨h,r,eq,len⟩ := split_at_side y s j (by simpa using jn)
        exact ⟨[],h,r,congrArg (a::·) eq,rfl,by simp [len,Nat.add_comm]⟩
      | succ i =>
        obtain ⟨l,h,r,eq,li,hj⟩ := ih i j (by omega) (by simpa using jn)
        exact ⟨a::l,h,r,congrArg (a::·) eq,by simp [li],by simp; omega⟩

theorem balanced_wings (δ : Nat) (hyp : Rips.FourPoint (electricDistance m P) δ)
    (s : List (TaggedArc m P)) (x : G) (loop_ : Chain x x s) (four : 4≤s.length) :
    ∃ l a h b r, s=l++a::(h++b::r) ∧
    s.length/4 ≤ h.length+1 ∧ s.length/4 ≤ s.length-(h.length+1) ∧
    WellNestedWordProblem.CubicalGeometry.Polygon.SidesNear a.path b.path ((8*δ+1)+4*δ*(s.length.log2+2)) := by
  let side (i : Nat) := (extend x s i).path
  let v (i : Nat) := (side i).first
  obtain ⟨i,_,j,jn,_,big,big',near⟩ :=
    WellNestedWordProblem.CubicalGeometry.Polygon.balanced_chord (electric_geodesic m P) δ hyp v side (fun _ => rfl)
      (extend_next s loop_) s.length four (by
        change (extend x s s.length).path.first=(extend x s 0).path.first
        rw [extend_end,extend_start s loop_]; rfl)
  obtain ⟨l,h,r,eq,len,mid⟩ := split_at_sides x s i j (by omega) jn
  exact ⟨l,_,h,_,r,eq,by omega,by omega,near⟩

#print axioms balanced_wings
end WellNestedWordProblem.CubicalGeometry.Depth

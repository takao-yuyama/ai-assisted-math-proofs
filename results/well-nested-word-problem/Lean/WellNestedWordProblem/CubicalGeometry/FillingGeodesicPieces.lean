import WellNestedWordProblem.CubicalGeometry.FillingSpelledGeodesics

/-! A boundary cut tree whose exterior consists of geodesic words may be
split at all attachments, while keeping its interior intact. The
number of remaining exterior segments is at most the number of
geodesic sides plus the number of cuts on the exterior. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}
namespace Tape
@[simp] theorem writes_join (a b : Tape P) : (a.join b).writes=a.writes+b.writes := by
  induction a with
  | nil => simp [join,writes]
  | write _ _ ih => simp only [join,writes,ih]; omega
  | graft _ _ _ _ _ ih => simp only [join,writes,ih]; omega

@[simp] theorem branches_join (a b : Tape P) : (a.join b).branches=a.branches+b.branches := by
  induction a with
  | nil => simp [join,branches]
  | write _ _ ih => exact ih
  | graft _ _ _ _ _ ih => simp only [join,branches,ih]; omega

@[simp] theorem sites_join (a b : Tape P) (x : G) : (a.join b).sites x=a.sites x++b.sites (x*a.walk) := by
  induction a generalizing x with
  | nil => simp [join,sites,walk]
  | write _ _ ih => simp [join,sites,ih,walk,mul_assoc]
  | graft _ _ _ _ _ ih => simp [join,sites,ih,walk,mul_assoc]

@[simp] theorem insideSites_join (a b : Tape P) (x : G) :
    (a.join b).insideSites x=a.insideSites x++b.insideSites (x*a.walk) := by
  induction a generalizing x with
  | nil => simp [join,insideSites,walk]
  | write _ _ ih => simp [join,insideSites,ih,walk,mul_assoc]
  | graft _ _ _ _ _ ih => simp [join,insideSites,ih,walk,mul_assoc,List.append_assoc]

@[simp] theorem insideSites_text (w : List (Letter P)) (x : G) : (text w).insideSites x=[] := by
  induction w generalizing x with | nil => rfl | cons a w ih => exact ih _

@[simp] theorem writes_text (w : List (Letter P)) : (text w).writes=w.length := by
  induction w with | nil => rfl | cons a w ih => exact congrArg (·+1) ih

@[simp] theorem text_append (u v : List (Letter P)) : text (u++v)=(text u).join (text v) := by
  induction u with | nil => rfl | cons a w ih => exact congrArg (write a) ih

theorem split_outer (s : Tape P) (a b : List (Letter P)) (h : s.outer=a++b) :
    ∃l r : Tape P, s=l.join r ∧ l.outer=a ∧ r.outer=b := by
  induction s generalizing a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨.nil,.nil,rfl,rfl,rfl⟩
  | write c s ih =>
    cases a with
    | nil => exact ⟨.nil,.write c s,rfl,rfl,h⟩
    | cons t a =>
      obtain ⟨rfl,eq⟩ := List.cons.inj h
      obtain ⟨l,r,rfl,ol,er⟩ := ih a eq
      exact ⟨.write c l,r,rfl,congrArg (c::·) ol,er⟩
  | graft t i body s _ ih =>
    obtain ⟨l,r,rfl,ol,er⟩ := ih a h
    exact ⟨.graft t i body l,r,rfl,ol,er⟩

inductive Pieces (m : Marking ev) : Tape P → Nat → Prop
  | empty : Pieces m .nil 0
  | text (w : List (Letter P)) : Straight m w → Pieces m (Tape.text w) 1
  | cut (t : G) (i : I) (b : Tape P) : Pieces m (.graft t i b .nil) 0
  | join {a b : Tape P} {n k : Nat} : Pieces m a n → Pieces m b k → Pieces m (a.join b) (n+k)

theorem geodesic_pieces (s : Tape P) (w : List (Letter P)) (h : Straight m (w++s.outer)) :
    Pieces m ((text w).join s) (s.branches+1) := by
  induction s generalizing w with
  | nil => rw [join_nil]; exact Pieces.text w (by simpa [outer] using h)
  | write a s ih =>
    have same : (w++[a])++s.outer=w++(write a s).outer := by simp [outer]
    have next := ih (w++[a]) (same.symm ▸ h)
    rw [text_append,join_assoc] at next
    exact next
  | graft t i b s _ ih =>
    obtain ⟨left,right⟩ := h.split
    have rest := ih [] (by simpa [outer] using right)
    have both := Pieces.join (Pieces.text w left) (Pieces.join (Pieces.cut t i b) rest)
    simpa only [text,List.foldr_nil,join,branches,Nat.zero_add,Nat.add_comm 1] using both

theorem boundary_pieces (s : Tape P) (W : List (List (Letter P))) (h : W.flatten=s.outer)
    (straight : ∀w∈W,Straight m w) : ∃n≤s.branches+W.length, Pieces m s n := by
  induction W generalizing s with
  | nil =>
    have zero : s.outer=[] := h.symm
    have allCuts (v : Tape P) (none_ : v.outer=[]) : Pieces m v 0 := by
      induction v with
      | nil => exact .empty
      | write => simp [outer] at none_
      | graft t i b r _ ih => exact Pieces.join (Pieces.cut t i b) (ih none_)
    exact ⟨0,Nat.zero_le _,allCuts s zero⟩
  | cons w W ih =>
    obtain ⟨a,b,eq,ao,bo⟩ := s.split_outer w W.flatten h.symm
    obtain ⟨k,hk,rb⟩ := ih b bo.symm (fun v hv => straight _ (List.mem_cons_of_mem _ hv))
    have one := geodesic_pieces (m:=m) a [] (by simpa [ao] using straight w List.mem_cons_self)
    have la : Pieces m a (a.branches+1) := one
    refine ⟨_,?_,eq ▸ (Pieces.join la rb)⟩
    rw [eq,branches_join,List.length_cons]; omega

end Tape
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

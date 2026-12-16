import WNSurfaceGraphRibbonFlags
import WNSurfaceGraphRibbonCycles
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {E T:Type} (C:Turns T E) (o:OrientedLinks C)

theorem reverse_base (p:Darts E×Bool) : (reverseDart C o p).1=p.1.swap := across_first C o p

/-- A lifted edge is named by its positive endpoint and the local sheet
there. This is the same edge when traversed in the opposite direction. -/
noncomputable def label : Darts E×Bool → Lit (E×Bool)
  | (.inl e,s)=>((e,s),true)
  | (.inr e,s)=>((e,(reverseDart C o (.inr e,s)).2),false)

noncomputable def literal : Darts E×Bool ≃ Lit (E×Bool) where
  toFun:=label C o
  invFun
    | ((e,s),true)=>(.inl e,s)
    | ((e,s),false)=>reverseDart C o (.inl e,s)
  left_inv := by
    rintro ⟨e|e,s⟩
    · rfl
    · change reverseDart C o (.inl e,(reverseDart C o (.inr e,s)).2)=(.inr e,s)
      have h:(Sum.inl e,(reverseDart C o (.inr e,s)).2)=reverseDart C o (.inr e,s) :=
        Prod.ext (reverse_base C o (.inr e,s)).symm rfl
      rw [h,reversal]
  right_inv := by
    rintro ⟨⟨e,s⟩,b⟩; cases b with
    | true=>rfl
    | false=>
      let z:=reverseDart C o (.inl e,s)
      have h:z=(.inr e,z.2) := Prod.ext (reverse_base C o (.inl e,s)) rfl
      change label C o z=((e,s),false)
      rw [h]; change ((e,(reverseDart C o (.inr e,z.2)).2),false)=_
      rw [←h]; simp [z,reversal]

theorem label_reverse (p:Darts E×Bool) : label C o (reverseDart C o p)=flip (label C o p) := by
  rcases p with ⟨e|e,s⟩
  · let z:=reverseDart C o (.inl e,s); have h:z=(.inr e,z.2) := Prod.ext (reverse_base C o _) rfl
    change label C o z=((e,s),false)
    rw [h]; change ((e,(reverseDart C o (.inr e,z.2)).2),false)=_; rw [←h]; simp [z,reversal]
  · let z:=reverseDart C o (.inr e,s); have h:z=(.inl e,z.2) := Prod.ext (reverse_base C o _) rfl
    change label C o z=((e,z.2),true)
    conv_lhs=>rw [h]
    rfl

def step : Equiv.Perm (T×Bool) where
  toFun:=advance C
  invFun p:=(if p.2 then C.next.symm p.1 else C.next p.1,p.2)
  left_inv := by rintro ⟨t,b⟩; cases b <;> simp [advance]
  right_inv := by rintro ⟨t,b⟩; cases b <;> simp [advance]

noncomputable def crossing : T×Bool ≃ Lit (E×Bool) := (departing C o).trans (literal C o)
noncomputable def boundaries [Finite T] := rows (step C) (crossing C o)

/-- The boundary words of the orientation double, read as full cycles
of the lifted turn permutation, occupy every signed edge exactly once. -/
theorem quadratic [Finite T] : Function.Bijective (letterAt (boundaries C o)) :=
  rows_complete (step C) (crossing C o) (crossing C o).bijective

theorem tracks {V:Type} (site:Darts E→V) (corner:T→V) (atVertex:∀t b,site (C.dart t b)=corner t) (p:T×Bool) :
    (site (reverseDart C o (departing C o p)).1,(reverseDart C o (departing C o p)).2)=
      (corner ((step C p).1),(departing C o (step C p)).2) := by
  rw [joins,atVertex]; rfl

#print axioms quadratic
end WellNestedWordProblem.SurfaceGraph.Ribbon

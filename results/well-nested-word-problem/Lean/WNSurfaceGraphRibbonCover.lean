import WNSurfaceGraphRibbonQuadratic
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
variable {T E V:Type} (C:Turns T E) (o:OrientedLinks C) (site:Darts E→V)

/-- The monodromy of a single physical edge between the two local
orientation sheets. Its inverse is obtained by crossing the same edge
in the opposite direction. -/
noncomputable def transport (e:E) : Equiv.Perm Bool where
  toFun s:=(reverseDart C o (.inl e,s)).2
  invFun s:=(reverseDart C o (.inr e,s)).2
  left_inv s:=by
    have eq: (Sum.inr e,(reverseDart C o (.inl e,s)).2)=reverseDart C o (.inl e,s) := Prod.ext (reverse_base C o (.inl e,s)).symm rfl
    change (reverseDart C o (Sum.inr e,(reverseDart C o (.inl e,s)).2)).2=s
    rw [eq,reversal]
  right_inv s:=by
    have eq: (Sum.inl e,(reverseDart C o (.inr e,s)).2)=reverseDart C o (.inr e,s) := Prod.ext (reverse_base C o (.inr e,s)).symm rfl
    change (reverseDart C o (Sum.inl e,(reverseDart C o (.inr e,s)).2)).2=s
    rw [eq,reversal]

def origin (v:E×Bool) := (site (.inl v.1),v.2)
noncomputable def destination (v:E×Bool) := (site (.inr v.1),transport C o v.1 v.2)
noncomputable def endAt (d:(E×Bool)×Bool) := if d.2 then origin site d.1 else destination C o site d.1

theorem at_label (q:Darts E×Bool) : endAt C o site (label C o q)=(site q.1,q.2) := by
  rcases q with ⟨e|e,s⟩
  · rfl
  · change (_,transport C o e ((transport C o e).symm s))=_
    rw [Equiv.apply_symm_apply]; rfl

theorem along (corner:T→V) (localSite:∀t b,site (C.dart t b)=corner t) (p:T×Bool) :
    endAt C o site (crossing C o p)=(corner p.1,(departing C o p).2) ∧
      endAt C o site (WellNestedWordProblem.SurfaceGraph.Polygon.flip (crossing C o p))=
        (corner ((step C p).1),(departing C o (step C p)).2) := by
  constructor
  · change endAt C o site (label C o (departing C o p))=_
    rw [at_label]; exact congrArg (fun v=>(v,(departing C o p).2)) (localSite _ _)
  · change endAt C o site (WellNestedWordProblem.SurfaceGraph.Polygon.flip (label C o (departing C o p)))=_
    rw [←label_reverse,at_label]
    exact tracks C o site corner localSite p

#print axioms along
end WellNestedWordProblem.SurfaceGraph.Ribbon

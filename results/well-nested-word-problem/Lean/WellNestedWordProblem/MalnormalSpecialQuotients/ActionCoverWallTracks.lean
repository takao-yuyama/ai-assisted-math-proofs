import WellNestedWordProblem.MalnormalSpecialQuotients.ActionCoverWallReadings
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCutLocal

/-! Each step of a cut reading in a sheet cover is supported
by an actual developed edge with a retained wall. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
variable {L V S : Type} [Finite V] [Finite S] {E : L→L→Prop} [MulAction (Artin E) S]
variable (X : Local E V) (o : V) (s : S)

def actionCarrierWalls (B : Set (sites X o)) : Set (Hyperplane (actionCover X S)) :=
  {w | ∃ (a : L) (d : DevelopedEdge X o a), d.initial∈B ∧ d.terminal∈B ∧ d.actionWall s=w}

theorem action_wall_supported_of_cut_reading (F : Set (Hyperplane (actionCover X S)))
    (x : sites X o) (w : Word L) (y : V×S)
    (path : Reads (CutLocal.cut (actionCover X S) Fᶜ) (actionPoint X o s x) w y)
    (a : L) (sign : Bool) (p r : Word L) (split : w=p++(a,sign)::r)
    (u : DevelopedEdge X o a)
    (atOrigin : u.initial.val=origin E a (x.val*eval E p) sign) :
    u.actionWall s∈F := by
  classical
  let Y := actionCover X S
  let Z := CutLocal.cut Y Fᶜ
  obtain ⟨mid,before,remainder⟩ := reads_split Z p ((a,sign)::r) (split ▸ path)
  have nextEdge : ∃ next : V×S, CutLocal.allowed Y Fᶜ sign a mid next := by
    cases remainder with
    | cons _ h _ => exact ⟨_,by cases sign <;> exact h⟩
  obtain ⟨next,edge,retained⟩ := nextEdge
  have beforePath := CutLocal.forget Y Fᶜ (path_of_reads Z before)
  obtain ⟨v,rv,pv⟩ := lift_actionCover_path X o s x beforePath
  cases sign with
  | true =>
    obtain ⟨q,rq,pq⟩ := lift_actionCover_path X o s x (beforePath.plus a edge)
    have advance : q.val=v.val*gen E a := by rw [rq,rv,mul_assoc]
    have onBase : Path X (proj X o v) (gen E a) (proj X o q) := by
      have joined := (reaches X o v).reverse.append (reaches X o q)
      rwa [advance,inv_mul_cancel_left] at joined
    let d : DevelopedEdge X o a := ⟨v,q,advance,positive_edge_of_path X a onBase⟩
    have eq := actionWall_of_edge_projection X o s d edge pv pq
    have same : u.actionWall s=d.actionWall s :=
      same_physical_wall_gives_same_action_wall X o s u d (congrArg QuotientGroup.mk (atOrigin.trans rv.symm))
    exact (same.trans eq).symm ▸ not_not.mp retained
  | false =>
    obtain ⟨q,rq,pq⟩ := lift_actionCover_path X o s x (beforePath.minus a edge)
    have advance : v.val=q.val*gen E a := by rw [rq,rv,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
    have onBase : Path X (proj X o q) (gen E a) (proj X o v) := by
      have joined := (reaches X o q).reverse.append (reaches X o v)
      rwa [advance,inv_mul_cancel_left] at joined
    let d : DevelopedEdge X o a := ⟨q,v,advance,positive_edge_of_path X a onBase⟩
    have eq := actionWall_of_edge_projection X o s d edge pq pv
    have readOrigin : d.initial.val=origin E a (x.val*eval E p) false := by
      change q.val=x.val*eval E p*(gen E a)⁻¹
      simpa only [mul_assoc] using rq
    have same : u.actionWall s=d.actionWall s :=
      same_physical_wall_gives_same_action_wall X o s u d
        (congrArg QuotientGroup.mk (atOrigin.trans readOrigin.symm))
    exact (same.trans eq).symm ▸ not_not.mp retained

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.action_wall_supported_of_cut_reading

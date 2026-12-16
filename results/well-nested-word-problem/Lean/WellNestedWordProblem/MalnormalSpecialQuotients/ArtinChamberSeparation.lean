import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSparseCrossings
import Mathlib.Data.List.Nodup

/-! In a single finite normal refinement, for every selection
of cut hyperplanes and every parity sheet, different actual
components of the complement are separated by the prescribed
distance in the full development. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section
variable {L V:Type} {E:L→L→Prop} (X:Local E V)
def delta (hs:List (Hyperplane X)):Mask X:=(hs.map (unit X)).sum

theorem delta_count [DecidableEq (Hyperplane X)] (hs:List (Hyperplane X)) (h:Hyperplane X):
    delta X hs h=(hs.count h:ZMod 2):=by
  induction hs with
  | nil=>rfl
  | cons z hs ih=>
    change (unit X z h+delta X hs h)=_
    by_cases eq:z=h
    · subst z;simp [unit,ih,Nat.cast_add,add_comm]
    · simp [unit,ih,eq,Ne.symm eq]

theorem above {x y:V} {w hs} (p:Traces X x w y hs) (u:Mask X):
    Path (cover X) (x,u) (eval E w) (y,u+delta X hs):=by
  induction p generalizing u with
  | nil z=>simpa [delta] using (Path.nil (X:=cover X) (z,u))
  | @cons x y z d w hs e tr ih=>
    obtain ⟨a,s⟩:=d
    let h:=crossed X s a x y e
    have up:Path (cover X) (x,u) (letter E (a,s)) (y,u+unit X h):=by
      cases s with
      | true=>exact Path.forward a ⟨e,rfl⟩
      | false=>exact Path.backward a ⟨e,(toggle_inverse X).mp rfl⟩
    have full:=up.append (ih (u+unit X h))
    simpa only [delta,List.map_cons,List.sum_cons,cons_eval,add_assoc,h] using full

theorem avoid_if_short [Finite L] [Finite V] (C:Set (Hyperplane X)) {x y:V} {w hs} (tr:Traces X x w y hs)
    (once:hs.Nodup) (u v:Mask X) (lift:Path (cover X) (x,u) (eval E w) (y,v))
    (phase:∀h∈C,u h=v h):Reads (cut X C) x w y:=by
  classical
  have eq:(y,u+delta X hs)=(y,v):=(actionHom (cover X) _).injective ((path_action _ (above X tr u)).trans (path_action _ lift).symm)
  have value:u+delta X hs=v:=congrArg Prod.snd eq
  apply reads_cut X C tr
  intro h hit pick
  have e:=congrFun value h
  change u h+delta X hs h=v h at e
  rw [delta_count,List.count_eq_one_of_mem once hit,Nat.cast_one,←phase h pick] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

variable [Fintype L] [Finite V]
theorem separated_components (o:V) (ir:∀a,¬E a a) (R:Nat):
    ∃N:FiniteIndexNormalSubgroup (Artin E),
      let Y:=finiteCover X (QuotientGroup.mk' N.toSubgroup)
      let b:V×(Artin E⧸N.toSubgroup):=(o,1)
      ∀(C:Set (Hyperplane Y)) (x y:sites Y b) (s t:Mask Y),
      Path (cover Y) (proj Y b x,s) (x.val⁻¹*y.val) (proj Y b y,t)→
      (∀h∈C,s h=t h)→dist E x.val y.val≤R→same Y C b x y:=by
  classical
  obtain ⟨N,sparse_⟩:=sparse X ir R
  let π:=QuotientGroup.mk' N.toSubgroup
  let Y:=finiteCover X π
  let b:V×(Artin E⧸N.toSubgroup):=(o,1)
  refine ⟨N,?_⟩
  dsimp only
  intro C x y s t p phase le
  have src:(proj Y b x).2=π x.val:=by
    have h:=(transfer X π (reaches Y b x)).2
    simpa only [b,one_mul] using h
  obtain ⟨w,ew,m,len⟩:=geodesic_word E x.val y.val
  obtain ⟨v,ev,reading⟩:=spell Y ((reaches Y b x).reverse.append (reaches Y b y))
  obtain ⟨hs,walk⟩:=trace_exists Y (any_shortest Y reading m (ew.trans ev.symm))
  have unique:=sparse_ x.val src walk m (len.le.trans le)
  have cutread:=avoid_if_short Y C walk unique s t (ew ▸ p) phase
  change Path (cut Y C) _ (x.val⁻¹*y.val) _
  rw [←ew]
  exact path_of_reads (cut Y C) cutread

#print axioms separated_components
end
end WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal

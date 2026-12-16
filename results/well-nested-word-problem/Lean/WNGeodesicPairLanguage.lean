import WNCyclicUndistorted
import Mathlib.Data.List.Chain

namespace WellNestedWordProblem.GeodesicPairs
open WellNestedMCFG
variable {A B T:Type}

private noncomputable def profile (R:T→T→Prop) (w:List T) :
    Option T × Option T × Bool := by
  classical
  exact (w.head?,w.getLast?,decide (w.IsChain R))

private theorem profile_append (R:T→T→Prop) (u u' v v':List T)
    (hu:profile R u = profile R u') (hv:profile R v = profile R v') :
    profile R (u++v)=profile R (u'++v') := by
  classical
  have heads {a b:List T} (h:profile R a=profile R b) : a.head?=b.head? := congrArg Prod.fst h
  have lasts {a b:List T} (h:profile R a=profile R b) : a.getLast?=b.getLast? := congrArg (fun p=>p.2.1) h
  have ok {a b:List T} (h:profile R a=profile R b) : a.IsChain R ↔ b.IsChain R := by
    simpa [profile] using congrArg (fun p=>p.2.2) h
  simp only [profile,List.head?_append,List.getLast?_append,List.isChain_append,
    heads hu,heads hv,lasts hu,lasts hv,ok hu,ok hv]

theorem chain_closed [Finite T] (L:Language T) (wp:IsWellNestedMCFL L) (R:T→T→Prop) :
    IsWellNestedMCFL {w | w∈L ∧ w.IsChain R} := by
  classical
  exact (by simpa [profile] using WNPlane.regular_closed wp (profile R) (profile_append R) (fun p=>p.2.2=true))

def adjacency (R:B→B→Prop) : Sum B A → Sum B A → Prop
  | .inl x,.inl y => R x y
  | .inr _,.inl _ => False
  | _,_ => True

def pair (u:List B) (v:List A) : List (Sum B A) := u.map Sum.inl ++ v.map Sum.inr

theorem chain_pair (R:B→B→Prop) (u:List B) (v:List A) :
    (pair u v).IsChain (adjacency R) ↔ u.IsChain R := by
  rw [pair,List.isChain_append,List.isChain_map,List.isChain_map]
  constructor
  · exact fun h=>h.1
  · intro good
    refine ⟨good,?_,?_⟩
    · induction v with
      | nil => simp
      | cons x l ih =>
        rw [List.isChain_cons]
        exact ⟨fun _ _=>trivial,ih⟩
    · intro x hx y hy
      rw [List.getLast?_map] at hx
      rw [List.head?_map] at hy
      cases eu:u.getLast? <;> cases ev:v.head? <;> simp_all [adjacency] <;> subst_vars <;> trivial

theorem decode (R:B→B→Prop) (w:List (Sum B A)) (h:w.IsChain (adjacency R)) :
    ∃u v,w=pair u v ∧ u.IsChain R := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons x w ih =>
    obtain ⟨u,v,rfl,good⟩ := ih h.tail
    cases x with
    | inl b => exact ⟨b::u,v,rfl,(chain_pair R (b::u) v).mp h⟩
    | inr a =>
      cases u with
      | nil => exact ⟨[],a::v,rfl,by simp⟩
      | cons b u => exact False.elim (List.isChain_cons_cons.mp h).1

end WellNestedWordProblem.GeodesicPairs

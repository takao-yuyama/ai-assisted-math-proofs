import WellNestedWordProblem.CubicalGeometry.FillingPolygonLift

/-! Bounded products of peripheral cosets survive long fillings: every
quotient solution can be lifted to an actual solution, preserving each
fixed ordinary factor and the individual quotient class of every
variable peripheral factor. The depth depends only on the number of
peripheral slots and the ordinary lengths of the fixed factors. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}
  {N : (i : I) → Subgroup (P i)}

def slotCode (N : (i : I) → Subgroup (P i)) : Letter P → G ⊕ ((i : I) × (P i ⧸ N i))
  | .ordinary g => .inl g
  | .peripheral i h => .inr ⟨i,QuotientGroup.mk h⟩

noncomputable def slotCost (m : Marking ev) : Letter P → Nat
  | .ordinary g => m.norm.len g
  | .peripheral _ _ => 1

noncomputable def expandSlot (m : Marking ev) : Letter P → List (Letter P)
  | .ordinary g => (ordinary_word m P g).choose
  | .peripheral i h => [.peripheral i h]

theorem expand_data (m : Marking ev) (a : Letter P) :
    read (expandSlot m a)=a.value ∧ (expandSlot m a).length=slotCost m a ∧ ∀x∈expandSlot m a,Small m x := by
  cases a with
  | ordinary g =>
    obtain ⟨val,len,small,_⟩ := (ordinary_word m P g).choose_spec
    exact ⟨val,len,small⟩
  | peripheral i h => simp [expandSlot,slotCost,Small]

private theorem split_code {X Y : Type} (c : X → Y) (u v w : List X) (e : w.map c=(u++v).map c) :
    ∃a b,w=a++b ∧ a.map c=u.map c ∧ b.map c=v.map c := by
  rw [List.map_append] at e
  refine ⟨w.take u.length,w.drop u.length,(List.take_append_drop ..).symm,?_,?_⟩
  · have eq := congrArg (List.take (u.map c).length) e
    rw [List.take_left] at eq
    simpa only [List.map_take,List.length_map] using eq
  · have eq := congrArg (List.drop (u.map c).length) e
    rw [List.drop_left] at eq
    simpa only [List.map_drop,List.length_map] using eq

private theorem ordinary_rigid (u w : List (Letter P)) (ordinary : ∀a∈u,∃g,a=Letter.ordinary g)
    (eq : w.map (slotCode N)=u.map (slotCode N)) : w=u := by
  induction u generalizing w with
  | nil => exact List.map_eq_nil_iff.mp eq
  | cons a u ih =>
    obtain ⟨g,rfl⟩ := ordinary a List.mem_cons_self
    obtain ⟨e,t,rfl,head,tail⟩ := List.map_eq_cons_iff.mp eq
    cases e with
    | ordinary k =>
      have same : k=g := Sum.inl.inj head
      exact congrArg₂ List.cons (congrArg Letter.ordinary same) (ih t (fun b hb => ordinary b (List.mem_cons_of_mem _ hb)) tail)
    | peripheral => contradiction

theorem reconstruct (m : Marking ev) (w z : List (Letter P))
    (code : z.map (slotCode N)=(w.flatMap (expandSlot m)).map (slotCode N)) :
    ∃v : List (Letter P),v.map (slotCode N)=w.map (slotCode N) ∧ read v=read z := by
  induction w generalizing z with
  | nil => have eq : z=[] := List.map_eq_nil_iff.mp code; subst z; exact ⟨[],rfl,rfl⟩
  | cons h w ih =>
    obtain ⟨a,b,rfl,ca,cb⟩ := split_code (slotCode N) (expandSlot m h) (w.flatMap (expandSlot m)) z code
    obtain ⟨t,ct,rt⟩ := ih b cb
    cases h with
    | ordinary g =>
      have eq := ordinary_rigid _ a (ordinary_word m P g).choose_spec.2.2.2 ca
      refine ⟨.ordinary g::t,congrArg (_::·) ct,?_⟩
      rw [read_cons,read_append,eq,(ordinary_word m P g).choose_spec.1,rt]; rfl
    | peripheral i g =>
      obtain ⟨e,s,rfl,he,hs⟩ := List.map_eq_cons_iff.mp ca
      obtain rfl : s=[] := List.map_eq_nil_iff.mp hs
      exact ⟨e::t,congrArg₂ List.cons he ct,by simp [rt]⟩

theorem bounded_products [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i) :
    ∃D : Nat,∀k,∀{N : (i : I) → Subgroup (P i)}, (∀i,(N i).Normal) → Deep m N (D*(6+k)) →
      ∀w : List (Letter P),(w.map (slotCost m)).sum≤k → read w∈Subgroup.normalClosure (relations P N) →
      ∃v : List (Letter P),v.map (slotCode N)=w.map (slotCode N) ∧ read v=1 := by
  classical
  obtain ⟨D,lift_⟩ := lift_bounded C Q hyp qc am
  refine ⟨D,?_⟩
  intro k N normal deep w bound killed
  let _ := normal
  let expanded := w.flatMap (expandSlot m)
  have bounds (r : List (Letter P)) : read (r.flatMap (expandSlot m))=read r ∧
      (r.flatMap (expandSlot m)).length=(r.map (slotCost m)).sum := by
    induction r with
    | nil => exact ⟨rfl,rfl⟩
    | cons a r ih => simp only [List.flatMap_cons,read_append,read_cons,List.length_append,List.map_cons,List.sum_cons,
        (expand_data m a).1,(expand_data m a).2.1,ih.1,ih.2,and_self]
  let A (v : List (Letter P)) := v.map (slotCode N)=expanded.map (slotCode N) ∧ ∀a∈v,Small m a
  have start : A expanded := ⟨rfl,by
    intro a ha; obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp ha; exact (expand_data m b).2.2 a mem⟩
  obtain ⟨z,good,closed⟩ := lift_ k normal deep A (by
    intro v h
    have len := congrArg List.length h.1
    simp only [List.length_map] at len
    exact ⟨len ▸ (bounds w).2 ▸ bound,h.2⟩) (by
    intro l r i h g rel old
    have same : (QuotientGroup.mk' (N i)) g=(QuotientGroup.mk' (N i)) h := by
      apply mul_inv_eq_one.mp
      rw [←map_inv,←map_mul]; exact (QuotientGroup.eq_one_iff _).mpr rel
    have code : slotCode N (.peripheral i g)=slotCode N (.peripheral i h) :=
      congrArg (fun z => Sum.inr (α:=G) (Sigma.mk i z)) same
    refine ⟨by simpa only [List.map_append,List.map_cons,code] using old.1,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with left|right
    · exact old.2 a (List.mem_append_left _ left)
    · rcases List.mem_cons.mp right with rfl|rest
      · trivial
      · exact old.2 a (List.mem_append_right _ (List.mem_cons_of_mem _ rest)))
    ⟨expanded,start,(bounds w).1 ▸ killed⟩
  obtain ⟨v,code,val⟩ := reconstruct m w z good.1
  exact ⟨v,code,val.trans closed⟩

#print axioms bounded_products
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

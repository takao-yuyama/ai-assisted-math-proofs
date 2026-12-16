import TreeVertexFibers
import TreeParallelSections
import CenterQuotient

/-! Extend equivariant transport from representatives of unoriented edge
orbits to each oriented edge. Reversing a representative uses the inverse
bijection. No element is allowed to interchange the ends of an edge. -/
namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets (Subgroup)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {G V F : Type} [GroupLaw G] {t : Rooted V}

structure Edge (t : Rooted V) where
  src : V
  dst : V
  edge : t.Adj src dst

@[ext] theorem Edge.ext {x y : Edge t} (h : x.src=y.src) (h' : x.dst=y.dst) : x=y := by
  cases x; cases y; cases h; cases h'; rfl

def Edge.rev (e : Edge t) : Edge t := ⟨e.dst,e.src,e.edge.symm⟩
@[simp] theorem Edge.rev_rev (e : Edge t) : e.rev.rev=e := rfl
def Action.onEdge (a : Action G V t) (g : G) (e : Edge t) : Edge t :=
  ⟨a.act g e.src,a.act g e.dst,a.edge g e.edge⟩

variable (a : Action G V t)
@[simp] theorem edge_one (e : Edge t) : a.onEdge 𝟙 e=e := Edge.ext (a.unit _) (a.unit _)
theorem edge_mul (g h : G) (e : Edge t) : a.onEdge (g⋆h) e = a.onEdge g (a.onEdge h e) :=
  Edge.ext (a.mul ..) (a.mul ..)
@[simp] theorem edge_rev (g : G) (e : Edge t) : a.onEdge g e.rev=(a.onEdge g e).rev := rfl

theorem opposite_impossible (no : NoInversion a) (g h : G) (e : Edge t) :
    a.onEdge g e ≠ (a.onEdge h e).rev := by
  intro eq
  have x := congrArg (a.onEdge (ι h)) eq
  rw [← edge_mul,edge_rev,← edge_mul,GroupLaw.inv_mul,edge_one] at x
  exact no (ι h⋆g) e.src e.dst e.edge (congrArg Edge.src x) (congrArg Edge.dst x)

def edgeOrbit : Setoid (Edge t) where
  r e f := ∃ g, a.onEdge g e=f ∨ (a.onEdge g e).rev=f
  iseqv := {
    refl e := ⟨𝟙,Or.inl (edge_one a e)⟩
    symm := by
      rintro e _ ⟨g,rfl | rfl⟩
      · exact ⟨ι g,Or.inl (by rw [← edge_mul,GroupLaw.inv_mul,edge_one])⟩
      · exact ⟨ι g,Or.inr (by rw [edge_rev,← edge_mul,GroupLaw.inv_mul,edge_one,Edge.rev_rev])⟩
    trans := by
      rintro e _ _ ⟨g,rfl | rfl⟩ ⟨h,rfl | rfl⟩ <;>
        refine ⟨h⋆g,?_⟩ <;> simp [edge_mul]
  }

noncomputable def origin (e : Edge t) : Edge t := Classical.choose (Quotient.exists_rep (Quotient.mk (edgeOrbit a) e))

theorem origin_same {e f : Edge t} (r : (edgeOrbit a).r e f) : origin a e=origin a f := by
  exact congrArg (fun q : Quotient (edgeOrbit a) => Classical.choose (Quotient.exists_rep q)) (Quotient.sound r)

theorem origin_reaches (e : Edge t) : (edgeOrbit a).r (origin a e) e :=
  Quotient.exact (Classical.choose_spec (Quotient.exists_rep _))

theorem origin_rev (e : Edge t) : origin a e.rev=origin a e :=
  (origin_same a (e := e) (f := e.rev) ⟨𝟙,Or.inr (by rw [edge_one])⟩).symm

theorem origin_move (g : G) (e : Edge t) : origin a (a.onEdge g e)=origin a e :=
  (origin_same a (e := e) (f := a.onEdge g e) ⟨g,Or.inl rfl⟩).symm

variable {a}
def edgeGroup (a : Action G V t) (e : Edge t) : Subgroup G where
  mem k := a.onEdge k e=e
  one := edge_one a e
  mul := by intro k h hk hh; rw [edge_mul,hh,hk]
  inv := by intro k eq; have val := congrArg (a.onEdge (ι k)) eq
            rw [← edge_mul,GroupLaw.inv_mul,edge_one] at val; exact val.symm

variable (b : VertexFiber a F)
def restricted (e : Edge t) (v : V) (fixes : ∀ k : {g // (edgeGroup a e).mem g}, a.act k.val v=v) :
    RegularAction {g // (edgeGroup a e).mem g} F where
  act k x := b.move k.val v x
  one := b.unit v
  mul k h x := by change b.move (k.val⋆h.val) v x=_; rw [b.mul,fixes h]
  free k x eq := Subtype.ext (b.free k.val v x (fixes k) eq)

noncomputable def doubled : VertexFiber a (F×F) where
  move g v x := (b.move g v x.1,x.2)
  unit v x := by simp [b.unit]
  mul g h v x := by simp [b.mul]
  free g v x fixed eq := b.free g v x.1 fixed (congrArg Prod.fst eq)

def srcAct (e : Edge t) := restricted b e e.src (fun k => congrArg Edge.src k.property)
def dstAct (e : Edge t) := restricted b e e.dst (fun k => congrArg Edge.dst k.property)

structure Crossing (b : VertexFiber a F) (e : Edge t) where
  go : F → F
  ungo : F → F
  back : ∀ x, ungo (go x)=x
  forth : ∀ y, go (ungo y)=y
  go_equiv : ∀ k, a.onEdge k e=e → ∀ x, go (b.move k e.src x)=b.move k e.dst (go x)
  ungo_equiv : ∀ k, a.onEdge k e=e → ∀ x, ungo (b.move k e.dst x)=b.move k e.src (ungo x)

noncomputable def baseCross (e : Edge t) : Crossing (doubled b) e where
  go := twist (srcAct b e) (dstAct b e)
  ungo := twist (dstAct b e) (srcAct b e)
  back := twist_symm (srcAct b e) (dstAct b e)
  forth := twist_symm (dstAct b e) (srcAct b e)
  go_equiv k fixed x := twist_natural (srcAct b e) (dstAct b e) ⟨k,fixed⟩ x.1 x.2
  ungo_equiv k fixed x := twist_natural (dstAct b e) (srcAct b e) ⟨k,fixed⟩ x.1 x.2

end MullerSchupp.GroupTree

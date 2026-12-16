import TreeFundamentalDomain
import TreeEdgeTransport
import FreeBasisTest

/-! Orient the edge orbits outside a connected fundamental domain. Each
oriented edge receives its basis label, its inverse, or the identity. -/
namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.FreeWordProblem MullerSchupp.GrammarDifferences
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {G V Z : Type} [GroupLaw G] [GroupLaw Z] {t : Rooted V} {a : Action G V t}
variable (d : Domain a)

noncomputable def change (e : Edge t) := ι (coordinate d e.src) ⋆ coordinate d e.dst

theorem change_move (free : VertexFree a) (g : G) (e : Edge t) :
    change d (a.onEdge g e)=change d e := by
  simp [change,Action.onEdge,coordinate_act d free,MullerSchupp.PathGrowth.inv_product,GroupLaw.assoc,MullerSchupp.PathGrowth.inv_left]

theorem change_rev (e : Edge t) : change d e.rev=ι (change d e) := by
  simp [change,Edge.rev,MullerSchupp.PathGrowth.inv_product,MullerSchupp.PathGrowth.inv_invol]

def Forward (e : Edge t) := ∃ g, a.onEdge g (origin a e)=e

theorem forward_move (g : G) (e : Edge t) : Forward (a := a) (a.onEdge g e) ↔ Forward (a := a) e := by
  unfold Forward
  rw [origin_move]
  constructor
  · rintro ⟨h,eq⟩
    exact ⟨ι g⋆h,by rw [edge_mul,eq,← edge_mul,GroupLaw.inv_mul,edge_one]⟩
  · rintro ⟨h,eq⟩; exact ⟨g⋆h,by rw [edge_mul,eq]⟩

theorem forward_rev (no : NoInversion a) (e : Edge t) : Forward (a := a) e.rev ↔ ¬Forward (a := a) e := by
  unfold Forward
  rw [origin_rev]
  constructor
  · rintro ⟨g,eg⟩ ⟨h,eh⟩
    exact opposite_impossible a no g h _ (by rw [eg,eh])
  · intro neg
    obtain ⟨g,eq | eq⟩ := origin_reaches a e
    · exact False.elim (neg ⟨g,eq⟩)
    · exact ⟨g,congrArg Edge.rev eq⟩

theorem origin_id (e : Edge t) : origin a (origin a e)=origin a e :=
  origin_same a (origin_reaches a e)

abbrev TreeBasis := {e : Edge t // origin a e=e ∧ change d e≠𝟙}

noncomputable def label (assign : TreeBasis d → Z) (r : Edge t) (canon : origin a r=r) (positive : Prop) : Z := by
  classical
  exact if h : change d r=𝟙 then 𝟙 else
    if positive then assign ⟨r,canon,h⟩ else ι (assign ⟨r,canon,h⟩)

noncomputable def edgeLabel (assign : TreeBasis d → Z) (e : Edge t) : Z :=
  label d assign (origin a e) (origin_id (a := a) e) (Forward (a := a) e)

theorem label_move (assign : TreeBasis d → Z) (g : G) (e : Edge t) :
    edgeLabel d assign (a.onEdge g e)=edgeLabel d assign e := by
  simp only [edgeLabel,origin_move,forward_move]

theorem label_rev (no : NoInversion a) (assign : TreeBasis d → Z) (e : Edge t) :
    edgeLabel d assign e.rev=ι (edgeLabel d assign e) := by
  classical
  simp only [edgeLabel,origin_rev,forward_rev no]
  by_cases zero : change d (origin a e)=𝟙 <;> by_cases f : Forward (a := a) e <;>
    simp [label,zero,f,MullerSchupp.PathGrowth.inv_invol,show ι (𝟙 : Z)=𝟙 from (PathGrowth.inv_unique (GroupLaw.one_mul 𝟙)).symm]

noncomputable def treeGen (b : TreeBasis d) : G := change d b.val

theorem label_gen (free : VertexFree a) (no : NoInversion a) (e : Edge t) :
    edgeLabel d (treeGen d) e=change d e := by
  classical
  obtain ⟨g,pos | neg⟩ := origin_reaches a e
  · have f : Forward (a := a) e := ⟨g,pos⟩
    have changeEq : change d e=change d (origin a e) := (congrArg (change d) pos.symm).trans (change_move d free g _)
    by_cases h : change d (origin a e)=𝟙 <;> simp [edgeLabel,label,f,h,treeGen,changeEq]
  · have nf : ¬Forward (a := a) e := by
      rintro ⟨h,eq⟩
      exact opposite_impossible a no h g _ (eq.trans neg.symm)
    have changeEq : change d e=ι (change d (origin a e)) :=
      (congrArg (change d) neg.symm).trans ((change_rev d _).trans (congrArg GroupLaw.inv (change_move d free g _)))
    by_cases h : change d (origin a e)=𝟙 <;>
      simp [edgeLabel,label,nf,h,treeGen,changeEq,show ι (𝟙 : G)=𝟙 from (PathGrowth.inv_unique (GroupLaw.one_mul 𝟙)).symm]

theorem label_flat (free : VertexFree a) (assign : TreeBasis d → Z) (e : Edge t) (h : change d e=𝟙) :
    edgeLabel d assign e=𝟙 := by
  obtain ⟨g,eg | eg⟩ := origin_reaches a e
  · have c := (change_move d free g (origin a e)).symm.trans ((congrArg (change d) eg).trans h)
    simp [edgeLabel,label,c]
  · have c := (congrArg GroupLaw.inv (change_move d free g (origin a e))).symm.trans
      ((change_rev d _).symm.trans ((congrArg (change d) eg).trans h))
    have inv := congrArg GroupLaw.inv c
    rw [MullerSchupp.PathGrowth.inv_invol,show ι (𝟙 : G)=𝟙 from (PathGrowth.inv_unique (GroupLaw.one_mul 𝟙)).symm] at inv
    simp [edgeLabel,label,inv]

theorem label_basis (assign : TreeBasis d → Z) (b : TreeBasis d) : edgeLabel d assign b.val=assign b := by
  classical
  have pos : Forward (a := a) b.val := ⟨𝟙,by rw [b.property.1,edge_one]⟩
  simp [edgeLabel,b.property.1,label,b.property.2,pos]

theorem step_spelt (free : VertexFree a) (no : NoInversion a) (e : Edge t) :
    ∃ w, read (letter (treeGen d)) w=change d e := by
  classical
  rw [← label_gen d free no]
  by_cases zero : change d (origin a e)=𝟙
  · exact ⟨[],by simp [MullerSchupp.GrammarDifferences.read,edgeLabel,label,zero]⟩
  · let b : TreeBasis d := ⟨origin a e,origin_id e,zero⟩
    by_cases f : Forward (a := a) e
    · exact ⟨[(b,false)],by simp [MullerSchupp.GrammarDifferences.read,letter,edgeLabel,label,f,zero,b]⟩
    · exact ⟨[(b,true)],by simp [MullerSchupp.GrammarDifferences.read,letter,edgeLabel,label,f,zero,b]⟩

end MullerSchupp.GroupTree

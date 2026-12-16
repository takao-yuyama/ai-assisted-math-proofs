import WNGraphPairWhiteheadNeighbors
namespace WellNestedWordProblem.GraphPair
variable {E I:Type} {w:Whitehead.Multiword I E}
open WellNestedWordProblem.GraphPair.Whitehead

abbrev RosePiece (w:Multiword I E) := Piece (cyclicNext w) (cyclicDir w)
abbrev Germ (w:Multiword I E) := turnGerm (cyclicNext w) (cyclicDir w)

namespace FullRose
variable {p:RosePiece w} (h:FullRose (cyclicNext w) (cyclicDir w) p)
include h

theorem vertex_bijection (full:FullSupport w) :
    Function.Bijective (fun v:CodeVertex p.val=>Germ w v.val) := by
  refine ⟨fun u v eq=>Subtype.ext ?_,fun a=>?_⟩
  · exact u.property.2.symm.trans (((h.exact_germ _ _).mpr eq).trans v.property.2)
  · obtain ⟨f,hf⟩:=all_germs full a
    exact ⟨codeOwner p.property ⟨f,h.full _⟩,((p.property f (h.full _)).2.2).trans hf⟩

noncomputable def vertices (full:FullSupport w) : CodeVertex p.val ≃ Direction E :=
  Equiv.ofBijective _ (h.vertex_bijection full)

abbrev lifted (t:Tag w) (b:Bool) : CodeVertex p.val := codeOwner p.property ⟨(t,b),h.full t⟩

theorem vertex_lift (full:FullSupport w) (t:Tag w) (b:Bool) :
    h.vertices full (h.lifted t b)=Germ w (t,b) := (p.property (t,b) (h.full t)).2.2

/-- The full rose piece has exactly one component at a minimizing
indecomposable marking. -/
theorem one_site (full:FullSupport w) (conn:ConnectedTurns w) (u v:CodeVertex p.val) :
    Piece.site p u=Piece.site p v := by
  classical
  by_contra ne
  let e:=h.vertices full
  let test (j:Direction E) := decide (Piece.site p (e.symm j)=Piece.site p u)
  obtain ⟨i,z,hz,gap⟩:=conn test ⟨e u,by simp [test]⟩ ⟨e v,by simp [test,Ne.symm ne]⟩
  obtain ⟨t,eq⟩:=(tag_flags w z).mp ⟨i,hz⟩
  rw [←eq] at gap
  have match_sites := Piece.turn_site p t (h.full t)
  change Piece.site p (h.lifted t true)=Piece.site p (h.lifted t false) at match_sites
  apply gap
  change test (Germ w (t,false))=test (Germ w (t,true))
  rw [←h.vertex_lift full,←h.vertex_lift full]
  simp [test,e,match_sites]

/-- Turns in the coded piece realize precisely the input graph's
labelled Whitehead adjacencies. -/
theorem find_edge (full:FullSupport w) {a b:Direction E} (edge:∃i,∃z∈ring (w i),joins a b z) :
    ∃t:Tag w,∃side:Bool,h.vertices full (h.lifted t side)=a ∧ h.vertices full (h.lifted t (!side))=b := by
  obtain ⟨i,z,mem,order⟩:=edge
  obtain ⟨t,eq⟩:=(tag_flags w z).mp ⟨i,mem⟩
  rcases order with same|rev
  · have q:=eq.trans same
    exact ⟨t,false,(h.vertex_lift full ..).trans (congrArg Prod.fst q),(h.vertex_lift full ..).trans (congrArg Prod.snd q)⟩
  · have q:=eq.trans rev
    exact ⟨t,true,(h.vertex_lift full ..).trans (congrArg Prod.snd q),(h.vertex_lift full ..).trans (congrArg Prod.fst q)⟩

end FullRose
end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.FullRose.one_site

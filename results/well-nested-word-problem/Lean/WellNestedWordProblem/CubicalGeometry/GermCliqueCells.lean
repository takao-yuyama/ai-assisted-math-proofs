import WellNestedWordProblem.CubicalGeometry.CornerStabilizers

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

def GermClique (S:Finset (Germ seeds)):Prop:=∀a∈S,∀b∈S,a≠b→(germGraph seeds).Adj a b

/-- A nonempty finite clique in a vertex link spans an original cell
whose pointwise stabilizer fixes exactly all of the prescribed germs
simultaneously. -/
theorem germ_clique_cell (disc:Discrete seeds) (S:Finset (Germ seeds)) (live:S.Nonempty) (complete:GermClique S) :
    let _:=germAction disc
    ∃c:Finset (Orientation seeds),Good c ∧ (∀a∈S,a.base.val∈c ∧ a.tip.val∈c) ∧
      ∀g:G,g∈pointGroup c ↔ ∀a∈S,g•a=a := by
  classical
  let _:=germAction disc
  dsimp only
  obtain ⟨e,he⟩:=live
  have root (a:Germ seeds) (ha:a∈S):a.base=e.base := by
    by_cases eq:a=e
    · rw [eq]
    · exact (complete a ha e he eq).1
  let tip (a:S):Direction e.base:=⟨a.val.tip,(root a.val a.property) ▸ a.val.edge⟩
  let U:=S.attach.image tip
  have clique (a) (ha:a∈U) (b) (hb:b∈U) (diff:a≠b):(linkGraph e.base).Adj a b := by
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp hb
    have xy:x.val≠y.val:=fun eq=>diff (congrArg tip (Subtype.ext eq))
    obtain ⟨_,_,d,ne,first,second⟩:=complete _ x.property _ y.property xy
    exact ⟨diff,d,(root x.val x.property) ▸ ne,first,second⟩
  obtain ⟨c,good,base,faces,fix⟩:=corner_stabilizer_cell e.base U clique
  have tips (a:Germ seeds) (ha:a∈S):a.tip.val∈c:=faces (tip ⟨a,ha⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
  refine ⟨c,good,fun a ha=>⟨(root a ha).symm ▸ base,tips a ha⟩,?_⟩
  intro g
  constructor
  · intro hg a ha
    apply Germ.ext' <;> apply Subtype.ext
    · exact mem_pointGroup.mp hg _ ((root a ha).symm ▸ base)
    · exact mem_pointGroup.mp hg _ (tips a ha)
  · intro acts
    apply (fix g).mpr
    refine ⟨congrArg (fun a:Germ seeds=>a.base.val) (acts e he),?_⟩
    intro d hd
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hd
    exact congrArg (fun a:Germ seeds=>a.tip.val) (acts _ a.property)

/-- A finite list of germs contains, after one common translation, all
members of any nonempty clique, independent of its size. -/
theorem germ_clique_reps (disc:Discrete seeds) (L:LocalFamily seeds) :
    let _:=germAction disc
    ∃R:Finset (Germ seeds),∀S:Finset (Germ seeds),S.Nonempty → GermClique S → ∃g:G,∀a∈S,g•a∈R := by
  classical
  let _:=germAction disc
  dsimp only
  let U:=L.cells.biUnion id
  let stamp (a:Germ seeds):=(a.base.val,a.tip.val)
  have inj:Function.Injective stamp:=fun _ _ eq=>Germ.ext' (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  let all_ : {a:Germ seeds | stamp a∈U×ˢU}.Finite := (U×ˢU).finite_toSet.preimage inj.injOn
  refine ⟨all_.toFinset,?_⟩
  intro S live adj
  obtain ⟨c,good,inc,_⟩:=germ_clique_cell disc S live adj
  obtain ⟨g,rep⟩:=L.cover c good
  refine ⟨g,?_⟩
  intro a ha
  apply all_.mem_toFinset.mpr
  exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨_,rep,Finset.mem_image_of_mem _ (inc a ha).1⟩,
    Finset.mem_biUnion.mpr ⟨_,rep,Finset.mem_image_of_mem _ (inc a ha).2⟩⟩

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.germ_clique_reps

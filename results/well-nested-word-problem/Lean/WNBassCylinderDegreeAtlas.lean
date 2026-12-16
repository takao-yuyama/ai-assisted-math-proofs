import WNBassCylinderCoreSides
import WNBassCylinderCoreCharts
import WNBassCyclicResidueSystem
import WNBassResidueFibers
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
variable (live:LiveEdges a) (cyclic:CyclicEdges a) (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
variable (v:V) (branch:¬Pruning.Terminal (Cylinders.tree t (direction live)) (.inl v))
local notation "C" => coreAction live cyclic m wp v branch
local notation "A" => cylinderAction live cyclic m wp
variable (d:Domain (coreAction live cyclic m wp v branch))
local notation "sides" => side live cyclic m wp v branch d
local notation "crosses" => alternates live cyclic m wp v branch d
variable (tf:∀x:G,IsOfFinOrder x→x=1)
variable (z:∀q,Rim (a:=coreAction live cyclic m wp v branch) (representative d q))
variable (span:∀q (x:Rim (a:=coreAction live cyclic m wp v branch) (representative d q)),∃n:ℤ,z q^n=x)

include tf span in
theorem center_numbers (c:Residues.Circles sides) :
    ∃(base:Fix C (d.point c.val)) (index:Ports d c.val→ℕ),(∀i,0 < index i) ∧
      (∀i,valueAtPort d c.val z i=base^(index i) ∨ valueAtPort d c.val z i=(base^(index i))⁻¹) ∧
      (∀h:Fix C (d.point c.val),∃k:ℤ,base^k=h) ∧ Function.Bijective (Residues.enumerate d c.val base index) ∧ MullerSchupp.ParentCosets.InfiniteOrder (base:G) ∧
      Nontrivial ((i:Ports d c.val)×Fin (index i)):=by
  obtain ⟨center,eq⟩:=center_site live v branch c.property
  have fx:Fix C (d.point c.val)=Fix A (.inr center):=(core_fix live cyclic m wp v branch _).trans (congrArg (Fix A) eq)
  have cyc:IsCyclic (Fix C (d.point c.val)):=fx.symm ▸ center_cyclic live cyclic m wp tf center
  obtain ⟨x,inf,mem⟩:=center_nonempty live cyclic m wp center
  have non:∃h:Fix C (d.point c.val),h≠1:=by
    refine ⟨⟨x,fx.symm ▸ mem⟩,fun h=>?_⟩
    have one:x=1:=congrArg Subtype.val h
    exact (WNPlane.MapDirections.infinite_iff _).mp inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by simp [one]⟩)
  obtain ⟨g,n,pos,sg,gen,bijection⟩:=Residues.data_ d c.val z span tf (core_edges live cyclic m wp v branch tf).2
    (core_noflip live cyclic m wp v branch) cyc non
  obtain ⟨p,q,ne,ep,eq'⟩:=core_stars live v branch eq
  obtain ⟨i,hi⟩:=bijection.surjective ⟨p,ep⟩
  obtain ⟨j,hj⟩:=bijection.surjective ⟨q,eq'⟩
  have never:MullerSchupp.ParentCosets.InfiniteOrder (g:G):=by
    apply (WNPlane.MapDirections.infinite_iff _).mpr
    intro tor
    have killed:g=1:=Subtype.ext (tf _ tor)
    obtain ⟨h,nh⟩:=non
    obtain ⟨k,hk⟩:=gen h
    exact nh (by rw [←hk,killed,one_zpow])
  refine ⟨g,n,pos,sg,gen,bijection,never,⟨i,j,fun same=>?_⟩⟩
  exact ne (congrArg Subtype.val (hi.symm.trans ((congrArg _ same).trans hj)))

include span tf in
theorem degree_atlas (fin:FiniteEdgeOrbits C):
    ∃(g:(c:Residues.Circles sides)→Fix C (d.point c.val)) (n:(c:Residues.Circles sides)→Ports d c.val→ℕ),
      (∀c i,0 < n c i) ∧ (∀c i,valueAtPort d c.val z i=(g c)^(n c i) ∨ valueAtPort d c.val z i=((g c)^(n c i))⁻¹) ∧
      (∀c,MullerSchupp.ParentCosets.InfiniteOrder (g c:G)) ∧ (∀c,Function.Bijective (Residues.enumerate d c.val (g c) (n c))) ∧
      ∀c:Residues.Circles sides,2≤WellNestedWordProblem.SurfaceGraph.Seam.depth (WellNestedWordProblem.SurfaceGraph.Seam.whereAt (Residues.circleOf d sides crosses) (Residues.order d sides crosses n)) c:=by
  classical
  choose g n pos signs _ bij never two using center_numbers live cyclic m wp v branch d tf z span
  let _ := finite_ends d fin
  exact ⟨g,n,pos,signs,never,bij,fun c=>Residues.depth_of_two d sides crosses n c (two c)⟩

#print axioms degree_atlas
end WellNestedWordProblem.BassSerre.Cylinders

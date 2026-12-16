import WNGrammarFiniteSpineSubgroup
import WNPlaneMarkedGeneration

/-! Every infinite cyclic commensurator is finitely generated, under the
single finite-action hypothesis on locally finite normal subgroups. -/
namespace WNPlane.CommensuratorSpines
open WellNestedMCFG WellNestedWordProblem.OrderedBranch WellNestedWordProblem.OrderedBranch.Circular WellNestedWordProblem.OrderedBranch.TwoRows
open MarkedTemplate PowerCoding ShortCoset VirtualCentralizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem system_subgroup (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (finite:FiniteAction G) (A:Axes.System G) (d:A.Dir) (b:G) (S:MarkedTemplate.System ev (A.axis d) b) :
    ∃H:Subgroup G,H.FG ∧ H≤commensuratorSubgroup (A.axis d) ∧ A.axis d∈H ∧ S.values⊆H := by
  let t := evalTok ev (A.axis d) b
  have unit (w) (hw:w∈S.gram.language) : (w.map t).prod=1 := by
    rw [S.language] at hw
    exact (read_eval t w).symm.trans hw.1
  have agree (z:List (Atom (Token T))) (r blue:Tuple (Token T)) :
      groupValue t r blue z=read t (atWord z blue r) := (read_eval _ _).symm
  have fix (z:List (Atom (Token T))) (blue:Tuple (Token T)) :
      z.flatMap (fixBlue blue)=fillBlue blue z := by
    unfold fillBlue
    apply List.flatMap_congr
    intro j _
    cases j <;> rfl
  obtain ⟨H,fg,sub,axis,inside⟩ := finite_template_subgroup S.nested t unit m wp finite A d
    S.forms S.finite_forms Format.head Format.u Format.v (by
      intro f hf
      obtain ⟨O,br⟩ := S.live f hf
      have rot := (S.valid f hf O br).1
      change List.IsRotated ((f.u.flatMap _++f.v.flatMap _).filterMap Sum.getRight?) _ at rot
      simpa only [List.filterMap_append,fix,fill_slots] using rot) (by
      intro f hf O br r dr
      rw [agree,agree]
      exact ((S.valid f hf O br).2 r dr).2) (by
      intro f hf O br r dr
      rw [agree]
      exact ((S.valid f hf O br).2 r dr).1)
  refine ⟨H,fg,sub,axis,?_⟩
  rintro _ ⟨f,hf,O,br,r,dr,rfl⟩
  exact (agree _ _ _).symm ▸ inside f hf O br r dr

theorem commensurator_fg (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (finite:FiniteAction G) (a:G) (inf:MullerSchupp.ParentCosets.InfiniteOrder a) :
    (commensuratorSubgroup a).FG := by
  obtain ⟨A⟩ := Axes.coherent m wp
  obtain ⟨d,rel⟩ := A.cover a inf
  have same : commensuratorSubgroup a=commensuratorSubgroup (A.axis d) :=
    Subgroup.ext (Axes.same_stabilizer rel)
  rw [same]
  obtain ⟨P,Q,generate⟩ := generator_systems m wp (A.axis d) (A.live d)
  obtain ⟨H,fgH,subH,ha,subP⟩ := system_subgroup m wp finite A d _ P
  obtain ⟨K,fgK,subK,_,subQ⟩ := system_subgroup m wp finite A d _ Q
  have eq : H⊔K=commensuratorSubgroup (A.axis d) := by
    refine le_antisymm (sup_le subH subK) ?_
    rw [←generate]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases hx with rfl|p|q
    · exact (le_sup_left : H≤H⊔K) ha
    · exact (le_sup_left : H≤H⊔K) (subP p)
    · exact (le_sup_right : K≤H⊔K) (subQ q)
  exact eq ▸ fgH.sup fgK

#print axioms commensurator_fg
end WNPlane.CommensuratorSpines

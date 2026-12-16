import WNGrammarRedFamily
import WNGrammarSpineAtoms
import WNIndependentSpineValues

namespace WNPlane.CommensuratorSpines
open WellNestedMCFG WellNestedWordProblem.OrderedBranch WellNestedWordProblem.OrderedBranch.TwoRows WellNestedWordProblem.OrderedBranch.Circular
open WellNestedWordProblem.PathCoefficients WellNestedWordProblem.PathCoefficients.Families WellNestedWordProblem.PathEquations
open MarkedTemplate VirtualCentralizer ShortCoset
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {T N G U:Type} [Group G]

theorem grammar_spine_cosets {Γ:Grammar T N} (wn:Γ.WellNested) (terminal:T→G)
    (unit:∀w∈Γ.language,(w.map terminal).prod=1)
    {ev:U→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (finite:FiniteAction G) (A:Axes.System G) (d:A.Dir) :
    ∃kr kb:ℕ,∃R:Set (Fin kr→G),∃B:Set (Fin kb→G),R.Finite ∧ B.Finite ∧
      ∀(a:N) (l:List (Atom T)),
        (∀O,Branch Γ a O → ∀r,Γ.Derives a r → groupValue terminal r (exterior O) l∈commensuratorSubgroup (A.axis d)) →
        ∀O,Branch Γ a O → ∀r,Spine Γ a r →
        ∃x∈R,∃y∈B,let v := (expr terminal kr kb l).eval (Sum.elim x y)
          v∈commensuratorSubgroup (A.axis d) ∧
          groupValue terminal r (exterior O) l*v⁻¹∈Subgroup.zpowers (A.axis d) := by
  let tf := WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite
  let select_ := canSelect_aligned tf m wp finite A
  obtain ⟨kr,R,Pr,rf,_,rg,red⟩ := red_family wn terminal tf m wp _ select_
  obtain ⟨kb,B,Pb,bf,_,bg,blue⟩ := Blue.interpolate wn terminal unit tf m wp _ select_
  refine ⟨kr,kb,R,B,rf,bf,?_⟩
  intro a l all O ctx r sp
  obtain ⟨hr,F,fClosed,⟨h,actualRed⟩,baseRed,varsR⟩ := red a r sp
  obtain ⟨hb,H,hClosed,⟨k,actualBlue⟩,baseBlue,varsB⟩ := blue a O ctx
  let p := expr terminal kr kb l
  let E := commensuratorSubgroup (A.axis d)
  have inE (s:F.params.Points) (t:H.params.Points) : p.eval (Sum.elim (F.value s) (H.value t))∈E := by
    apply binary_membership m wp A d p (WellNestedWordProblem.PathCoefficients.Branch.yields Γ terminal kr a) (Blue.exteriors Γ terminal kb a) _ (fClosed s) (hClosed t)
    rintro _ ⟨z,dz,rfl⟩ _ ⟨Q,bQ,rfl⟩
    rw [show p=expr terminal kr kb l from rfl,expr_eval _ _ _ _ _ (dz.arity.trans_le hr) ((exterior_length wn bQ).trans_le hb)]
    exact all Q bQ z dz
  refine ⟨_,baseRed,_,baseBlue,inE _ _,?_⟩
  have diff := reference_coset m wp A d p F H (fun i => rg _ (varsR ⟨i,rfl⟩))
    (fun i => bg _ (varsB ⟨i,rfl⟩)) inE h k
  rw [actualRed,actualBlue,show p=expr terminal kr kb l from rfl,expr_eval _ _ _ _ _
    (sp.derives.arity.trans_le hr) ((exterior_length wn ctx).trans_le hb)] at diff
  exact diff

#print axioms grammar_spine_cosets
end WNPlane.CommensuratorSpines

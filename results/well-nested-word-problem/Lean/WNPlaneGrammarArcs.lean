import WNPlaneGrammarScreens
import WNPlaneArcWitness

/-! For a real grammar hole, every group-theoretic premise of the
signed arc witness follows from its interpolated exterior and the common
electric presentation. The position hypotheses refer only to the real
red and blue component words. -/
namespace WNPlane.GrammarScreens
open WellNestedMCFG WellNestedWordProblem.PathCoefficients WellNestedWordProblem.PathCoefficients.Families WellNestedWordProblem.OrderedBranch.Circular
open EvaluationProduct OrientedCosets VirtualCentralizer WellNestedWordProblem.EndpointArcs WellNestedWordProblem.EndpointFreeProduct
open MullerSchupp.GrammarDifferences (read)
open RowProducts
attribute [local instance] WNPlane.projectInstance
variable {T N G U:Type} [Group G] {ev:U→G}

def LiteralArcs (terminal:T→G) (D:WellNestedWordProblem.Geometry.Distance G) (K C r:ℕ) (O:Tuple (T⊕ℕ)) (u:Tuple T) : Prop :=
  ∀(base anchor:G) (word:List T) (marks:List Bool) (seen:G×ℕ→Prop),
    (∀p≤word.length,seen (visit terminal base word marks p))→
    ∀lo hi:Fin r→ℕ,(∀i,lo i≤hi i)→(∀i,hi i≤word.length)→
    let B := blueValues terminal r O
    let U := redValues terminal r u
    let steps := fun i => B i*U (finRotate r i)
    (∀i,(visit terminal base word marks (hi i)).1=anchor*partialProduct steps i.val) →
    (∀i,(visit terminal base word marks (lo (finRotate r i))).1=anchor*partialProduct steps i.val*B i) →
    ∃arcs:List ((G×ℕ)×(G×ℕ)),arcs.length=r ∧
      (∀e∈arcs,seen e.1 ∧ seen e.2 ∧ D.d e.1.1 e.2.1≤(r-1)*K+C) ∧
      (∑i,(intervalMass marks (lo i) (hi i):ℤ))=(arcs.map WellNestedWordProblem.Geometry.displacement).sum

theorem from_family {Γ:Grammar T N} (terminal:T→G) (tf:TorsionFiniteWP) (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (vc:VCCommensurators G)
    (A:Axes.System G) {k:ℕ} {R:Set (Fin k→G)} (S:Screens Γ terminal m A k R)
    (n:N) (hn:n∈Branch.names Γ) (O:Tuple (T⊕ℕ)) (u:Tuple T) (der:Γ.Derives n u) (bound:Γ.arity n≤k)
    (F:Family G (Fin k)) (good:∀v,AdaptedBlock A (F.params.block v)) (base:F.value F.params.origin∈R)
    (recover:∃h,F.value h=Branch.values terminal k (exterior O))
    (law:∀h z,Γ.Derives n z→((List.range (Γ.arity n)).map (fun i => ((z.getD i []).map terminal).prod*padded k (F.value h) i)).prod=1) :
    LiteralArcs terminal (WellNestedWordProblem.Geometry.Electric.metric m S.pres) S.K S.C (Γ.arity n) O u := by
  classical
  let r := Γ.arity n
  let b := F.value F.params.origin
  let c := baseRow r b
  let q (i:Fin r) : Fin k := ⟨i.val,i.isLt.trans_le bound⟩
  let f := projection F.params
  have prep := adapted_bundle A F.params good
  obtain ⟨Q,hQ,redQ,gen,screen⟩ := S.byCase n hn b base u der
  choose W word using fun i:Fin r => lift_family A F good (q i)
  let w (i:Fin r) := (Monoid.CoprodI.Word.equiv (W i)).toList
  have spellingW (i:Fin r) : spelling (w i)=W i := Monoid.CoprodI.Word.equiv.symm_apply_apply _
  have rep (i:Fin r) (h:F.params.Points) : Ev A f h (spelling (w i))*c i=F.value h (q i) := by
    rw [spellingW,word i h]; simp [c,baseRow,b,padded,i.isLt.trans_le bound,q,f]
  obtain ⟨h,real⟩ := recover
  let B := blueValues terminal r O
  let red := redValues terminal r
  have actual (i:Fin r) : Ev A f h (spelling (w i))*c i=B i := by
    rw [rep]; exact congrFun real (q i)
  have closed (z:Tuple T) (hz:z∈Q) (p:F.params.Points) :
      (List.ofFn (fun i:Fin r => red z i*(Ev A f p (spelling (w i))*c i))).prod=1 := by
    have eq := law p z (redQ hz)
    rw [RowProducts.of_range] at eq
    convert eq using 1
    apply congrArg List.prod; apply congrArg List.ofFn; funext i
    rw [rep]; simp [red,redValues,padded,i.isLt.trans_le bound,q]
  have caps (i:Fin r) := S.constants b base i.val
  intro basepoint anchor whole marks seen visited lo hi ord ends
  dsimp only
  intro start finish
  have steps (j:Fin r) : Ev A f h (spelling (w j))*gaps c (red u) j=B j*red u (finRotate r j) := by
    rw [gaps,←mul_assoc,actual]
  apply arc_witness tf (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp vc A f prep w c red Q gen S.pool screen
    _ (electric_left m S.pres) S.K S.C S.near caps closed terminal basepoint anchor whole marks seen visited lo hi ord ends h u hQ
  · intro i; simpa only [steps] using start i
  · intro i; simpa only [steps,actual] using finish i

theorem grammar_arcs {Γ:Grammar T N} (wn:Γ.WellNested) (terminal:T→G)
    (unit:∀w∈Γ.language,(w.map terminal).prod=1) (tf:TorsionFiniteWP)
    (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (finite:FiniteAction G) (fg:∀a:G,MullerSchupp.ParentCosets.InfiniteOrder a→(ShortCoset.commensuratorSubgroup a).FG) :
    ∃(J Z:Type) (frame:WellNestedWordProblem.Geometry.Relative.Axes G J Z) (P:WellNestedWordProblem.Geometry.Relative.Presentation frame) (k K C:ℕ),
      P.ordinary=m.letters.map ev ∧ WellNestedWordProblem.Geometry.Itineraries.SoundReps frame P ∧ WellNestedWordProblem.Geometry.Powers.BigPowers frame.gen ∧
      ∀n O,WellNestedWordProblem.OrderedBranch.Branch Γ n O → Γ.arity n≤k ∧
        ∀u,Γ.Derives n u→LiteralArcs terminal (WellNestedWordProblem.Geometry.Electric.metric m P) K C (Γ.arity n) O u := by
  let marking := TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m
  obtain ⟨A⟩ := Axes.coherent marking wp
  obtain ⟨k,R,pool,rf,_,valid,all⟩ := Blue.parameterized_circle wn terminal unit tf marking wp (AdaptedBlock A)
    (canSelect_aligned tf marking wp finite A)
  obtain ⟨S⟩ := grammar_screens Γ terminal tf m wp A fg R rf
  have vc : VCCommensurators G := fun a ha => Axes.vc_of_fg tf marking wp a ha (fg a ha)
  refine ⟨S.tags,S.axes,S.frame,S.pres,k,S.K,S.C,S.ordinary,S.sound,S.big,?_⟩
  intro n O ctx
  obtain ⟨bound,F,recover,base,blocks,law⟩ := all n O ctx
  obtain ⟨k',bound'⟩ := Branch.arity_bound Γ
  obtain ⟨v,_,name,_,_⟩ := Blue.represents wn terminal unit k' bound' ctx
  refine ⟨bound,fun u der => ?_⟩
  exact from_family terminal tf m wp vc A S n (name ▸ v.property) O u der bound F
    (fun i => valid _ (blocks ⟨i,rfl⟩)) base recover law

#print axioms grammar_arcs
end WNPlane.GrammarScreens

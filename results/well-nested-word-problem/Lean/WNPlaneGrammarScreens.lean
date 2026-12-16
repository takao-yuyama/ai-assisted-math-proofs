import WNPlaneRedScreens
import WNPlaneCircuitVertices
import WNBranchParameterizedCircle

/-! For a fixed grammar, choose the common presentation and metric
bounds over all its productive node types and all finitely many
baseline blue tuples. This choice precedes each individual hole. -/
namespace WNPlane.GrammarScreens
open WellNestedMCFG WellNestedWordProblem.PathCoefficients WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.OrderedBranch.Circular
open WNPlane.EvaluationProduct OrientedCosets VirtualCentralizer
open WellNestedWordProblem.Geometry WellNestedWordProblem.EndpointCover
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {T N G U:Type} [Group G] {ev:U→G}

def redValues (terminal:T→G) (r:ℕ) (u:Tuple T) (i:Fin r) := ((u.getD i.val []).map terminal).prod
def blueValues (terminal:T→G) (r:ℕ) (O:Tuple (T⊕ℕ)) (i:Fin r) := (((exterior O).getD i.val []).map terminal).prod

def baseRow {k:ℕ} (r:ℕ) (c:Fin k→G) (i:Fin r) := padded k c i.val

structure Screens (Γ:Grammar T N) (terminal:T→G) (m:MullerSchupp.CenterGeometry.Marking ev)
    (A:Axes.System G) (k:ℕ) (R:Set (Fin k→G)) where
  tags : Type
  axes : Type
  frame : Relative.Axes G tags axes
  pres : Relative.Presentation frame
  ordinary : pres.ordinary=m.letters.map ev
  sound : Itineraries.SoundReps frame pres
  big : Powers.BigPowers frame.gen
  pool : Finset (Test (Line A) G)
  K : ℕ
  C : ℕ
  near : ∀t∈pool,∀g:G,t.holds Subtype.val g→(Electric.metric m pres).d 1 g≤K
  constants : ∀b∈R,∀n:ℕ,(Electric.metric m pres).d 1 (padded k b n)≤C
  byCase : ∀n∈Branch.names Γ,∀b∈R,∀u:Tuple T,Γ.Derives n u →
    let rows := rowsOf (baseRow (Γ.arity n) b) (redValues terminal (Γ.arity n))
    ∃Q:Set (Tuple T),u∈Q ∧ Q⊆{z | Γ.Derives n z} ∧
      Generic (fun l:Line A => l.val) (fun p:Fin (Γ.arity n)×Fin (Γ.arity n) =>
        fun x => (rows p.1 x)⁻¹*rows p.2 x) Q ∧ Screened A pool rows Q

theorem grammar_screens (Γ:Grammar T N) (terminal:T→G) (tf:TorsionFiniteWP)
    (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) (A:Axes.System G)
    (fg:∀a:G,MullerSchupp.ParentCosets.InfiniteOrder a→(ShortCoset.commensuratorSubgroup a).FG)
    {k:ℕ} (R:Set (Fin k→G)) (fin:R.Finite) : Nonempty (Screens Γ terminal m A k R) := by
  classical
  let _ : Finite R := fin.to_subtype
  let Ω := Branch.Vertex Γ × R
  let r (o:Ω) := Γ.arity o.1.val
  let rows (o:Ω) := rowsOf (baseRow (r o) o.2.val) (redValues terminal (r o))
  let red (o:Ω) := {z:Tuple T | Γ.Derives o.1.val z}
  let marking := TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m
  have vc : VCCommensurators G := fun a ha => Axes.vc_of_fg tf marking wp a ha (fg a ha)
  obtain ⟨pool,pieces,cover,good⟩ := red_screens (Ω:=Ω) tf marking wp vc A rows red
  obtain ⟨J,Z,F,P,ord,sound,big,K,near⟩ := electric_pool tf m wp A fg pool
  let D := Electric.metric m P
  let _ := Fintype.ofFinite R
  let sz (p:R×Fin k) := D.d 1 (p.1.val p.2)
  let C := Finset.univ.sup sz
  refine ⟨⟨J,Z,F,P,ord,sound,big,pool,K,C,near,?_,?_⟩⟩
  · intro b hb n
    by_cases h:n<k
    · exact (by simpa only [padded,dite_eq_left h] using
        (Finset.le_sup (f:=sz) (Finset.mem_univ ((⟨b,hb⟩:R),(⟨n,h⟩:Fin k)))))
    · change D.d 1 (padded k b n)≤C
      simp [padded,h,D.refl]
  · intro n hn b hb u hu
    let o:Ω := (⟨n,hn⟩,⟨b,hb⟩)
    obtain ⟨Q,hQ,huQ⟩ := (cover o u).mp hu
    obtain ⟨_,gen,screen⟩ := good o Q hQ
    exact ⟨Q,huQ,fun z hz => (cover o z).mpr ⟨Q,hQ,hz⟩,gen,screen⟩

end WNPlane.GrammarScreens

import WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
import WNGraphPairSchreierSheets
import WNGraphPairFiniteCrossingEdges
import WNGraphPairChangeOfMarking

namespace WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets
variable {B:Type} [DecidableEq B] (H:Subgroup (FreeGroup B)) (R:ℕ)

def carrier:Set (Sheet H):=atSheet H '' {g:FreeGroup B | FreeGroup.norm g≤R}
abbrev V:=(carrier H R)
abbrev E:={i:V H R × B // advance H (FreeGroup.of i.2) i.1.val∈carrier H R}
def src (e:E H R):V H R:=e.val.1
def dst (e:E H R):V H R:=⟨_,e.property⟩
def label (e:E H R):B:=e.val.2

instance instFiniteElemSheetFreeGroupV [Finite B]:Finite (V H R):=((BoundaryCut.norm_ball R).image (atSheet H)).to_subtype
instance instFiniteE [Finite B]:Finite (E H R):=inferInstanceAs (Finite (Subtype _))

def state (g:FreeGroup B) (h:FreeGroup.norm g≤R):V H R:=⟨atSheet H g,g,h,rfl⟩
def base:V H R:=state H R 1 (by simp)

theorem folded:Folded (src H R) (dst H R) (label H R):=by
  constructor
  · intro e f k h
    apply Subtype.ext
    exact Prod.ext h k
  · intro e f k h
    apply Subtype.ext
    have same:advance H (FreeGroup.of (label H R e)) (src H R e).val=advance H (FreeGroup.of (label H R f)) (src H R f).val:=
      congrArg Subtype.val h
    rw [k] at same
    exact Prod.ext (Subtype.ext ((travel H (FreeGroup.of (label H R f))).injective same)) k

abbrev Traces:=GraphRoutes.Route (src H R) (dst H R) (label H R)

private theorem ending (g:FreeGroup B) (w:List (Direction B)):FreeGroup.norm (g*eval w)≤FreeGroup.norm g+w.length:=by
  have h:FreeGroup.norm (eval w)≤w.length:=by rw [←mk_eval];exact FreeGroup.norm_mk_le
  exact (FreeGroup.norm_mul_le g _).trans (Nat.add_le_add_left h _)

theorem trace (g:FreeGroup B) (w:List (Direction B)) (h:FreeGroup.norm g+w.length≤R):
    Traces H R (state H R g (by omega)) (state H R (g*eval w) ((ending g w).trans h)) w:=by
  induction w generalizing g with
  | nil=>
    simpa [eval] using (GraphRoutes.Route.nil (src H R) (dst H R) (label H R) (state H R g (by simpa using h)))
  | cons a w ih=>
    have hk:FreeGroup.norm (g*WellNestedWordProblem.GraphPair.Whitehead.letter a)+w.length≤R:=by
      have sub:=FreeGroup.norm_mul_le g (WellNestedWordProblem.GraphPair.Whitehead.letter a)
      rw [norm_letter] at sub
      simp only [List.length_cons] at h;omega
    have next:=ih (g*WellNestedWordProblem.GraphPair.Whitehead.letter a) hk
    have equality:(g*WellNestedWordProblem.GraphPair.Whitehead.letter a)*eval w=g*eval (a::w):=by rw [eval_cons,mul_assoc]
    simp only [←equality]
    cases a with | mk b dir=>
      cases dir with
      | true=>
        let edge:E H R:=⟨(state H R g (by simp only [List.length_cons] at h;omega),b),
          ⟨g*WellNestedWordProblem.GraphPair.Whitehead.letter (b,true),show FreeGroup.norm (g*WellNestedWordProblem.GraphPair.Whitehead.letter (b,true))≤R by omega,rfl⟩⟩
        exact GraphRoutes.Route.pos (src H R) (dst H R) (label H R) edge next
      | false=>
        let from_:=state H R (g*WellNestedWordProblem.GraphPair.Whitehead.letter (b,false)) (by omega)
        have back:advance H (FreeGroup.of b) from_.val=atSheet H g:=by
          change atSheet H (g*(FreeGroup.of b)⁻¹*FreeGroup.of b)=_;rw [inv_mul_cancel_right]
        let edge:E H R:=⟨(from_,b),back ▸ (state H R g (by simp only [List.length_cons] at h;omega)).property⟩
        have reverse:dst H R edge=state H R g (by simp only [List.length_cons] at h;omega):=Subtype.ext back
        rw [←reverse]
        exact GraphRoutes.Route.neg (src H R) (dst H R) (label H R) edge next

theorem based_trace (g:FreeGroup B) (h:FreeGroup.norm g≤R):Traces H R (base H R) (state H R g h) g.toWord:=by
  have small:FreeGroup.norm (1:FreeGroup B)+g.toWord.length≤R:=by rw [FreeGroup.norm_one,zero_add];exact h
  have walk:=trace H R 1 g.toWord small
  simpa only [←mk_eval,FreeGroup.mk_toWord,one_mul,base] using walk

#print axioms based_trace
end WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall

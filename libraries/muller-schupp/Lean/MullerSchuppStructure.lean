import OptimalCutAutomorphisms
import WallLineCompactness
import ShellLineSeparator

/-! The invariant structure-tree action for an actual context-free group
word problem. The tree uses all normalized optimal cuts of uniformly bounded
order separating pairs of escaping rays. -/
namespace MullerSchupp.Structure
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry MullerSchupp.Layers MullerSchupp.CayleyCutWalls MullerSchupp.NestedWallTree
open MullerSchupp.FiniteTightCuts MullerSchupp.OptimalCutScore MullerSchupp.OptimalCutGeometry MullerSchupp.OptimalCutSelection MullerSchupp.OptimalCutAutomorphisms
open MullerSchupp.GrammarDifferences (read)
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

def translation (ev : T → G) (g : G) : Aut (Edge ev) where
  to x := g ⋆ x
  back x := ι g ⋆ x
  rightInv := MullerSchupp.PathGrowth.inv_left' g
  leftInv := MullerSchupp.PathGrowth.inv_left g
  edge x y := by
    constructor <;> rintro ⟨a,e⟩
    · exact ⟨a,by simpa [GroupLaw.assoc,MullerSchupp.PathGrowth.inv_left] using congrArg (fun b => ι g ⋆ b) e⟩
    · exact ⟨a,by simp [e,GroupLaw.assoc]⟩

theorem connected (m : Marking ev) : Connected (Edge ev) := by
  intro x y
  have path := Reach.zero m x y
  induction path with
  | stay _ => exact ⟨[],.nil _⟩
  | @step y z _ edge _ ih =>
    obtain ⟨es,p⟩ := ih; exact ⟨_,p.append (.cons edge (.nil _))⟩

def selected (m : Marking ev) (k : Nat) : Chosen ev k where
  member f := f 𝟙=false ∧ ∃ r s : Ray (Edge ev), Optimal k r s f
  normalized h := h.1
  nontrivial := by
    rintro f ⟨_,r,s,op⟩; obtain ⟨b,⟨n,left⟩,⟨j,right⟩⟩ := op.1.2.1
    cases b with
    | true => exact ⟨r.pt n,left _ (by omega)⟩
    | false => exact ⟨s.pt j,right _ (by omega)⟩
  tight := by
    rintro f ⟨_,r,s,opt⟩
    exact min_tight (fun h => Edge.reverse m h) (connected m) opt.1
  boundary := by
    rintro f ⟨_,r,s,opt⟩; exact bound_of_weight opt.1.1 opt.2.1
  shift := by
    rintro g f ⟨_,r,s,opt⟩
    refine ⟨by simp,?_⟩
    let A := translation ev g
    have natural := pull_optimal A opt
    refine ⟨ray (inverse A) r,ray (inverse A) s,?_⟩
    cases atG : f g with
    | false =>
      simp only [Bool.xor_false]
      change Optimal k _ _ (MullerSchupp.OptimalCutAutomorphisms.pull A f); exact natural
    | true =>
      simp only [Bool.xor_true]
      change Optimal k _ _ (neg (MullerSchupp.OptimalCutAutomorphisms.pull A f)); exact optimal_neg natural
  laminar := by
    rintro f h ⟨zeroF,r,s,first⟩ ⟨zeroH,t,u,second⟩ bothAt
    have nested := optimal_nested (fun edge => Edge.reverse m edge) (connected m) first second
    by_cases one : ∀x, f x=true → h x=true
    · exact Or.inl one
    · apply Or.inr; intro x hx
      cases fx : f x with
      | true => rfl
      | false =>
        apply False.elim; apply nested
        intro a b; cases a <;> cases b
        · exact ⟨𝟙,zeroF,zeroH⟩
        · exact ⟨x,fx,hx⟩
        · obtain ⟨y,bad⟩ := Classical.not_forall.mp one
          cases fy : f y <;> cases hy : h y <;> simp_all
        · exact bothAt

private theorem mem_sum {n : Nat} {xs : List Nat} (h : n∈xs) : n≤xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih => rcases List.mem_cons.mp h with rfl | tail; simp; have e := ih tail; simp only [List.sum_cons]; omega

def lineRay (m : Marking ev) (line : Int → G) (edge : ∀ i, Edge ev (line i) (line (i+1)))
    (geo : ∀i j, dist m.norm (line i) (line j)=(j-i).natAbs) (forward : Bool) : Ray (Edge ev) where
  pt n := line (if forward then (n:Int) else -(n:Int))
  step n := by
    cases forward with
    | true => exact edge _
    | false =>
      have e := (edge (-(n:Int)-1)).reverse m
      rw [show -(n:Int)-1+1= -(n:Int) by omega] at e
      change Edge ev (line (-(n:Int))) (line (-((n+1 : Nat):Int)))
      rw [show -((n+1 : Nat):Int)= -(n:Int)-1 by omega]; exact e
  escapes xs := by
    let radius (x : G) := dist m.norm (line 0) x
    let total := (xs.map radius).sum
    refine ⟨total+1,?_⟩; intro n hn h
    have le := mem_sum (List.mem_map.mpr ⟨_,h,rfl⟩ : radius (line (if forward then (n:Int) else -(n:Int))) ∈ xs.map radius)
    have size : radius (line (if forward then (n:Int) else -(n:Int)))=n := by
      change dist m.norm (line 0) _=n; rw [geo]; cases forward <;> simp
    rw [size] at le; change n≤total at le; omega

theorem actual_walls (m : Marking ev) (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙)) :
    ∃ k, MullerSchupp.WallLineCompactness.SplitsLines m (selected m k) := by
  obtain ⟨k,separator⟩ := MullerSchupp.ShellLineSeparator.cfl_uniform m cfl
  refine ⟨k,?_⟩; intro line edge geo
  obtain ⟨f,finite,weightBound,b,N,ends⟩ := separator line edge geo
  let r := lineRay m line edge geo true
  let s := lineRay m line edge geo false
  have first : Eventually r f b := ⟨N,fun j hj => (ends j hj).1⟩
  have second : Eventually s f (!b) := ⟨N,fun j hj => (ends j hj).2⟩
  obtain ⟨w,opt⟩ := exists_optimal r s finite ⟨b,first,second⟩ weightBound
  have choose : ∃ u : G → Bool, u 𝟙=false ∧ Optimal k r s u := by
    cases base : w 𝟙 with
    | false => exact ⟨w,base,opt⟩
    | true => exact ⟨neg w,by simp [neg,base],optimal_neg opt⟩
  obtain ⟨v,normalized,best⟩ := choose
  obtain ⟨c,⟨i,plus⟩,⟨j,minus⟩⟩ := best.1.2.1
  exact ⟨⟨v,normalized,r,s,best⟩,c,max i j,fun n hn => ⟨plus _ (by omega),minus _ (by omega)⟩⟩

theorem invariant_tree (m : Marking ev) (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙)) :
    ∃ (V : Type) (t : MullerSchupp.GroupTree.Rooted V) (a : MullerSchupp.GroupTree.Action G V t),
      MullerSchupp.GroupTree.FiniteOrbits a ∧ MullerSchupp.GroupTree.FiniteStabilizers a := by
  obtain ⟨k,separates⟩ := actual_walls m cfl
  let C := selected m k
  exact ⟨_,tree (system C),action (invariant C),finite_action_orbits C m,
    finite_stabilizers _ (MullerSchupp.WallLineCompactness.proper_of_splits m C separates)⟩

end MullerSchupp.Structure

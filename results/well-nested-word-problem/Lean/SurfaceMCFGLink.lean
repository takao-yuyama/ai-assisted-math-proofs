import SurfaceMCFGOuterEuler

/-! The link in the standard one-relator surface complex. Its vertices are
outgoing letters. Consecutive letters s,t of the relator join inverse(s) to t.
The three internal corners of each commutator and the corners between adjacent
commutators already form a connected spanning path. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Cells (coface)

def Line (s t : Letter g) : Prop := ∃pre post,relator g=pre++s::t::post

theorem back_edge (v : Vertex g) (s : Letter g) :
    (pointArc (advance v s) (inverse s)).1=(pointArc v s).1 := by
  cases s with
  | a i b => cases b <;> simp [pointArc,axis,forward,inverse]; exact rewind v (.a i true)
  | b i b => cases b <;> simp [pointArc,axis,forward,inverse]; exact rewind v (.b i true)

noncomputable def flag (H : Vertex g→C) (v : Vertex g) (s : Letter g) := H (coface (pointArc v s).1 true)

def ConstantAt (H : Vertex g→C) (v : Vertex g) := ∀e,(primal g).Touch [v] e→H (coface e true)=H (coface e false)

theorem on_flag {H : Vertex g→C} (v : Vertex g) (same : ConstantAt H v) (s : Letter g) (b : Bool) :
    flag H v s=H (coface (pointArc v s).1 b) := by
  cases b with
  | true => rfl
  | false =>
    apply same
    let a := pointArc v s
    have eq : (primal g).atEnd a.1 a.2=v := arc_start v s
    change (primal g).Touch [v] a.1
    cases dir : a.2 <;> rw [dir] at eq
    · exact Or.inr (List.mem_singleton.mpr eq)
    · exact Or.inl (List.mem_singleton.mpr eq)

theorem corner {H : Vertex g→C} (v : Vertex g) (same : ConstantAt H v) {s t : Letter g} (pair : Line s t) :
    flag H v (inverse s)=flag H v t := by
  obtain ⟨pre,post,rel⟩ := pair
  let f := follow v (back (pre++[s]))
  let u := follow f pre
  have ve : advance u s=v := by change follow (follow f pre) [s]=v; rw [←follow_append]; exact back_follow .. 
  have rhs : pointArc v t∈walk f (relator g) := by
    rw [rel,walk_append]
    apply List.mem_append_right
    change pointArc v t∈pointArc u s::pointArc (advance u s) t::_
    simp [ve]
  have lhs : pointArc u s∈walk f (relator g) := by
    rw [rel,walk_append]; exact List.mem_append_right _ (List.mem_cons_self)
  have left := (Cells.oriented_incidence f _ _).mp lhs
  have right := (Cells.oriented_incidence f _ _).mp rhs
  have e : (pointArc v (inverse s)).1=(pointArc u s).1 := ve ▸ back_edge u s
  calc flag H v (inverse s)=H (coface (pointArc v (inverse s)).1 (pointArc u s).2) := on_flag v same _ _
       _=H f := by rw [e]; exact congrArg H left.symm
       _=flag H v t := (congrArg H right).trans (on_flag v same _ _).symm

theorem block_at (g : Nat) (i : Fin g) : ∃tail,relator g=relPrefix g i.val (by omega)++handle i++tail := by
  have bigger (n : Nat) (ng : n≤g) (hi : i.val<n) :
      ∃tail,relPrefix g n ng=relPrefix g i.val (by omega)++handle i++tail := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases is : i.val=n
      · subst n; exact ⟨[],by simp [relPrefix]⟩
      · obtain ⟨tail,eq⟩ := ih (by omega) (by omega)
        exact ⟨tail++handle ⟨n,by omega⟩,by rw [relPrefix,eq,List.append_assoc]⟩
  exact bigger g (Nat.le_refl _) i.isLt

theorem corners_handle (i : Fin g) :
    Line (.a i true) (.b i true) ∧ Line (.b i true) (.a i false) ∧ Line (.a i false) (.b i false) := by
  obtain ⟨post,split⟩ := block_at g i
  let pre := relPrefix g i.val (by omega)
  refine ⟨⟨pre,.a i false::.b i false::post,?_⟩,⟨pre++[.a i true],.b i false::post,?_⟩,
    ⟨pre++[.a i true,.b i true],post,?_⟩⟩ <;> simpa [pre,handle,List.append_assoc] using split

theorem corner_next (i : Fin g) (next : i.val+1<g) : Line (.b i false) (.a ⟨i.val+1,next⟩ true) := by
  let j : Fin g := ⟨i.val+1,next⟩
  obtain ⟨post,split⟩ := block_at g j
  let pre := relPrefix g i.val (by omega)
  exact ⟨pre++[.a i true,.b i true,.a i false],.b j true::.a j false::.b j false::post,by
    simpa [pre,j,relPrefix,handle,List.append_assoc] using split⟩

/-- All cofaces touching any fixed primal vertex have the same value once
the two cofaces of every incident edge are required to have the same value. -/
theorem link_connected {H : Vertex g→C} (v : Vertex g) (same : ConstantAt H v) (s t : Letter g) : flag H v s=flag H v t := by
  have one (i : Fin g) : flag H v (.a i true)=flag H v (.b i false) ∧
      flag H v (.a i true)=flag H v (.a i false) ∧ flag H v (.a i true)=flag H v (.b i true) := by
    obtain ⟨ab,bA,AB⟩ := corners_handle i
    have u := corner v same ab; have w := corner v same bA; have z := corner v same AB
    change flag H v (.a i false)=flag H v (.b i true) at u
    change flag H v (.b i false)=flag H v (.a i false) at w
    change flag H v (.a i true)=flag H v (.b i false) at z
    exact ⟨z,z.trans w,(z.trans w).trans u⟩
  have pos : 0<g := by cases s with | a i _ | b i _ => exact Nat.zero_lt_of_lt i.isLt
  let zero : Fin g := ⟨0,pos⟩
  have chain (n : Nat) (h : n<g) : flag H v (.a zero true)=flag H v (.a ⟨n,h⟩ true) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin g := ⟨n,by omega⟩
      exact ((ih i.isLt).trans (one i).2.2).trans (corner v same (corner_next i h))
  have all (a : Letter g) : flag H v (.a zero true)=flag H v a := by
    cases a with
    | a i b => cases b with | false => exact (chain i i.isLt).trans (one i).2.1 | true => exact chain i i.isLt
    | b i b => cases b with | false => exact (chain i i.isLt).trans (one i).1 | true => exact (chain i i.isLt).trans (one i).2.2
  exact (all s).symm.trans (all t)

theorem at_vertex {H : Vertex g→C} (v : Vertex g) (same : ConstantAt H v) (s : Letter g) (e : Edge g)
    (a b : Bool) (atV : (primal g).atEnd e a=v) : flag H v s=H (coface e b) := by
  let t := arcLetter (e,a)
  have eq := point_back v (e,a) atV
  calc flag H v s=flag H v t := link_connected v same _ _
       _=H (coface (pointArc v t).1 b) := on_flag v same _ _
       _=H (coface e b) := by rw [show pointArc v t=(e,a) from eq]

end WellNestedWordProblem.SurfaceMCFG.Patches

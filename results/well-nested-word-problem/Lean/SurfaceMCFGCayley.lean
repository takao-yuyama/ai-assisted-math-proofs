import SurfaceMCFGArea

/-! The Cayley graph of the presented surface group, directed edges with
canonical orientation, and a discrete area 1-cochain on its vertices. -/

namespace WellNestedWordProblem.SurfaceMCFG
namespace Cayley

def congruence (g : Nat) : Setoid (Word g) :=
  ⟨Presentation g,⟨Presentation.refl,Presentation.symm,Presentation.trans⟩⟩
abbrev Vertex (g : Nat) := Quotient (congruence g)
def vertex (w : Word g) : Vertex g := Quotient.mk (congruence g) w
def origin (g : Nat) := vertex (g := g) []

def follow (v : Vertex g) (w : Word g) : Vertex g :=
  Quotient.liftOn v (fun u => vertex (u++w)) (fun _ _ h => Quotient.sound (h.mul (.refl w)))

@[simp] theorem follow_nil (v : Vertex g) : follow v []=v :=
  Quotient.inductionOn v (fun u => congrArg vertex (List.append_nil u))

theorem follow_append (v : Vertex g) (u w : Word g) : follow v (u++w)=follow (follow v u) w :=
  Quotient.inductionOn v (fun s => congrArg vertex (List.append_assoc s u w).symm)

theorem follow_equiv (v : Vertex g) {s t : Word g} (h : Presentation g s t) : follow v s=follow v t :=
  Quotient.inductionOn v (fun u => Quotient.sound ((Presentation.refl u).mul h))

@[simp] theorem double_inverse (s : Letter g) : inverse (inverse s)=s := by cases s <;> simp [inverse]

def back : Word g→Word g
  | [] => []
  | t::ts => back ts++[inverse t]

theorem back_front (w : Word g) : Presentation g (back w++w) [] := by
  induction w with
  | nil => exact .refl []
  | cons t ts ih =>
    have c := Presentation.cancel (inverse t)
    rw [double_inverse] at c
    have h := (Presentation.refl (back ts)).mul (c.mul (.refl ts))
    simpa only [back,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h.trans ih

theorem front_back (w : Word g) : Presentation g (w++back w) [] := by
  induction w with
  | nil => exact .refl []
  | cons t ts ih =>
    have h := ((Presentation.refl [t]).mul ih).mul (.refl [inverse t])
    simpa only [back,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h.trans (.cancel t)

@[simp] theorem follow_back (v : Vertex g) (w : Word g) : follow (follow v w) (back w)=v := by
  rw [←follow_append,follow_equiv v (front_back w),follow_nil]

@[simp] theorem back_follow (v : Vertex g) (w : Word g) : follow (follow v (back w)) w=v := by
  rw [←follow_append,follow_equiv v (back_front w),follow_nil]

theorem is_loop (v : Vertex g) (w : Word g) : follow v w=v ↔ Null w := by
  constructor
  · refine Quotient.inductionOn v (motive := fun v => follow v w=v → Null w) ?_
    intro s eq
    have rel : Presentation g (s++w) s := Quotient.exact eq
    have mul := (Presentation.refl (back s)).mul rel
    rw [←List.append_assoc] at mul
    have reduce := (back_front s).mul (.refl w)
    simp only [List.nil_append] at reduce
    exact reduce.symm.trans (mul.trans (back_front s))
  · intro h; rw [follow_equiv v h,follow_nil]

abbrev Axis (g : Nat) := Sum (Fin g) (Fin g)
def generator (s : Axis g) (b : Bool) : Letter g :=
  match s with | .inl i => .a i b | .inr i => .b i b
def axis : Letter g→Axis g
  | .a i _ => .inl i
  | .b i _ => .inr i
def forward : Letter g→Bool
  | .a _ b | .b _ b => b
@[simp] theorem generator_parts (s : Letter g) : generator (axis s) (forward s)=s := by cases s <;> rfl
@[simp] theorem axis_generator (s : Axis g) (b : Bool) : axis (generator s b)=s := by cases s <;> rfl
@[simp] theorem forward_generator (s : Axis g) (b : Bool) : forward (generator s b)=b := by cases s <;> rfl
@[simp] theorem inverse_generator (s : Axis g) (b : Bool) : inverse (generator s b)=generator s (!b) := by cases s <;> rfl

def advance (v : Vertex g) (s : Letter g) := follow v [s]

@[simp] theorem rewind (v : Vertex g) (s : Letter g) : advance (advance v s) (inverse s)=v := by
  change follow (follow v [s]) (back [s])=v
  exact follow_back v [s]

abbrev Edge (g : Nat) := Vertex g × Axis g
abbrev Arc (g : Nat) := Edge g × Bool

def pointArc (v : Vertex g) (s : Letter g) : Arc g :=
  ((if forward s then v else advance v s,axis s),forward s)

def arcStart (a : Arc g) : Vertex g :=
  if a.2 then a.1.1 else advance a.1.1 (generator a.1.2 true)

def arcEnd (a : Arc g) : Vertex g :=
  if a.2 then advance a.1.1 (generator a.1.2 true) else a.1.1

def arcLetter (a : Arc g) := generator a.1.2 a.2

@[simp] theorem arc_start (v : Vertex g) (l : Letter g) : arcStart (pointArc v l)=v := by
  rw [←generator_parts l]; generalize axis l=s; generalize forward l=b
  cases b <;> simp [arcStart,pointArc]
  simpa only [inverse_generator, Bool.not_false] using rewind v (generator s false)

@[simp] theorem arc_end (v : Vertex g) (l : Letter g) : arcEnd (pointArc v l)=advance v l := by
  rw [←generator_parts l]; generalize axis l=s; generalize forward l=b
  cases b <;> simp [arcEnd,pointArc]

@[simp] theorem arc_letter (v : Vertex g) (l : Letter g) : arcLetter (pointArc v l)=l := generator_parts _

theorem point_back (v : Vertex g) (a : Arc g) (h : arcStart a=v) : pointArc v (arcLetter a)=a := by
  subst v; obtain ⟨⟨u,s⟩,b⟩ := a
  cases b <;> simp [pointArc,arcStart,arcLetter]
  simpa only [inverse_generator, Bool.not_true] using rewind u (generator s true)

def walk (v : Vertex g) : Word g→List (Arc g)
  | [] => []
  | s::ss => pointArc v s :: walk (advance v s) ss

@[simp] theorem walk_length (w : Word g) (v : Vertex g) : (walk v w).length=w.length := by
  induction w generalizing v with | nil => rfl | cons a l ih => simp [walk,ih]

theorem walk_append (u w : Word g) (v : Vertex g) : walk v (u++w)=walk v u++walk (follow v u) w := by
  induction u generalizing v with
  | nil => simp [walk]
  | cons a l ih =>
    change pointArc v a::walk (advance v a) (l++w)=pointArc v a::(walk (advance v a) l++walk (follow v (a::l)) w)
    rw [ih,show follow v (a::l)=follow (advance v a) l from follow_append v [a] l]

def q0 : Probe := fun i => if i=0 then 1 else 0

theorem energy_q0 {g : Nat} (h : 0<g) : energy q0 g=1 := by
  induction g with
  | zero => omega
  | succ g ih =>
    cases g with
    | zero => decide
    | succ n =>
      change energy q0 (n+1)+q0 (n+1)*q0 (n+1)=1
      rw [ih (by omega)]; simp [q0]

def X (v : Vertex g) : Int := Quotient.liftOn v (fun w => (trace q0 w).x)
  (fun _ _ h => ((presentation_invariant h).choose_spec q0).1)
def Y (v : Vertex g) : Int := Quotient.liftOn v (fun w => (trace q0 w).y)
  (fun _ _ h => ((presentation_invariant h).choose_spec q0).2.1)

theorem x_follow (v : Vertex g) (w : Word g) : X (follow v w)=X v+(trace q0 w).x :=
  Quotient.inductionOn v (fun x => congrArg Trace.x (trace_append q0 x w))
theorem y_follow (v : Vertex g) (w : Word g) : Y (follow v w)=Y v+(trace q0 w).y :=
  Quotient.inductionOn v (fun x => congrArg Trace.y (trace_append q0 x w))

def integral (v : Vertex g) (s : Letter g) := X v*(step q0 s).y-Y v*(step q0 s).x
def cochain (e : Edge g) := integral e.1 (generator e.2 true)
def signedValue (a : Arc g) : Int := if a.2 then cochain a.1 else -cochain a.1

theorem cochain_step (v : Vertex g) (s : Letter g) : signedValue (pointArc v s)=integral v s := by
  cases s with
  | a i b | b i b => cases b <;> simp [signedValue,pointArc,cochain,integral,advance,
      x_follow,y_follow,trace,step,signed,Trace.mul,Trace.zero,generator,axis,forward] <;> grind

theorem discrete_stokes (w : Word g) (v : Vertex g) :
    ((walk v w).map signedValue).sum=(trace q0 w).z+X v*(trace q0 w).y-Y v*(trace q0 w).x := by
  induction w generalizing v with
  | nil => simp [walk,trace,Trace.zero]
  | cons a l ih =>
    have h := ih (advance v a)
    have z : (step q0 a).z=0 := by cases a <;> rfl
    rw [walk,List.map_cons,List.sum_cons,cochain_step,h]
    simp only [integral,advance,x_follow,y_follow,trace,Trace.zero,Trace.mul,z]
    grind

theorem closed_integral (w : Word g) (v : Vertex g) (positive : 0<g) (h : Null w) :
    ((walk v w).map signedValue).sum=2*area w := by
  obtain ⟨x,y,z⟩ := null_trace h q0
  simp [discrete_stokes,x,y,z,energy_q0 positive]

theorem face_integral (v : Vertex g) (positive : 0<g) :
    ((walk v (relator g)).map signedValue).sum=2 := by
  simp [discrete_stokes,relator,trace_relPrefix,energy_q0 positive]

end Cayley
end WellNestedWordProblem.SurfaceMCFG

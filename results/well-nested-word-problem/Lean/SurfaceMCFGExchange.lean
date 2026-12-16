import SurfaceMCFGArea
import ThreeTreeContext

/-! Four-word interchange in any two concrete outside contexts with the same holes. -/

namespace WellNestedWordProblem.SurfaceMCFG
open WellNestedWordProblem.ThreeTree.Grammar
open WellNestedWordProblem.WellNestedInsertion (Tuple)

private theorem step_linear (l : Letter g) (a : Int) (u : Probe) (b : Int) (v : Probe) :
    (step (mix a u b v) l).x=a*(step u l).x-b*(step v l).x ∧
    (step (mix a u b v) l).y=a*(step u l).y-b*(step v l).y := by
  cases l with
  | a i s | b i s => cases s <;> simp [step,signed,mix] <;> grind

private theorem trace_linear (w : Word g) (a : Int) (u : Probe) (b : Int) (v : Probe) :
    (trace (mix a u b v) w).x=a*(trace u w).x-b*(trace v w).x ∧
    (trace (mix a u b v) w).y=a*(trace u w).y-b*(trace v w).y := by
  induction w with
  | nil => simp [trace,Trace.zero]
  | cons l ls ih =>
    have h := step_linear l a u b v
    simp only [trace,Trace.mul]
    grind

def xChange (v w : Word g) : Form where
  eval q := (trace q v).x-(trace q w).x
  linear a u b t := by
    have h1 := (trace_linear v a u b t).1
    have h2 := (trace_linear w a u b t).1
    grind

def yChange (v w : Word g) : Form where
  eval q := (trace q v).y-(trace q w).y
  linear a u b t := by
    have h1 := (trace_linear v a u b t).2
    have h2 := (trace_linear w a u b t).2
    grind

def constraints (js : List Nat) (v w : Tuple (Letter g)) : List Form :=
  js.flatMap (fun j => [xChange (v j) (w j), yChange (v j) (w j)])

theorem constraints_length (js : List Nat) (v w : Tuple (Letter g)) :
    (constraints js v w).length=2*js.length := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [constraints,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at ih ⊢
    omega

def diff (q : Probe) (js : List Nat) (v w : Tuple (Letter g)) : Int :=
  (js.map (fun j => (trace q (v j)).z-(trace q (w j)).z)).sum

theorem plug_change (q : Probe) (c : Context (Letter g)) (v w : Tuple (Letter g))
    (same : ∀j∈holes c, (trace q (v j)).x=(trace q (w j)).x ∧ (trace q (v j)).y=(trace q (w j)).y) :
    (trace q (plug c v)).x=(trace q (plug c w)).x ∧
    (trace q (plug c v)).y=(trace q (plug c w)).y ∧
    (trace q (plug c v)).z-(trace q (plug c w)).z=diff q (holes c) v w := by
  induction c with
  | nil => simp [plug,holes,trace,Trace.zero,diff]
  | cons l c ih =>
    cases l with
    | inl t =>
      have ⟨hx,hy,hz⟩ := ih same
      change ((step q t).mul (trace q (plug c v))).x=_ ∧ ((step q t).mul (trace q (plug c v))).y=_ ∧
        ((step q t).mul (trace q (plug c v))).z-((step q t).mul (trace q (plug c w))).z=diff q (holes c) v w
      change _=((step q t).mul (trace q (plug c w))).x ∧ _=((step q t).mul (trace q (plug c w))).y ∧ _
      simp only [Trace.mul,hx,hy,true_and]; omega
    | inr j =>
      change ∀ i∈j::holes c, _ at same
      have ⟨jx,jy⟩ := same j (by simp)
      have ⟨hx,hy,hz⟩ := ih (fun i hi => same i (by simp [hi]))
      change (trace q (v j++plug c v)).x=(trace q (w j++plug c w)).x ∧
        (trace q (v j++plug c v)).y=(trace q (w j++plug c w)).y ∧
        (trace q (v j++plug c v)).z-(trace q (w j++plug c w)).z=
           ((trace q (v j)).z-(trace q (w j)).z)+diff q (holes c) v w
      simp only [trace_append,Trace.mul,jx,jy,hx,hy,true_and]; omega

/-- Integer area in the surface presentation has zero mixed differences. The
exponential bound on genus makes the choice of probe elementary and uniform. -/
theorem four_word (c d : Context (Letter g)) (v w : Tuple (Letter g))
    (pattern : holes c=holes d) (room : 2^(2*(holes c).length)≤g)
    (cv : Null (plug c v)) (cw : Null (plug c w))
    (dv : Null (plug d v)) (dw : Null (plug d w)) :
    area (plug c v)-area (plug c w)=area (plug d v)-area (plug d w) := by
  obtain ⟨q,pos,vanish⟩ := positive_probe (constraints (holes c) v w) (by rwa [constraints_length])
  have same (i : Nat) (hi : i∈holes c) :
      (trace q (v i)).x=(trace q (w i)).x ∧ (trace q (v i)).y=(trace q (w i)).y := by
    have hx := vanish (xChange (v i) (w i)) (List.mem_flatMap.mpr ⟨i,hi,by simp⟩)
    have hy := vanish (yChange (v i) (w i)) (List.mem_flatMap.mpr ⟨i,hi,by simp⟩)
    simp [xChange,yChange] at hx hy
    omega
  have m := (plug_change q c v w same).2.2
  have n := (plug_change q d v w (fun i hi => same i (pattern ▸ hi))).2.2
  rw [←pattern] at n
  have eq := m.trans n.symm
  rw [(null_trace cv q).2.2,(null_trace cw q).2.2,(null_trace dv q).2.2,(null_trace dw q).2.2] at eq
  have eq' : (area (plug c v)-area (plug c w))*(2*energy q g)=
             (area (plug d v)-area (plug d w))*(2*energy q g) := by grind
  exact Int.eq_of_mul_eq_mul_right (by omega) eq'

end WellNestedWordProblem.SurfaceMCFG

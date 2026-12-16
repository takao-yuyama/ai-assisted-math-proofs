import MullerSchuppTreewidth
import OptimalCutScore

/-! A uniform finite-boundary cut across every bi-infinite metric geodesic
in a Cayley graph whose word problem is context-free. -/
namespace MullerSchupp.ShellLineSeparator
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry MullerSchupp.Layers MullerSchupp.Treewidth MullerSchupp.OptimalCutScore
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

private theorem ray (m : Marking ev) (n : Nat) (p : Nat → G)
    (next : ∀ j, Edge ev (p j) (p (j+1))) (level : ∀ j, m.norm.len (p j)=j) :
    ∀ j ≥ n, Reach m n (p n) (p j) := by
  have grow (d : Nat) : Reach m n (p n) (p (n+d)) := by
    induction d with
    | zero => exact .stay _ (Nat.le_of_eq (level n).symm)
    | succ d => exact .step ‹_› (next (n+d)) (by rw [level]; omega)
  intro j hj
  simpa only [Nat.add_sub_of_le hj] using grow (j-n)

private theorem arc_count (xs : List G) (ts : List T) :
    (xs.flatMap fun x => ts.map (fun a => (x,x ⋆ ev a))).length=xs.length*ts.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]; omega

/-- The same numerical bound works for all basepoints and directions. -/
theorem triads_uniform (m : Marking ev) {K : Nat} (triads : Triads m K) :
    ∃ k : Nat, ∀ line : Int → G, (∀ i, Edge ev (line i) (line (i+1))) →
    (∀ i j, dist m.norm (line i) (line j)=(j-i).natAbs) →
    ∃ f : G → Bool, MullerSchupp.CutCard.Finite (Boundary (Edge ev) f) ∧ weight (Edge ev) f ≤ k ∧
      ∃ b : Bool, ∃ n : Nat, ∀ j ≥ n, f (line (j:Int))=b ∧ f (line (-(j:Int)))=(!b) := by
  classical
  let n := 3*K+1
  refine ⟨(ballWords m.letters (n+1)).length*m.letters.length,?_⟩
  intro line next geo
  let center (x : G) := ι(line 0) ⋆ x
  let p (i : Int) := center (line i)
  have norm (i : Int) : m.norm.len (p i)=i.natAbs := by
    simpa [dist,p,center] using geo 0 i
  have translate {x y : G} (edge : Edge ev x y) : Edge ev (center x) (center y) := by
    obtain ⟨a,rfl⟩ := edge; exact ⟨a,(GroupLaw.assoc _ _ _).symm⟩
  have ge (i j : Int) : dist m.norm (p i) (p j)=(j-i).natAbs := by
    simpa only [p,center,dist_translate] using geo i j
  have posPath := ray m n (fun j => p (j:Int)) (fun j => translate (next (j:Int)))
    (fun j => norm (j:Int))
  have negPath := ray m n (fun j => p (-(j:Int))) (fun j => by
    have idx : -((j+1:Nat):Int)+1= -(j:Int) := by omega
    have e := (translate (next (-((j+1:Nat):Int)))).reverse m
    rw [idx] at e; exact e) (fun j => by simpa using norm (-(j:Int)))
  let component (x : G) := Reach m n (p (n:Int)) (center x)
  let f := fun x => decide (component x)
  have off : ¬ Reach m n (p (n:Int)) (p (-(n:Int))) := by
    intro path
    have small := shell_diameter m triads (norm (n:Int)) (by simpa using norm (-(n:Int))) path
    rw [ge] at small; dsimp [n] at small; omega
  have ends (j : Nat) (large : n≤j) : f (line (j:Int))=true ∧ f (line (-(j:Int)))=false := by
    have yes : component (line (j:Int)) := posPath j large
    have no : ¬ component (line (-(j:Int))) := fun reach => off (reach.trans (negPath j large).reverse)
    simp [f,yes,no]
  let xs := finiteBall m (line 0) (n+1)
  let arcs := xs.flatMap fun x => m.letters.map (fun a => (x,x ⋆ ev a))
  have cover (e : G×G) (member : Boundary (Edge ev) f e) : e∈arcs := by
    obtain ⟨x,y⟩ := e
    obtain ⟨edge,diff⟩ := member
    have shifted := translate edge
    have close : m.norm.len (center x)≤n+1 := by
      apply Classical.byContradiction; intro far
      have ds : m.norm.len (center x)≤m.norm.len (center y)+1 := edge_size m (shifted.reverse m)
      have hx : n≤m.norm.len (center x) := by omega
      have hy : n≤m.norm.len (center y) := by omega
      have same : component x ↔ component y :=
        ⟨fun a => .step a shifted hy, fun a => .step a (shifted.reverse m) hx⟩
      exact diff (by change decide (component x)=decide (component y); rw [propext same])
    have inside : x∈xs := contains_ball m (line 0) x (n+1) close
    obtain ⟨a,eq⟩ := edge
    exact List.mem_flatMap.mpr ⟨x,inside,List.mem_map.mpr ⟨a,m.all a,Prod.ext rfl eq.symm⟩⟩
  have size : arcs.length=(ballWords m.letters (n+1)).length*m.letters.length := by
    rw [show arcs.length=xs.length*m.letters.length from arc_count xs m.letters]
    simp [xs,finiteBall]
  exact ⟨f,⟨arcs,cover⟩,size ▸ MullerSchupp.CutCard.within cover,true,n,ends⟩

theorem cfl_uniform (m : Marking ev) (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => MullerSchupp.GrammarDifferences.read ev w=𝟙)) :
    ∃ k : Nat, ∀ line : Int → G, (∀ i, Edge ev (line i) (line (i+1))) →
    (∀ i j, dist m.norm (line i) (line j)=(j-i).natAbs) →
    ∃ f : G → Bool, MullerSchupp.CutCard.Finite (Boundary (Edge ev) f) ∧ weight (Edge ev) f ≤ k ∧
      ∃ b : Bool, ∃ n : Nat, ∀ j ≥ n, f (line (j:Int))=b ∧ f (line (-(j:Int)))=(!b) := by
  obtain ⟨K,triads⟩ := cfl_triads m cfl
  exact triads_uniform m triads

end MullerSchupp.ShellLineSeparator


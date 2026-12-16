import WNGeometryQuasiTree
import WNGeometryRelativeBall
import CenterGeodesic
import MullerSchuppLayers
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! The actual word metric of an electric Cayley graph, with loops
discarded and parallel edges identified only for metric purposes.
The forbidden-tag detour metric is defined separately in RelativeBall. -/
namespace WellNestedWordProblem.Geometry.Electric
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Layers (Edge)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Layers
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

def EdgeTag (ev : T→G) (A : Axes G J I) (x y : G) :=
  Edge ev x y ∨ ∃ j h, Peripheral A j h ∧ y=x⋆h

def graph (m : Marking ev) (P : Presentation A) : SimpleGraph G where
  Adj x y := x≠y ∧ EdgeTag ev A x y
  symm := by
    constructor
    rintro x y ⟨ne,ord|⟨j,h,hh,rfl⟩⟩
    · exact ⟨ne.symm,Or.inl (ord.reverse m)⟩
    · exact ⟨ne.symm,Or.inr ⟨j,ι h,(P.subgroup j).inverse hh,by simp [GroupLaw.assoc]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem raw_reaches (m : Marking ev) (P : Presentation A) {x y : G} (h : EdgeTag ev A x y) :
    (graph m P).Reachable x y := by
  by_cases eq : x=y
  · subst y; exact .refl _
  · exact SimpleGraph.Adj.reachable (show (graph m P).Adj x y from ⟨eq,h⟩)

theorem connected (m : Marking ev) (P : Presentation A) : (graph m P).Connected := by
  let _ : Nonempty G := ⟨𝟙⟩
  constructor
  intro x y
  have walk (x : G) (w : List T) : (graph m P).Reachable x (x⋆read ev w) := by
    induction w generalizing x with
    | nil => simp
    | cons t w ih =>
      have e := raw_reaches m P (x:=x) (y:=x⋆ev t) (Or.inl ⟨t,rfl⟩)
      simpa [MullerSchupp.GrammarDifferences.read,GroupLaw.assoc] using e.trans (ih (x⋆ev t))
  obtain ⟨w,hy⟩ := m.generates (ι x⋆y)
  simpa [hy] using walk x w

noncomputable def metric (m : Marking ev) (P : Presentation A) : Distance G where
  d := (graph m P).dist
  refl _ := SimpleGraph.dist_self
  symm _ _ := SimpleGraph.dist_comm
  triangle _ _ _ := (connected m P).dist_triangle

theorem tagged_edge_length (m : Marking ev) (P : Presentation A) {x y : G} (h : EdgeTag ev A x y) :
    (metric m P).d x y≤1 := by
  change (graph m P).dist x y≤1
  by_cases eq : x=y
  · simp [eq]
  · exact Nat.le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr (show (graph m P).Adj x y from ⟨eq,h⟩))

/-- The Graph interface is instantiated even if each peripheral coset
contains infinitely many distinct group vertices. -/
theorem geodesic_graph (m : Marking ev) (P : Presentation A) : Graph (graph m P).Adj (metric m P) := by
  refine ⟨fun _ _ e => (graph m P).adj_comm _ _ |>.mp e,fun _ _ e => tagged_edge_length m P e.2,?_⟩
  intro x y
  let X := graph m P
  obtain ⟨p,hp⟩ := (connected m P).exists_walk_length_eq_dist x y
  refine ⟨⟨p.getVert,p.getVert_zero,?_,?_,?_⟩⟩
  · change p.getVert (X.dist x y)=y
    rw [←hp]; exact p.getVert_length
  · intro i hi; exact p.adj_getVert_succ (by simpa only [hp,metric] using hi)
  · intro i j ij jn
    change j≤X.dist x y at jn
    have len : j≤p.length := by rw [hp]; exact jn
    have low := SimpleGraph.dist_le (p.take i)
    have high := SimpleGraph.dist_le (p.drop j)
    have mid := SimpleGraph.dist_le ((p.drop i).take (j-i))
    rw [p.take_length] at low
    rw [p.drop_length] at high
    rw [SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_getVert,Nat.add_sub_of_le ij] at mid
    have a := (connected m P).dist_triangle (u:=x) (v:=p.getVert i) (w:=p.getVert j)
    have b := (connected m P).dist_triangle (u:=x) (v:=p.getVert j) (w:=y)
    change (graph m P).dist (p.getVert i) (p.getVert j)=j-i
    change j≤(graph m P).dist x y at jn
    omega

theorem ordinary_walk (m : Marking ev) (P : Presentation A) (base : G) (w : List T)
    (x : G) (C : Nat) (room : (metric m P).d x base + w.length ≤ C) :
    WalkIn (Edge ev) (fun y => (metric m P).d x y≤C) base (base⋆read ev w) := by
  induction w generalizing base with
  | nil => simpa using (WalkIn.nil (by simpa using room) :
      WalkIn (Edge ev) (fun y => (metric m P).d x y≤C) base base)
  | cons t w ih =>
    have e : Edge ev base (base⋆ev t) := ⟨t,rfl⟩
    have dist := tagged_edge_length m P (Or.inl e)
    have tr := (metric m P).triangle x base (base⋆ev t)
    simp only [List.length_cons] at room
    have first : WalkIn (Edge ev) (fun y => (metric m P).d x y≤C) base (base⋆ev t) :=
      .snoc (.nil (by omega)) e (by omega)
    simpa [MullerSchupp.GrammarDifferences.read,GroupLaw.assoc] using first.trans (ih (base⋆ev t) (by omega))

/-- Choose one ordinary spelling of each of the finitely many cyclic
generators, their inverses and all residue representatives. -/
theorem edge_expansion (m : Marking ev) (P : Presentation A)
    (gen_mem : ∀ j, Peripheral A j (A.gen (A.base j))) :
    ∃ C, EdgeExpansion (Edge ev) (graph m P).Adj (metric m P) C := by
  classical
  let alphabet := P.tags.flatMap (fun j => [A.gen (A.base j),ι (A.gen (A.base j))] ++ P.reps j)
  let budget := (alphabet.map m.norm.len).sum
  let C := 1+budget
  have small {c : G} (hc : c∈alphabet) : m.norm.len c≤budget := by
    have mem : m.norm.len c∈alphabet.map m.norm.len := List.mem_map.mpr ⟨c,hc,rfl⟩
    have inside (l : List Nat) (v : Nat) (h : v∈l) : v≤l.sum := by
      induction l with
      | nil => simp at h
      | cons z l ih =>
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · simp only [List.sum_cons]; have := ih h; omega
    exact inside _ _ mem
  refine ⟨C,?_⟩
  intro x y step
  have path : WalkIn (Edge ev) (fun z => (metric m P).d x z≤C) x y := by
    rcases step.2 with ord|⟨j,h,hh,rfl⟩
    · exact .snoc (.nil (by rw [(metric m P).refl]; omega)) ord
        (Nat.le_trans (tagged_edge_length m P (Or.inl ord)) (by dsimp [C]; omega))
    · obtain ⟨flip,r,hr,n,eq⟩ := P.spell j h hh
      let a := A.gen (A.base j)
      let power (n : Nat) := MullerSchupp.CyclicWeightCoordinates.zpow a (sign flip n)
      let t := if flip then ι a else a
      have tmem : Peripheral A j t := by cases flip <;> simp [t,gen_mem,a,(P.subgroup j).inverse]
      have power0 : power 0=𝟙 := by cases flip <;> rfl
      have powerS (k : Nat) : power (k+1)=power k⋆t := by
        cases flip with
        | false => exact MullerSchupp.CyclicWeightCoordinates.zpow_up a (k:Int)
        | true =>
          have e : -((k+1:Nat):Int) = -(k:Int)-1 := by omega
          change MullerSchupp.CyclicWeightCoordinates.zpow a (-((k+1:Nat):Int)) = MullerSchupp.CyclicWeightCoordinates.zpow a (-(k:Int)) ⋆ ι a
          rw [e]; exact MullerSchupp.CyclicWeightCoordinates.zpow_down a (-(k:Int))
      have pMem (k : Nat) : Peripheral A j (power k) := by
        induction k with
        | zero => rw [power0]; exact (P.subgroup j).unit
        | succ k ih => rw [powerS]; exact (P.subgroup j).mult ih tmem
      have chunk (k : Nat) {c : G} (hc : c∈alphabet) :
          WalkIn (Edge ev) (fun z => (metric m P).d x z≤C) (x⋆power k) ((x⋆power k)⋆c) := by
        obtain ⟨w,wc,size⟩ := m.shortest c
        have start := tagged_edge_length m P (x:=x) (y:=x⋆power k) (Or.inr ⟨j,power k,pMem k,rfl⟩)
        have room : (metric m P).d x (x⋆power k) + w.length≤C := by
          have b := small hc
          dsimp [C]; omega
        simpa [wc] using ordinary_walk m P (x⋆power k) w x C room
      have tc : t∈alphabet := List.mem_flatMap.mpr ⟨j,P.allTags j,List.mem_append_left _ (by
        cases flip <;> simp [t,a])⟩
      have rc : r∈alphabet := List.mem_flatMap.mpr ⟨j,P.allTags j,List.mem_append_right _ hr⟩
      have repeated (k : Nat) : WalkIn (Edge ev) (fun z => (metric m P).d x z≤C) x (x⋆power k) := by
        induction k with
        | zero => simpa [power0] using (WalkIn.nil (by rw [(metric m P).refl]; omega) :
            WalkIn (Edge ev) (fun z => (metric m P).d x z≤C) x x)
        | succ k ih => simpa [powerS,GroupLaw.assoc] using ih.trans (chunk k tc)
      have eh : h=power n⋆r := eq
      simpa only [eh,GroupLaw.assoc] using (repeated n).trans (chunk n rc)
  cases path with
  | nil _ => exact False.elim (step.1 rfl)
  | snoc p e _ => exact ⟨_,p,e⟩

#print axioms geodesic_graph
#print axioms edge_expansion
end WellNestedWordProblem.Geometry.Electric

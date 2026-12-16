import SurfaceMCFGFamilies
import SurfaceMCFGPerimeter
import SurfaceMCFGDuality

/-! Finite vertex sets and their incident and internal edges. A port is one
end of an (unoriented) edge. The incidence identities also allow loops. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cells (sumZ sumZ_const sumZ_eq sumZ_append sumZ_flatMap sumZ_map unique unique_nodup mem_unique mark)
open WellNestedWordProblem.SurfaceMCFG.Cayley

structure Mesh (V E : Type) where
  atEnd : E→Bool→V
  ports : V→List (E×Bool)
  member : ∀v e b,(e,b)∈ports v ↔ v=atEnd e b
  nodup : ∀v,(ports v).Nodup
  degree : Nat
  length : ∀v,(ports v).length=degree

namespace Mesh
variable (P : Mesh V E)

def Touch (k : List V) (e : E) := P.atEnd e true∈k ∨ P.atEnd e false∈k
def Internal (k : List V) (e : E) := P.atEnd e true∈k ∧ P.atEnd e false∈k

noncomputable def star (k : List V) : List E := unique (k.flatMap fun v => (P.ports v).map Prod.fst)
noncomputable def inside (k : List V) : List E := open Classical in
  (P.star k).filter (fun e => decide (P.Internal k e))
noncomputable def border (k : List V) : List E := open Classical in
  (P.star k).filter (fun e => decide (¬P.Internal k e))

theorem mem_star (k : List V) (e : E) : e∈P.star k ↔ P.Touch k e := by
  rw [star,mem_unique]
  constructor
  · intro h; obtain ⟨v,hv,z⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp z
    rw [(P.member v a b).mp m] at hv
    cases b with | false => exact Or.inr hv | true => exact Or.inl hv
  · intro h
    have one (b : Bool) (hv : P.atEnd e b∈k) : e∈k.flatMap (fun v => (P.ports v).map Prod.fst) := List.mem_flatMap.mpr ⟨_,hv,
      List.mem_map.mpr ⟨(e,b),(P.member _ _ _).mpr rfl,rfl⟩⟩
    exact h.elim (one true) (one false)

theorem mem_inside (k : List V) (e : E) : e∈P.inside k ↔ P.Internal k e := by
  classical
  simp only [inside,List.mem_filter,decide_eq_true_eq,mem_star]
  exact ⟨And.right,fun h => ⟨Or.inl h.1,h⟩⟩

theorem mem_border (k : List V) (e : E) : e∈P.border k ↔ P.Touch k e ∧ ¬P.Internal k e := by
  classical
  simp [border,mem_star]

theorem star_nodup (k : List V) : (P.star k).Nodup := unique_nodup _
theorem inside_nodup (k : List V) : (P.inside k).Nodup := List.Pairwise.filter _ (P.star_nodup k)
theorem border_nodup (k : List V) : (P.border k).Nodup := List.Pairwise.filter _ (P.star_nodup k)

def darts (es : List E) : List (E×Bool) := es.flatMap (fun e => [(e,true),(e,false)])
theorem mem_darts (es : List E) (a : E×Bool) : a∈darts es ↔ a.1∈es := by
  obtain ⟨e,b⟩ := a
  cases b <;> simp [darts]
theorem darts_nodup (es : List E) (nd : es.Nodup) : (darts es).Nodup := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    change ((e,true)::(e,false)::darts es).Nodup
    simp [mem_darts,outside,ih tail]

theorem ports_nodup (k : List V) (nd : k.Nodup) : (k.flatMap P.ports).Nodup := by
  induction k with
  | nil => exact .nil
  | cons v k ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨P.nodup _,ih tail,?_⟩
    rintro ⟨e,b⟩ h y hy rfl
    obtain ⟨w,hw,member⟩ := List.mem_flatMap.mp hy
    exact fresh (((P.member v e b).mp h).trans ((P.member w e b).mp member).symm ▸ hw)

theorem mem_ports (k : List V) (a : E×Bool) : a∈k.flatMap P.ports ↔ P.atEnd a.1 a.2∈k := by
  obtain ⟨e,b⟩ := a
  constructor
  · intro h; obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp h; exact (P.member _ _ _).mp mem ▸ hv
  · intro h; exact List.mem_flatMap.mpr ⟨_,h,(P.member _ _ _).mpr rfl⟩

theorem ports_length (k : List V) : (k.flatMap P.ports).length=P.degree*k.length := by
  induction k with | nil => simp | cons v k ih => simp [ih,P.length,Nat.mul_succ,Nat.add_comm]

open Classical in
noncomputable def markedDarts (P : Mesh V E) (k : List V) (es : List E) :=
  (darts es).filter (fun a => decide (P.atEnd a.1 a.2∈k))

theorem marked_full (k : List V) (nd : k.Nodup) (es : List E) (en : es.Nodup)
    (all : ∀e,P.Touch k e→e∈es) : (markedDarts P k es).length=P.degree*k.length := by
  classical
  have perm : (markedDarts P k es).Perm (k.flatMap P.ports) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (darts_nodup es en)) (P.ports_nodup k nd)).mpr
    intro a; rw [P.mem_ports]; simp only [List.mem_filter,mem_darts,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨all a.1 ?_,h⟩⟩
    obtain ⟨e,b⟩ := a; cases b with | false => exact Or.inr h | true => exact Or.inl h
  exact perm.length_eq.trans (P.ports_length k)

open Classical in
theorem marked_split (k : List V) (es : List E) :
    (markedDarts P k es).length=
      (es.filter (fun e => decide (P.Touch k e))).length+
      (es.filter (fun e => decide (P.Internal k e))).length := by
  classical
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases a : P.atEnd e true∈k <;> by_cases b : P.atEnd e false∈k <;>
      simp [markedDarts,darts,Touch,Internal,a,b] at ih ⊢ <;> omega

open Classical in
theorem edge_sizes (k : List V) (nd : k.Nodup) :
    P.degree*k.length=(P.star k).length+(P.inside k).length ∧
    (P.star k).length=(P.inside k).length+(P.border k).length := by
  classical
  have full := P.marked_full k nd _ (P.star_nodup k) (fun e => (P.mem_star k e).mpr)
  rw [P.marked_split,List.filter_eq_self.mpr (fun e h => decide_eq_true ((P.mem_star _ _).mp h))] at full
  refine ⟨full.symm,?_⟩
  have part (es : List E) : es.length=(es.filter (fun e => decide (P.Internal k e))).length+
      (es.filter (fun e => decide (¬P.Internal k e))).length := by
    induction es with
    | nil => rfl
    | cons a es ih => by_cases e : P.Internal k a <;> simp [e] at ih ⊢ <;> omega
  exact part _

end Mesh

def primal (g : Nat) : Mesh (Vertex g) (Edge g) where
  atEnd e b := arcStart (e,b)
  ports v := (relator g).map (pointArc v)
  member v e b := by
    constructor
    · intro h; obtain ⟨s,_,eq⟩ := List.mem_map.mp h
      exact (arc_start v s).symm.trans (congrArg arcStart eq)
    · intro eq; exact List.mem_map.mpr ⟨_,Cells.rel_full _,point_back v (e,b) eq.symm⟩
  nodup v := Families.nodup_map_on _ (Cells.prefix_nodup ..) _ (fun x _ y _ eq =>
    (arc_letter v x).symm.trans ((congrArg arcLetter eq).trans (arc_letter v y)))
  degree := (relator g).length
  length _ := List.length_map _

noncomputable def dual (g : Nat) : Mesh (Vertex g) (Edge g) where
  atEnd := Cells.coface
  ports f := walk f (relator g)
  member := Cells.oriented_incidence
  nodup := Cells.arcs_nodup
  degree := (relator g).length
  length := fun f => walk_length _ f 

theorem degree (g : Nat) : (relator g).length=4*g := by
  have pref (n : Nat) (le : n≤g) : (relPrefix g n le).length=4*n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [relPrefix,handle,ih (by omega),Nat.mul_succ]
  exact pref g (Nat.le_refl _)

end WellNestedWordProblem.SurfaceMCFG.Patches

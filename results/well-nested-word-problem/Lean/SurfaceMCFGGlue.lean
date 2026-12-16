import SurfaceMCFGComponents
import SurfaceMCFGPrimal

/-! Copies of a connected finite dual set can be shifted into disjoint
successive slabs and joined along a dual edge. The first abelian coordinate
strictly increases across a distinguished dual edge. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Cells (coface)
open MullerSchupp.GroupComparisons (GroupLaw)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
open MullerSchupp.PathGrowth
attribute [local simp] inv_product inv_invol inv_left inv_left'

namespace Mesh

theorem connected_join {P : Mesh V E} {a b : List V} (ca : P.Connected a) (cb : P.Connected b) (e : E)
    (ea : P.atEnd e true∈a) (eb : P.atEnd e false∈b) : P.Connected (a++b) := by
  let A := P.atEnd e true
  let B := P.atEnd e false
  have left (x : V) (hx : x∈a) : P.Reach (P.Internal (a++b)) A x :=
    (ca _ ea _ hx).mono (fun _ h => ⟨List.mem_append_left _ h.1,List.mem_append_left _ h.2⟩)
  have right (x : V) (hx : x∈b) : P.Reach (P.Internal (a++b)) B x :=
    (cb _ eb _ hx).mono (fun _ h => ⟨List.mem_append_right _ h.1,List.mem_append_right _ h.2⟩)
  have one : P.Reach (P.Internal (a++b)) A B := .edge e ⟨List.mem_append_left _ ea,List.mem_append_right _ eb⟩
  have all (v : V) (z : v∈a++b) : P.Reach (P.Internal (a++b)) A v :=
    (List.mem_append.mp z).elim (left v) (fun h => .trans one (right v h))
  exact fun v hv w hw => .trans (.symm (all v hv)) (all w hw)

end Mesh
def shifted (t : Vertex g) (k : List (Vertex g)) := k.map (fun x => t ⋆ x)
def shiftEdge (t : Vertex g) (e : Edge g) : Edge g := (t ⋆ e.1,e.2)

theorem mem_shifted (t : Vertex g) (k : List (Vertex g)) (x : Vertex g) : t ⋆ x∈shifted t k ↔ x∈k := by
  constructor
  · intro h; obtain ⟨v,hv,e⟩ := List.mem_map.mp h
    have eq : v=x := by simpa using congrArg (fun z => ι t ⋆ z) e
    exact eq ▸ hv
  · intro h; exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem shifted_nd (t : Vertex g) (k : List (Vertex g)) (nd : k.Nodup) : (shifted t k).Nodup :=
  Families.nodup_map_on k nd _ (fun x _ y _ eq => by simpa using congrArg (fun z => ι t ⋆ z) eq)

theorem shifted_faces (t : Vertex g) (e : Edge g) (b : Bool) :
    coface (shiftEdge t e) b=t ⋆ coface e b := by simp [coface,shiftEdge,follow_mul,GroupLaw.assoc]

theorem shifted_touch (t : Vertex g) (d : List (Vertex g)) (e : Edge g) :
    (dual g).Touch (shifted t d) (shiftEdge t e) ↔ (dual g).Touch d e := by
  change (_∈shifted t d ∨ _∈shifted t d) ↔ _
  simp only [show (dual g).atEnd=coface from rfl,shifted_faces,mem_shifted]
  rfl

theorem shifted_inner (t : Vertex g) (d : List (Vertex g)) (e : Edge g) :
    (dual g).Internal (shifted t d) (shiftEdge t e) ↔ (dual g).Internal d e := by
  change (_∈shifted t d ∧ _∈shifted t d) ↔ _
  simp only [show (dual g).atEnd=coface from rfl,shifted_faces,mem_shifted]
  rfl

theorem shifted_conn {d : List (Vertex g)} (c : (dual g).Connected d) (t : Vertex g) : (dual g).Connected (shifted t d) := by
  have lift {a b : Vertex g} (r : (dual g).Reach ((dual g).Internal d) a b) :
      (dual g).Reach ((dual g).Internal (shifted t d)) (t ⋆ a) (t ⋆ b) := by
    induction r with
    | refl => exact .refl _
    | edge e he =>
      have q := Mesh.Reach.edge (P := dual g) (shiftEdge t e) ((shifted_inner t d e).mpr he)
      change (dual g).Reach _ (coface _ true) (coface _ false) at q
      rwa [shifted_faces,shifted_faces] at q
    | symm _ ih => exact .symm ih
    | trans _ _ a b => exact .trans a b
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact lift (c a ha b hb)

theorem shift_inverse (t : Vertex g) (e : Edge g) : shiftEdge (ι t) (shiftEdge t e)=e := by
  obtain ⟨v,i⟩ := e; simp [shiftEdge]

theorem shifted_border (t : Vertex g) (d : List (Vertex g)) :
    ((dual g).border (shifted t d)).length=((dual g).border d).length := by
  let l := (dual g).border d
  have nd : (l.map (shiftEdge t)).Nodup := Families.nodup_map_on l ((dual g).border_nodup _) _ (fun a _ b _ eq =>
    (shift_inverse t a).symm.trans ((congrArg (shiftEdge (ι t)) eq).trans (shift_inverse t b)))
  have move (e) : shiftEdge t e∈(dual g).border (shifted t d) ↔ e∈l := by
    rw [(dual g).mem_border,(dual g).mem_border,shifted_touch,shifted_inner]
  have p : (l.map (shiftEdge t)).Perm ((dual g).border (shifted t d)) := by
    apply (List.perm_ext_iff_of_nodup nd ((dual g).border_nodup _)).mpr
    intro e
    constructor
    · intro h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact (move _).mpr hx
    · intro h
      have eq : shiftEdge t (shiftEdge (ι t) e)=e := by simpa using shift_inverse (ι t) e
      exact List.mem_map.mpr ⟨_,(move _).mp (by rwa [eq]),eq⟩
  simpa [l] using p.length_eq.symm

theorem x_mul (x y : Vertex g) : X (x ⋆ y)=X x+X y := by
  induction y using Quotient.inductionOn with | _ w => exact (follow_mul x w) ▸ x_follow x w

@[simp] theorem x_one (g : Nat) : X (𝟙 : Vertex g)=0 := rfl
@[simp] theorem x_inv (a : Vertex g) : X (ι a)= -X a := by
  have h := x_mul (ι a) a; rw [GroupLaw.inv_mul,x_one] at h; omega
@[simp] theorem x_conj (a b : Vertex g) : X (conj a b)=X b := by simp [conj,x_mul]; omega
@[simp] theorem x_comm_eq_zero (a b : Vertex g) : X (comm a b)=0 := by simp [comm,x_mul]; omega

theorem positive_edge (x : Vertex g) (pos : 0<g) : ∃e : Edge g,coface e true=x ∧ X (coface e false)=X x+1 := by
  let i : Fin g := ⟨0,pos⟩
  let e := edgeAt x (.inr i)
  refine ⟨e,edgeAt_plus ..,?_⟩
  have a : X (standard (.inl i))=1 := by rfl
  rw [dual_edge,show coface e true=x from edgeAt_plus ..,x_mul]
  change X x+X (ι(conj (preceding i) (dualB (standard (.inl i)) (standard (.inr i)))))=_
  simp [dualB,x_mul,a]

theorem maximal {s : List V} (f : V→Int) {v : V} (hv : v∈s) : ∃w∈s,∀x∈s,f x≤f w := by
  induction s generalizing v with
  | nil => cases hv
  | cons a s ih =>
    by_cases h : ∃x,x∈s
    · obtain ⟨x,hx⟩ := h; obtain ⟨w,hw,best⟩ := ih hx
      by_cases aw : f a≤f w
      · exact ⟨w,List.mem_cons_of_mem _ hw,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ aw) (best y)⟩
      · exact ⟨a,List.mem_cons_self,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ Int.le_refl _) (fun hy => Int.le_trans (best y hy) (by omega))⟩
    · exact ⟨a,List.mem_cons_self,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ Int.le_refl _) (fun hy => False.elim (h ⟨y,hy⟩))⟩

theorem gluing (pos : 0<g) {a b : List (Vertex g)} (an : a.Nodup) (bn : b.Nodup)
    (ca : (dual g).Connected a) (cb : (dual g).Connected b) {p q : Vertex g} (ap : p∈a) (bq : q∈b) :
    ∃s : List (Vertex g),s.Nodup ∧ p∈s ∧ (dual g).Connected s ∧ s.length=a.length+b.length ∧
      ((dual g).border s).length≤((dual g).border a).length+((dual g).border b).length := by
  obtain ⟨x,hx,mx⟩ := maximal X ap
  obtain ⟨y,hy,mn⟩ := maximal (fun v => -X v) bq
  obtain ⟨e,atx,ex⟩ := positive_edge x pos
  let t := coface e false ⋆ ι y
  have step : t ⋆ y=coface e false := by simp [t,GroupLaw.assoc]
  have bnd (z : Vertex g) (hz : z∈b) : X x<X (t ⋆ z) := by
    have val := mn z hz
    simp only [t,x_mul,x_inv,ex]; omega
  have nd : (a++shifted t b).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨an,shifted_nd t b bn,?_⟩
    intro v hv z hz eq; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    have top := mx v hv; have lo := bnd w hw; rw [←eq] at lo; omega
  refine ⟨a++shifted t b,nd,List.mem_append_left _ ap,Mesh.connected_join ca (shifted_conn cb t) e
    (show coface e true∈a from atx.symm ▸ hx) (List.mem_map.mpr ⟨y,hy,step⟩),by simp [shifted],?_⟩
  simpa only [shifted_border] using (dual g).border_union a (shifted t b)

theorem repeat_connected (pos : 0<g) (k : List (Vertex g)) (kn : k.Nodup) (conn : (dual g).Connected k)
    (o : Vertex g) (ho : o∈k) (n : Nat) : ∃s : List (Vertex g),s.Nodup ∧ o∈s ∧ (dual g).Connected s ∧
      s.length=(n+1)*k.length ∧ ((dual g).border s).length≤(n+1)*((dual g).border k).length := by
  induction n with
  | zero => exact ⟨k,kn,ho,conn,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨s,sn,hs,con,sz,edge⟩ := ih
    obtain ⟨q,qn,ht,cq,le,per⟩ := gluing pos sn kn con conn hs ho
    exact ⟨q,qn,ht,cq,by rw [le,sz]; exact (Nat.succ_mul (n+1) k.length).symm,by rw [Nat.succ_mul]; omega⟩

end WellNestedWordProblem.SurfaceMCFG.Patches

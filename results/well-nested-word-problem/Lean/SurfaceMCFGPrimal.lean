import SurfaceMCFGPatches

namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Cells (sumZ sumZ_eq mark perimeter boundary)
open WellNestedWordProblem.SurfaceMCFG.Binary (Point)

def Upper (P : Mesh V E) (r : Point) : Prop := ∀k : List V,k.Nodup→
  (k.length:Int)*(r.len:Int)≤r.cost*((P.border k).length:Int)

theorem perimeter_card (d : List (Vertex g)) (es : List (Edge g)) (en : es.Nodup)
    (cover : Cells.Covers d es) : perimeter d es=((dual g).border d).length := by
  classical
  let pred := fun e : Edge g => (dual g).Touch d e ∧ ¬(dual g).Internal d e
  have each (e : Edge g) (_ : e∈es) : ((boundary d e).natAbs:Int)=(if pred e then 1 else 0) := by
    by_cases a : Cells.coface e true∈d <;> by_cases b : Cells.coface e false∈d <;>
      simp [boundary,mark,pred,Mesh.Touch,Mesh.Internal,dual,a,b]
  have ls : (es.filter (fun e => decide (pred e))).Perm ((dual g).border d) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ en) ((dual g).border_nodup d)).mpr
    intro e
    rw [(dual g).mem_border,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun pair => ⟨?_,pair⟩⟩
    have touches (b : Bool) (h : Cells.coface e b∈d) : e∈es :=
      cover _ h (e,b) ((Cells.oriented_incidence _ _ _).mpr rfl)
    exact pair.1.elim (touches true) (touches false)
  rw [perimeter,sumZ_eq _ each,←ls.length_eq,Cells.sumZ_filter]
  simp

theorem dual_upper (g : Nat) (r : Point) : Upper (dual g) r ↔ Cells.FaceUpper g r := by
  constructor
  · intro upper d nd es en cover
    rw [perimeter_card d es en cover]; exact upper d nd
  · intro face d nd
    let es := Cells.edgeList d
    have en : es.Nodup := Cells.unique_nodup _
    simpa only [perimeter_card _ es en (Cells.edges_cover d)] using face d nd es en (Cells.edges_cover d)

def trans (d : List (Vertex g)) := d.map (polarity g).map

theorem mem_trans (d : List (Vertex g)) (x : Vertex g) :
    (polarity g).map x∈trans d ↔ x∈d := by
  constructor
  · intro h; obtain ⟨y,hy,e⟩ := List.mem_map.mp h; exact (polarity_invol y ▸ polarity_invol x ▸ congrArg (polarity g).map e) ▸ hy
  · intro h; exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem trans_twice (d : List (Vertex g)) : trans (trans d)=d := by
  induction d with
  | nil => rfl
  | cons a d ih => change (polarity g).map ((polarity g).map a)::trans (trans d)=a::d; rw [polarity_invol,ih]

theorem trans_nodup (d : List (Vertex g)) (nd : d.Nodup) : (trans d).Nodup :=
  Families.nodup_map_on d nd _ (fun x _ y _ eq => (polarity_invol x).symm.trans ((congrArg _ eq).trans (polarity_invol y)))

theorem touch_dual (d : List (Vertex g)) (e : Edge g) :
    (primal g).Touch (trans d) (primalEdge e) ↔ (dual g).Touch d e := by
  change ((polarity g).map (Cells.coface e (preserve e.2))∈trans d ∨
      advance (primalEdge e).1 (generator e.2 true)∈trans d) ↔ _
  rw [primal_ends,mem_trans,mem_trans]
  cases preserve e.2 <;> simp [Mesh.Touch,dual,Or.comm]

theorem inner_dual (d : List (Vertex g)) (e : Edge g) :
    (primal g).Internal (trans d) (primalEdge e) ↔ (dual g).Internal d e := by
  change ((polarity g).map (Cells.coface e (preserve e.2))∈trans d ∧
      advance (primalEdge e).1 (generator e.2 true)∈trans d) ↔ _
  rw [primal_ends,mem_trans,mem_trans]
  cases preserve e.2 <;> simp [Mesh.Internal,dual,And.comm]

theorem border_trans (d : List (Vertex g)) : ((primal g).border (trans d)).length=((dual g).border d).length := by
  let s := (dual g).border d
  have nd : (s.map primalEdge).Nodup := Families.nodup_map_on s ((dual g).border_nodup d) _
    (fun x _ y _ e => (dual_primal x).symm.trans ((congrArg dualEdge e).trans (dual_primal y)))
  have hit (e : Edge g) : primalEdge e∈(primal g).border (trans d) ↔ e∈s := by
    rw [(primal g).mem_border,(dual g).mem_border,touch_dual,inner_dual]
  have perm : (s.map primalEdge).Perm ((primal g).border (trans d)) := by
    apply (List.perm_ext_iff_of_nodup nd ((primal g).border_nodup _)).mpr
    intro e
    constructor
    · intro h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact (hit x).mpr hx
    · intro h; exact List.mem_map.mpr ⟨dualEdge e,(hit _).mp (by rwa [primal_dual]),primal_dual e⟩
  simpa [s] using perm.length_eq.symm

theorem primal_upper (g : Nat) (r : Point) : Upper (primal g) r ↔ Cells.FaceUpper g r := by
  rw [←dual_upper]
  constructor
  · intro upper d nd
    have h := upper (trans d) (trans_nodup d nd)
    rw [border_trans] at h; simpa [trans] using h
  · intro upper k nd
    have h := upper (trans k) (trans_nodup k nd)
    rw [←border_trans,trans_twice] at h
    simpa [trans] using h

end WellNestedWordProblem.SurfaceMCFG.Patches

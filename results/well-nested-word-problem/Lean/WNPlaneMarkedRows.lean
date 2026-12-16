import WNPlaneMarkedCuts
import WNTwoRowCircularOrder
import WNBranchCircleEquation

/-! Cutting the fixed array twice gives two coordinate words. For a
fixed exterior, their red slots have the genuine cyclic order, and their
product is the group value of the complete circular derivation. -/
namespace WNPlane.MarkedTemplate
open WellNestedMCFG Contexts WellNestedWordProblem.OrderedBranch Circular TwoRows
open WellNestedWordProblem.OrderedBranch.Pumping (Witness)
variable {G T N:Type} [Group G]

def cycle (rs:Tuple (T⊕ℕ)) (idx:List ℕ) : List (Atom T) :=
  idx.flatMap (fun i => (rs.getD i []).map Sum.inl++[Sum.inr i])

theorem cycle_end (rs:Tuple (T⊕ℕ)) : ∀idx:List ℕ,idx≠[]→∃z:ℕ,cycle rs idx=skeleton rs idx++[Sum.inr z]
  | [],h => (h rfl).elim
  | [i],_ => ⟨i,by simp [cycle,skeleton]⟩
  | i::j::l,_ => by
    obtain ⟨z,tail⟩ := cycle_end rs (j::l) (by simp)
    refine ⟨z,?_⟩
    change ((rs.getD i []).map Sum.inl++[Sum.inr i])++cycle rs (j::l)=_
    rw [tail,skeleton]; simp only [List.append_assoc,List.cons_append,List.nil_append]

def fixBlue (b:Tuple T) : Atom T→List (T⊕ℕ)
  | .inl t => [t]
  | .inr i => (b.getD i []).map Sum.inl

def two (b:Tuple T) (u v:List (Atom T)) : TwoRows.Rows T := ⟨u.flatMap (fixBlue b),v.flatMap (fixBlue b)⟩

theorem fixed_read (b r:Tuple T) (w:List (Atom T)) :
    (w.flatMap (fixBlue b)).flatMap (block (fun t => [t]) r)=w.flatMap (readAt r b) := by
  rw [List.flatMap_assoc]; apply List.flatMap_congr
  intro s _
  cases s with
  | inl t => exact List.append_nil _
  | inr i => change ((b.getD i []).map Sum.inl).flatMap (block _ r)=_; simp [List.flatMap_map,block,readAt]

theorem fixed_order {Γ:Grammar T N} {n:N} (I:Witness Γ n n) (b:Tuple T) (u v:List (Atom T))
    (rot:List.IsRotated (u++v) (cycle I.terms (List.range (Γ.arity n)))) : (two b u v).Ordered (Γ.arity n) := by
  let f := fun s => ((fixBlue b s).filterMap Sum.getRight?)
  have combine (w:List (Atom T)) : (w.flatMap (fixBlue b)).filterMap Sum.getRight?=w.flatMap f := by
    induction w with | nil => rfl | cons t w ih => simp only [List.flatMap_cons,List.filterMap_append,ih,f]
  change List.IsRotated ((u.flatMap _++v.flatMap _).filterMap _) _
  rw [←List.flatMap_append,combine]
  have one (l:List (T⊕ℕ)) : (l.map Sum.inl).flatMap f=l.filterMap Sum.getRight? := by
    induction l with | nil => rfl | cons s l ih => cases s with | inl t => exact ih | inr i => exact congrArg (i::·) ih
  have blue (i:ℕ) : f (.inr i)=[] := by
    change ((b.getD i []).map Sum.inl).filterMap Sum.getRight?=[]
    simp [List.filterMap_map,Function.comp_def,Sum.getRight?,List.filterMap_none]
  have eq (l:List ℕ) : (cycle I.terms l).flatMap f=(l.flatMap (fun i => I.terms.getD i [])).filterMap Sum.getRight? := by
    induction l with | nil => rfl | cons i l ih =>
      change (((I.terms.getD i []).map Sum.inl++[Sum.inr i])++cycle I.terms l).flatMap f=_
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,blue,List.append_nil,one,ih,List.filterMap_append]
  have go := TwoRows.rotate_flatMap rot f
  have gather : (List.range (Γ.arity n)).flatMap (fun i => I.terms.getD i [])=I.terms.flatten := by
    rw [←I.length,List.flatMap_def,WellNestedWordProblem.MCFG.map_getD_range]
  rw [eq,gather,show I.terms.flatten.filterMap Sum.getRight?=List.range (Γ.arity n) from I.order] at go
  exact go

theorem cycle_unit {Γ:Grammar T N} (wn:Γ.WellNested) (ev:T→G) (unit:∀w∈Γ.language,(w.map ev).prod=1)
    {n:N} (I:Witness Γ n n) {O} (br:Branch Γ n O) (r:Tuple T) (der:Γ.Derives n r) (u v:List (Atom T))
    (rot:List.IsRotated (u++v) (cycle I.terms (List.range (Γ.arity n)))) :
    ((u.flatMap (readAt r (Circular.exterior O))).map ev).prod*((v.flatMap (readAt r (Circular.exterior O))).map ev).prod=1 := by
  let b := Circular.exterior O
  let f := readAt r b
  let rs := plug I.terms r
  have row (i:ℕ) : ((I.terms.getD i []).map Sum.inl).flatMap f=rs.getD i [] := by
    rw [List.flatMap_map]; exact (getD_map (List.flatMap (block (fun t => [t]) r)) I.terms i []).symm
  have eq (l:List ℕ) : (((cycle I.terms l).flatMap f).map ev).prod=
      (l.map (fun i => ((rs.getD i []).map ev).prod*((b.getD i []).map ev).prod)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change (((((I.terms.getD i []).map Sum.inl++[Sum.inr i])++cycle I.terms l).flatMap f).map ev).prod=_
      rw [List.flatMap_append,List.map_append,List.prod_append,ih,List.flatMap_append,row]
      change (((rs.getD i []++(b.getD i []++[])).map ev).prod*_)=_
      simp only [List.append_nil,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  have initial := (eq (List.range (Γ.arity n))).trans (Circular.actual_circle wn ev unit br rs (I.generate r der))
  obtain ⟨i,hi,e⟩ := List.isRotated_iff_mod.mp rot
  rw [List.rotate_eq_drop_append_take hi] at e
  rw [←e,List.flatMap_append,List.map_append,List.prod_append] at initial
  have goal : (((u++v).flatMap f).map ev).prod=1 := by
    have cat := congrArg (fun l:List (Atom T) => ((l.flatMap f).map ev).prod) (List.take_append_drop i (u++v))
    rw [←cat]; simpa only [List.flatMap_append,List.map_append,List.prod_append] using mul_eq_one_comm.mp initial
  simpa only [List.flatMap_append,List.map_append,List.prod_append] using goal

#print axioms fixed_order
#print axioms cycle_unit
end WNPlane.MarkedTemplate

import WNPlaneMarkedInterval
import WNPlaneMarkedRepetition
import WNOrderedPumpRepresentatives

/-! A fixed pair of representatives works for every grammatical red
tuple and every actual outside branch, with no conditions on the locations
of visible input letters. -/
namespace WNPlane.MarkedRepetition
open WellNestedMCFG Contexts PowerCoding WellNestedWordProblem.OrderedBranch
open WellNestedWordProblem.OrderedBranch.Pumping (Witness)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {T N B G:Type} [Group G]

theorem render_visible (f:T→List B) (O:Tuple (T⊕ℕ)) (r:Tuple T) :
    (render O r).flatMap f=O.flatten.flatMap (block f (mapWords f r)) := by
  rw [render,List.flatMap_assoc]
  apply List.flatMap_congr
  intro s _
  cases s with
  | inl t => simp [block]
  | inr i => exact (getD_map (List.flatMap f) r i []).symm

theorem render_mass (m:T→ℕ) (O:Tuple (T⊕ℕ)) (r:Tuple T) (ord:indices O=List.range r.length) :
    WellNestedWordProblem.MCFG.value m (render O r)=size (tweight m) O+size m r := by
  let v (i:ℕ) := WellNestedWordProblem.MCFG.value m (r.getD i [])
  have sum (l:List (T⊕ℕ)) : WellNestedWordProblem.MCFG.value m (l.flatMap (block (fun t => [t]) r))=
      WellNestedWordProblem.MCFG.value (tweight m) l+WellNestedWordProblem.MCFG.value v (l.filterMap Sum.getRight?) := by
    induction l with
    | nil => rfl
    | cons s l ih => cases s with
      | inl t =>
        change m t+WellNestedWordProblem.MCFG.value m (l.flatMap (block (fun t => [t]) r))=m t+WellNestedWordProblem.MCFG.value (tweight m) l+WellNestedWordProblem.MCFG.value v (l.filterMap Sum.getRight?)
        rw [ih]; omega
      | inr i =>
        change WellNestedWordProblem.MCFG.value m (r.getD i []++l.flatMap (block (fun t => [t]) r))=0+WellNestedWordProblem.MCFG.value (tweight m) l+(v i+WellNestedWordProblem.MCFG.value v (l.filterMap Sum.getRight?))
        rw [WellNestedWordProblem.MCFG.value_append,ih]; dsimp only [v]; omega
  unfold render size
  rw [sum,show O.flatten.filterMap Sum.getRight?=List.range r.length from ord]
  congr 1
  rw [WellNestedWordProblem.MCFG.value_flatten]
  have e := congrArg (List.map (WellNestedWordProblem.MCFG.value m)) (WellNestedWordProblem.MCFG.map_getD_range r [])
  simpa [v,WellNestedWordProblem.MCFG.value,List.map_map,Function.comp_def] using congrArg List.sum e

def full {a:N} {Γ:Grammar T N} (O:Tuple (T⊕ℕ)) (I:Witness Γ a a) (r:Tuple T) (k:ℕ) :=
  render O (plug (iter I k).terms r)

theorem full_mass {a:N} {Γ:Grammar T N} (wn:Γ.WellNested) (m:T→ℕ) {O:Tuple (T⊕ℕ)}
    (br:Branch Γ a O) (I:Witness Γ a a) (r:Tuple T) (der:Γ.Derives a r) (k:ℕ) :
    WellNestedWordProblem.MCFG.value m (full O I r k)=size (tweight m) O+k*size (tweight m) I.terms+size m r := by
  have derived := (iter I k).generate r der
  rw [full,render_mass _ _ _ (derived.arity ▸ branch_order wn br),
    plug_size (iter I k).toCtx _ _ der.arity,charge,Nat.add_assoc]

theorem compared_inputs {ev:T→G} {a b:G} (sign:b=a ∨ b=a⁻¹) (inf:InfiniteOrder a)
    {Γ:Grammar (Token T) N} (wn:Γ.WellNested) (lang:Γ.language=LanguageOf ev a b)
    {n:N} (I:Witness Γ n n) (pos:0<size (tweight weight) I.terms) {j k:ℕ} (lt:j<k)
    (same:∀r:Tuple (Token T),mapWords visible (plug (iter I j).terms r)=mapWords visible (plug (iter I k).terms r))
    {O:Tuple (Token T⊕ℕ)} (br:Branch Γ n O) {r:Tuple (Token T)} (der:Γ.Derives n r) :
    0<size (tweight yw) I.terms ∧
      ∃p u q v, full O I r k=encode p u q v ∧ read ev u∈ShortCoset.commensuratorSubgroup a := by
  let w := full O I r
  have ok (l:ℕ) : w l∈LanguageOf ev a b := lang ▸ accepts br _ ((iter I l).generate r der)
  obtain ⟨p,u,q,v,e⟩ := decode (ok j).2
  obtain ⟨p',u',q',v',e'⟩ := decode (ok k).2
  have vv : (w j).flatMap visible=(w k).flatMap visible := by
    dsimp [w,full]; rw [render_visible,render_visible,same r]
  rw [e,e',visible_encode,visible_encode] at vv
  obtain ⟨rfl,rfl⟩ := vis_inj vv
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
  have count (f:Token T→ℕ) : WellNestedWordProblem.MCFG.value f (w k)=WellNestedWordProblem.MCFG.value f (w j)+d*size (tweight f) I.terms := by
    change WellNestedWordProblem.MCFG.value f (full ..)=WellNestedWordProblem.MCFG.value f (full ..)+_
    rw [full_mass wn f br I r der k,full_mass wn f br I r der j,hd,Nat.add_mul]; omega
  have px := count weight
  have qy := count yw
  rw [e,e',weight_encode,weight_encode] at px
  rw [e,e',yw_encode,yw_encode] at qy
  have okj := (ok j).1
  have okk := (ok k).1
  change read _ (w j)=1 at okj
  change read _ (w k)=1 at okk
  rw [e,eval_encode] at okj
  rw [e',eval_encode,px,qy] at okk
  have out := compared sign inf p q _ _ (Nat.mul_pos (by omega) pos) okj okk
  exact ⟨Nat.pos_of_mul_pos_left out.1,_,_,_,_,e',out.2⟩

#print axioms compared_inputs
end WNPlane.MarkedRepetition

import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels

/-! Pullback of a finite local Salvetti model along any finite action
of its ambient Artin group. Its based loop group is the intersection
with the stabilizer of the chosen point in that action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open Function
variable {L V S:Type} {E:L→L→Prop} [MulAction (Artin E) S]

private def actRel (g:Artin E) (s t:S):Prop:=t=g•s

private theorem reverse_rel (g:Artin E):swap (actRel (S:=S) g)=actRel g⁻¹:=by
  funext x y
  apply propext
  change x=g•y ↔ y=g⁻¹•x
  exact ⟨fun h=>by rw [h,inv_smul_smul],fun h=>by rw [h,smul_inv_smul]⟩

private theorem commute_corners {g h:Artin E} (comm:Commute g h):
    Corners (actRel (S:=S) g) (actRel h):=by
  rintro x y z (rfl: y=g•x) (rfl: z=h•x)
  exact ⟨h•(g•x),rfl,by change h•(g•x)=g•(h•x); rw [←mul_smul,←mul_smul,comm.eq]⟩

private theorem oriented_action (a b:L) (e:E a b):
    Independent (actRel (S:=S) (gen E a)⁻¹) (actRel (gen E b)⁻¹):=by
  have comm:=gen_commute e
  refine ⟨commute_corners comm.inv_inv,?_,?_,?_⟩
  · rw [reverse_rel,inv_inv]; exact commute_corners comm.inv_right
  · rw [reverse_rel,inv_inv]; exact commute_corners comm.inv_left
  · rw [reverse_rel,reverse_rel,inv_inv,inv_inv]; exact commute_corners comm

private def both {V S:Type} (R:V→V→Prop) (T:S→S→Prop) (x y:V×S):Prop:=R x.1 y.1 ∧ T x.2 y.2

private theorem swap_both {V S:Type} (R:V→V→Prop) (T:S→S→Prop):
    swap (both R T)=both (swap R) (swap T):=rfl

private theorem both_corners {V S:Type} {R T:V→V→Prop} {P Q:S→S→Prop} (r:Corners R T) (p:Corners P Q):
    Corners (both R P) (both T Q):=by
  rintro x y z ⟨xy,xy'⟩ ⟨xz,xz'⟩
  obtain ⟨w,ew,fw⟩:=r xy xz
  obtain ⟨u,eu,fu⟩:=p xy' xz'
  exact ⟨(w,u),⟨ew,eu⟩,fw,fu⟩

def actionCover (X:Local E V) (S:Type) [MulAction (Artin E) S]:Local E (V×S) where
  edge a:=both (X.edge a) (actRel (gen E a)⁻¹)
  injective_edges a:={
    next:=fun h k=>Prod.ext ((X.injective_edges a).next h.1 k.1) (h.2.trans k.2.symm)
    prev:=fun h k=>Prod.ext ((X.injective_edges a).prev h.1 k.1) ((MulAction.injective (gen E a)⁻¹) (h.2.symm.trans k.2)) }
  corners a b e:=by
    let h:=X.corners a b e
    let j:=oriented_action (S:=S) a b e
    constructor
    · exact both_corners h.pp j.pp
    · simp only [swap_both]; exact both_corners h.np j.np
    · simp only [swap_both]; exact both_corners h.pn j.pn
    · simp only [swap_both]; exact both_corners h.nn j.nn

theorem cover_path {X:Local E V} {x y:V} {g:Artin E} (p:Path X x g y) (s:S):
    Path (actionCover X S) (x,s) g (y,g⁻¹•s):=by
  induction p with
  | nil=>simpa using (Path.nil (x,s):Path (actionCover X S) (x,s) 1 (x,s))
  | plus a old edge ih=>
    exact ih.plus a ⟨edge,by simp [actRel,mul_inv_rev,mul_smul]⟩
  | minus a old edge ih=>
    exact ih.minus a ⟨edge,by simp [actRel,mul_inv_rev,mul_smul]⟩

theorem project_path {X:Local E V} {x y:V×S} {g:Artin E} (p:Path (actionCover X S) x g y):
    Path X x.1 g y.1 ∧ y.2=g⁻¹•x.2:=by
  induction p with
  | nil=>exact ⟨.nil _,by simp⟩
  | plus a old edge ih=>
    exact ⟨ih.1.plus a edge.1,by simpa [actRel,mul_inv_rev,mul_smul,←ih.2] using edge.2⟩
  | minus a old edge ih=>
    refine ⟨ih.1.minus a edge.1,?_⟩
    simpa [actRel,mul_inv_rev,mul_smul,←ih.2] using (congrArg ((gen E a)•·) edge.2).symm

theorem action_cover_loops (X:Local E V) (o:V) (s:S):
    loops (actionCover X S) (o,s)=loops X o⊓MulAction.stabilizer (Artin E) s:=by
  ext g
  constructor
  · intro p
    obtain ⟨original,fix⟩:=project_path p
    exact ⟨original,MulAction.mem_stabilizer_iff.mpr (by simpa using congrArg (g•·) fix)⟩
  · rintro ⟨original,fix⟩
    have inv:g⁻¹•s=s:=MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer (Artin E) s).inv_mem fix)
    change Path (actionCover X S) (o,s) g (o,s)
    simpa only [inv] using cover_path original s

#print axioms action_cover_loops
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

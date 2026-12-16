import WNSurfaceGraphPaths
namespace WellNestedWordProblem.BassSerre.PathImmersion
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G H V D:Type} [Group G] [Group H] {t:Rooted D}
variable {A:Diagram V G} {a:Action H D t} {φ:G→*H} (m:Target A a φ)

def loc (g:G) (v:V) := a.act (φ g) (m.site v)

theorem loc_fixed (g:G) (p:A.localGroup v) : loc m (g*p) v=loc m g v := by
  rw [loc,map_mul,act_mul,m.fixed]; rfl

theorem target_edge (g:G) (p:A.localGroup u) (e:A.arc u v) :
    t.Adj (loc m g u) (loc m (g*p*A.jump e) v) := by
  have h := a.edge (φ (g*p)) (m.adjacency e)
  rw [←act_mul,←map_mul] at h
  exact loc_fixed m g p ▸ h

private theorem cancel_action (k:H) : Function.Injective (a.act k) := by
  intro x y eq; have h := congrArg (a.act k⁻¹) eq
  simpa only [←act_mul,inv_mul_cancel,act_one] using h

theorem separated (g:G) (p:A.localGroup u) (e:A.arc u v) (k:A.localGroup v) (d:A.arc v w)
    (sep:a.act (φ (A.jump e*k*A.jump d)) (m.site w)≠m.site u) :
    loc m (g*p*A.jump e*k*A.jump d) w≠loc m g u := by
  intro hit; apply sep
  apply cancel_action (a:=a) (φ (g*p))
  rw [←act_mul,←map_mul,←loc_fixed m g p] at *
  change loc m ((g*p)*(A.jump e*k*A.jump d)) w=_
  simpa only [loc,mul_assoc] using hit

private theorem root_up {x y:D} (first:x=t.root) (edge:t.Adj x y) : t.height y=t.height x+1 := by
  rcases edge with h | h
  · exact False.elim (h.1 first)
  · rw [←h.2]; exact (t.lower y h.1).symm

private theorem next_up {x y z:D} (first:t.Adj x y) (up:t.height y=t.height x+1)
    (second:t.Adj y z) (sep:z≠x) : t.height z=t.height y+1 := by
  have par : t.parent y=x := by
    rcases first with h|h
    · obtain ⟨hr,e⟩ := h; have dec := t.lower x hr; rw [e] at dec; omega
    · exact h.2
  rcases second with h|h
  · exact False.elim (sep (h.2.symm.trans par))
  · rw [←h.2]; exact (t.lower z h.1).symm

def Up (g:G) : Word A u v→Prop
  | .vertex _ => True
  | .step p e _ => t.height (loc m (g*p*A.jump e) (dest A e))=t.height (loc m g u)+1

theorem ascent (x:Word A u v) (g:G) (clean:Clean m x) (up:Up m g x) :
    t.height (loc m (g*x.value) v)=t.height (loc m g u)+x.length := by
  induction x generalizing g with
  | vertex p => simpa only [Word.value,Word.length,Nat.add_zero] using congrArg t.height (loc_fixed m g p)
  | step p e tail ih =>
    have first := target_edge m g p e
    have further : Up m (g*p*A.jump e) tail := by
      cases tail with
      | vertex => trivial
      | step k d more =>
        exact next_up first up (target_edge m _ k d) (separated m g p e k d clean.1)
    have rise := ih (g*p*A.jump e) clean.2 further
    change t.height (loc m (g*p*A.jump e) (dest A e))=t.height (loc m g _)+1 at up
    simp only [Word.value,Word.length]
    rw [show g*((p:G)*A.jump e*tail.value)=(g*p*A.jump e)*tail.value by simp only [mul_assoc],rise]
    exact (congrArg (·+tail.length) up).trans (by omega)

theorem develop_injective (v:V) (root:m.site v=t.root)
    (based:∀g:G,∃x:Word A v v,x.value=g)
    (faithful:∀p:A.localGroup v,φ (p:G)=1→(p:G)=1) : Function.Injective φ := by
  apply (injective_iff_map_eq_one φ).mpr
  intro g trivialImage
  obtain ⟨w,hw⟩ := based g
  obtain ⟨x,clean,hx⟩ := normalize m w
  have value := hx.trans hw
  have atRoot : loc m 1 v=t.root := by simpa only [loc,map_one,act_one] using root
  have initial : Up m 1 x := by
    cases x with
    | vertex => trivial
    | step p e z => exact root_up atRoot (target_edge m 1 p e)
  have rise := ascent m x 1 clean initial
  have endRoot : loc m (1*x.value) v=t.root := by simp only [one_mul,loc,value,trivialImage,act_one,root]
  rw [endRoot,atRoot,t.root_zero] at rise
  cases x with
  | vertex p =>
    change (p:G)=g at value
    rw [←value] at trivialImage ⊢
    exact faithful p trivialImage
  | step p e tail => simp [Word.length] at rise

#print axioms develop_injective
end WellNestedWordProblem.BassSerre.PathImmersion

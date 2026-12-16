import WNBassGeometricPorts
namespace WellNestedWordProblem.BassSerre.Reroot
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {V:Type} (t:Rooted V)
noncomputable def below (w:V) (v:V):Bool:=by
  classical exact if v=w then true else if h:v=t.root then false else below w (t.parent v)
termination_by t.height v
decreasing_by have:=t.lower v (by assumption); omega

structure At (w:V) where
  tree:Rooted V
  base:tree.root=w
  edges:∀x y,tree.Adj x y↔t.Adj x y

variable (w:V) (nr:w≠t.root) (above:t.parent w=t.root)
noncomputable def tippedHeight (v:V):ℕ:=if below t w v then t.height v-1 else t.height v+1
noncomputable def tippedParent (v:V):V:=by classical exact if v=t.root ∨ v=w then w else t.parent v
include nr above in
theorem rim_height : t.height w=1:=by have h:=t.lower w nr; simpa [above,t.root_zero] using h.symm
include nr in
theorem below_root : below t w t.root=false:=by rw [below,ite_eq_right (Ne.symm nr),dite_eq_left rfl]
theorem below_self : below t w w=true:=by rw [below,ite_eq_left rfl]
theorem below_step {v:V} (vr:v≠t.root) (vw:v≠w): below t w v=below t w (t.parent v):=by rw [below,ite_eq_right vw,dite_eq_right vr]

include nr above in
noncomputable def tipped : Rooted V where
  root:=w
  parent:=tippedParent t w
  height:=tippedHeight t w
  root_zero:=by rw [tippedHeight,below_self,ite_eq_left rfl,rim_height t w nr above]
  zero_root v h:=by
    by_contra vw
    by_cases vr:v=t.root
    · subst v; simp [tippedHeight,below_root t w nr] at h
    · have down:=t.lower v vr
      by_cases up:t.parent v=t.root
      · have bb:below t w v=false:=(below_step t w vr vw).trans (by rw [up,below_root t w nr])
        simp [tippedHeight,bb] at h
      · have positive:0<t.height (t.parent v):=by by_contra! zero; exact up (t.zero_root _ (by omega))
        unfold tippedHeight at h; split at h <;> omega
  lower v vw:=by
    by_cases vr:v=t.root
    · subst v; simp [tippedParent,tippedHeight,below_self,below_root t w nr,rim_height t w nr above,t.root_zero]
    · have away:¬(v=t.root ∨ v=w):=not_or_intro vr vw
      rw [tippedParent,ite_eq_right away,tippedHeight,tippedHeight,below_step t w vr vw]
      have down:=t.lower v vr
      split
      · rename_i yes
        have pos:0<t.height (t.parent v):=by
          by_contra! zero; have root:=t.zero_root (t.parent v) (by omega)
          rw [root,below_root t w nr] at yes
          contradiction
        omega
      · omega

noncomputable def tip (edge:t.Adj t.root w) : At t w:=by
  classical
  obtain ⟨nr,above⟩:w≠t.root ∧ t.parent w=t.root:=edge.elim (fun h=>(h.1 rfl).elim) id
  refine ⟨tipped t w nr above,rfl,fun x y=>?_⟩
  have half (v p:V) (ne:v≠w) (eq:tippedParent t w v=p):t.Adj v p:=by
    by_cases r:v=t.root
    · subst v; simp [tippedParent] at eq; exact eq ▸ edge
    · exact Or.inl ⟨r,by simpa [tippedParent,r,ne] using eq⟩
  have old (v p:V) (ne:v≠t.root) (eq:t.parent v=p):(tipped t w nr above).Adj v p:=by
    by_cases same:v=w
    · subst v; have id:p=t.root:=eq.symm.trans above; rw [id]
      exact Or.inr ⟨nr.symm,by simp [tipped,tippedParent]⟩
    · exact Or.inl ⟨same,by simpa [tipped,tippedParent,ne,same] using eq⟩
  exact ⟨fun h=>h.elim (fun s=>half _ _ s.1 s.2) (fun s=>(half _ _ s.1 s.2).symm),
    fun h=>h.elim (fun s=>old _ _ s.1 s.2) (fun s=>(old _ _ s.1 s.2).symm)⟩

noncomputable def at_ (x:V):At t x:=by
  classical
  by_cases root:x=t.root
  · exact ⟨t,root.symm,fun _ _=>Iff.rfl⟩
  · let prev:=at_ (t.parent x)
    have adj:prev.tree.Adj prev.tree.root x:=by rw [prev.base]; exact (prev.edges ..).mpr (Or.inr ⟨root,rfl⟩)
    let next:=tip prev.tree x adj
    exact ⟨next.tree,next.base,fun u v=>(next.edges u v).trans (prev.edges u v)⟩
termination_by t.height x
decreasing_by have:=t.lower x root; omega

attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] (a:Action G V t)
def action (x:V):Action G V (at_ t x).tree where
  act:=a.act
  mul:=a.mul
  unit:=a.unit
  edge g {_ _} e:=((at_ t x).edges ..).mpr (a.edge g (((at_ t x).edges ..).mp e))

#print axioms at_
end WellNestedWordProblem.BassSerre.Reroot

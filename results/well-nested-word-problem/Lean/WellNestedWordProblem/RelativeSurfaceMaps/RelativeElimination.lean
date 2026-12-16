import WNSurfaceGraphMultiReduction
import WNSurfaceGraphReorient

namespace WellNestedWordProblem.SurfaceGraph.Polygon.Open
variable {X H:Type} [Group H]
variable (a:Lit X) (u:Word X)

noncomputable def replaceLetter (s:Lit X):Word (Other a.1):=by
  classical
  exact if h:s.1=a.1 then
    if s.2=a.2 then inverted (trim a.1 u) else trim a.1 u
    else [(⟨s.1,h⟩,s.2)]

noncomputable def substWord (w:Word X):Word (Other a.1):=w.flatMap (replaceLetter a u)

theorem letter_value (f:Other a.1→H) (s:Lit X):
    value f (replaceLetter a u s)=lit (recoverAssignment a u f) s:=by
  classical
  rcases a with ⟨p,b⟩
  rcases s with ⟨q,c⟩
  by_cases h:q=p
  · subst q
    cases b <;> cases c <;> simp [replaceLetter,lit,recoverAssignment,signed,inverted_value]
  · simp [replaceLetter,h,lit,recoverAssignment]

theorem subst_value (f:Other a.1→H) (w:Word X):
    value f (substWord a u w)=value (recoverAssignment a u f) w:=by
  induction w with
  | nil=>rfl
  | cons s w ih=>
    change value f (replaceLetter a u s++substWord a u w)=_
    rw [val_append,letter_value,ih,val_cons]

variable (fresh:¬uses u a.1)
include fresh in
theorem pivot_rel (f:Other a.1→H):value (recoverAssignment a u f) (a::u)=1:=by
  rw [val_cons,pivot_value,←trim_value (recoverAssignment a u f) a.1 u fresh,away_assignment,inv_mul_cancel]

include fresh in
theorem recover_old (f:X→H) (valid:value f (a::u)=1):recoverAssignment a u (f∘Subtype.val)=f:=by
  classical
  funext i
  by_cases h:i=a.1
  · subst i
    rw [val_cons] at valid
    have eq:=congrArg (signed a.2) (mul_eq_one_iff_eq_inv.mp valid).symm
    simpa [recoverAssignment,trim_value _ _ _ fresh,lit,signed_twice] using eq
  · simp [recoverAssignment,h]

variable (F:Rows X)
noncomputable abbrev newRows:=F.map (substWord a u)

include fresh in
theorem old_fits (f:Other a.1→H) (ok:Fits (newRows a u F) f):
    Fits ((a::u)::F) (recoverAssignment a u f):=by
  apply (fits_cons ..).mpr
  refine ⟨pivot_rel a u fresh f,?_⟩
  intro w hw
  exact (subst_value a u f w).symm.trans (ok _ (List.mem_map_of_mem hw))

include fresh in
theorem new_fits (f:X→H) (ok:Fits ((a::u)::F) f):Fits (newRows a u F) (f∘Subtype.val):=by
  intro w hw
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hw
  obtain ⟨h,rest⟩:=(fits_cons ..).mp ok
  rw [subst_value,recover_old a u fresh f h]
  exact rest _ hv

/-- Delete one relation with a pivot occurring just once in it. All
other relations, as well as every unfilled boundary, use the same word
substitution. -/
noncomputable def eliminate:MultiGroup ((a::u)::F)≃*MultiGroup (newRows a u F):=by
  let N:=newRows a u F
  let O:=(a::u)::F
  let f:=multiHom O (recoverAssignment a u (gen N)) (old_fits a u fresh F _ (gen_fits N))
  let k:=multiHom N (gen O∘Subtype.val) (new_fits a u fresh F _ (gen_fits O))
  have readf:f∘gen O=recoverAssignment a u (gen N):=multi_gen ..
  have readk:k∘gen N=gen O∘Subtype.val:=multi_gen ..
  have left:k.comp f=MonoidHom.id _:=by
    apply PresentedGroup.ext
    intro i
    change k ((f∘gen O) i)=gen O i
    rw [readf]
    change (k∘recoverAssignment a u (gen N)) i=_
    rw [recover_map,readk,recover_old a u fresh _ (gen_fits O _ List.mem_cons_self)]
  have right:f.comp k=MonoidHom.id _:=by
    apply PresentedGroup.ext
    intro i
    change f ((k∘gen N) i)=gen N i
    rw [readk]
    change (f∘gen O) i.val=_
    rw [readf];exact congrFun (away_assignment a u (gen N)) i
  exact ⟨⟨f,k,DFunLike.congr_fun left,DFunLike.congr_fun right⟩,f.map_mul⟩

theorem reads_eliminate (w:Word X):
    eliminate a u fresh F (value (gen ((a::u)::F)) w)=
      value (gen (newRows a u F)) (substWord a u w):=by
  let N:=newRows a u F
  let f:=multiHom ((a::u)::F) (recoverAssignment a u (gen N)) (old_fits a u fresh F _ (gen_fits N))
  change f (value _ w)=_
  rw [←val_map f,show f∘gen ((a::u)::F)=recoverAssignment a u (gen N) from multi_gen ..,subst_value]

#print axioms reads_eliminate
end WellNestedWordProblem.SurfaceGraph.Polygon.Open

import WNSurfaceGraphFoldedExtensions
namespace WellNestedWordProblem.SurfaceGraph.Spanning
variable {V E D H:Type} [Finite V] [Group H] {src dst:E→V} {l:E→D} (folded:Folded src dst l)
noncomputable def move (j:D) := (folded.moves j).choose

noncomputable def record (letters:E→H) (j:D) (v:V) : H := by
  classical exact if q:∃e,l e=j ∧ dst e=v then letters q.choose else 1

include folded in
theorem record_edge (letters:E→H) (e:E) : record (l:=l) (dst:=dst) letters (l e) (dst e)=letters e := by
  classical
  have found:∃z,l z=l e ∧ dst z=dst e:=⟨e,rfl,rfl⟩
  rw [record,dite_eq_left found,folded.incoming _ _ found.choose_spec.1 found.choose_spec.2]

noncomputable def crossingMap (letters:E→H) (j:D) : Equiv.Perm (V×H) where
  toFun p:=(move folded j p.1,record (l:=l) (dst:=dst) letters j p.1*p.2)
  invFun p:=let v:=(move folded j).symm p.1; (v,(record (l:=l) (dst:=dst) letters j v)⁻¹*p.2)
  left_inv p:=by simp
  right_inv p:=by simp

noncomputable def track (letters:E→H) : FreeGroup D→*Equiv.Perm (V×H) := FreeGroup.lift (crossingMap folded letters)
def spelling (e:E) : FreeGroup D := FreeGroup.of (l e)

theorem cross_edge (letters:E→H) (e:E) (x:H) :
    track folded letters (spelling (l:=l) e) (dst e,x)=(src e,letters e*x) := by
  simp only [track,spelling,FreeGroup.lift_apply_of]
  change (move folded (l e) (dst e),record (l:=l) (dst:=dst) letters (l e) (dst e)*x)=_
  rw [record_edge folded,show move folded (l e) (dst e)=src e from (folded.moves (l e)).choose_spec e rfl]

theorem uncross_edge (letters:E→H) (e:E) (x:H) :
    track folded letters (spelling (l:=l) e)⁻¹ (src e,x)=(dst e,(letters e)⁻¹*x) := by
  rw [map_inv]
  apply (track folded letters (spelling (l:=l) e)).symm_apply_eq.mpr
  simpa using (cross_edge folded letters e ((letters e)⁻¹*x)).symm

variable (t:Choice src dst) (letters:E→H)
theorem tree_read (quiet:∀e,inTree t e→letters e=1) (v:V) (x:H) :
    track folded letters (gauge t (spelling (l:=l)) v) (v,x)=(t.tree.root,x) := by
  classical
  by_cases base:v=t.tree.root
  · subst v; rw [gauge_root,map_one]; rfl
  · let e:=t.bond v base
    have q:letters e=1:=quiet e ⟨v,base,rfl⟩
    have rec_:=tree_read quiet (t.tree.parent v) x
    have edge:=congrArg (fun g:FreeGroup D=>track folded letters g (dst e,x)) (gauge_bond t (spelling (l:=l)) e ⟨v,base,rfl⟩)
    change track folded letters (gauge t _ (src e)*spelling e) (dst e,x)=track folded letters (gauge t _ (dst e)) (dst e,x) at edge
    rw [map_mul,Equiv.Perm.mul_apply,cross_edge,q,one_mul] at edge
    rcases t.joins v base with pos|neg
    · change src e=t.tree.parent v ∧ dst e=v at pos
      rw [pos.1,pos.2,rec_] at edge; exact edge.symm
    · change src e=v ∧ dst e=t.tree.parent v at neg
      rw [neg.1,neg.2,rec_] at edge; exact edge
termination_by t.tree.height v
decreasing_by have smaller:=t.tree.lower v base; omega

#print axioms tree_read
end WellNestedWordProblem.SurfaceGraph.Spanning

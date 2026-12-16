import WNSurfaceGraphBoundarySurgery
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {G X:Type} [Group G]

theorem find_seam (z:Entry X G) (F:Chart X G) (cross:∃a∈z.1,flip a∈raw F) :
    ∃(a:Lit X) (u v:Word X) (p q:List G) (R:Chart X G),
      Equivalent (z::F) (commonRows a u v p q R) := by
  obtain ⟨w,p⟩:=z
  obtain ⟨a,ins,other⟩:=cross
  obtain ⟨w',hw,lit⟩:=List.mem_flatten.mp other
  obtain ⟨⟨v',q⟩,mem,rfl⟩:=List.mem_map.mp hw
  obtain ⟨A,B,rfl⟩:=List.append_of_mem mem
  obtain ⟨l,r,rfl⟩:=List.append_of_mem ins
  obtain ⟨k,s,rfl⟩:=List.append_of_mem lit
  let R:=A++B
  refine ⟨a,r++l,s++k,p,q,R,?_⟩
  exact (perm_chart _ _ (List.perm_middle.cons _)).trans
    ((rotate_chart l (a::r) p ((k++flip a::s,q)::R)).trans
      ((perm_chart _ _ (List.Perm.swap ..)).trans
        ((rotate_chart k (flip a::s) q ((a::(r++l),p)::R)).trans
          (perm_chart _ _ (List.Perm.swap ..)))))

private theorem solve_aux (d:Grade G) (f:X→G) (n:ℕ) : ∀L:Chart X G,L.length≤n→
    Quadratic (raw L)→Input d f L→Solved d L := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro L len quad old
    cases L with
    | nil=>exact ⟨PUnit,inferInstance,inferInstance,fun _=>1,by simp⟩
    | cons z F=>
      by_cases touch:∃a∈z.1,flip a∈raw F
      · obtain ⟨a,u,v,p,q,R,eq⟩:=find_seam z F touch
        obtain ⟨reduced,away⟩:=cut_shape a u v p q R (quad.perm eq.quad)
        have small : (joinedRows u v p q R).length<n := by
          have count:=eq.count; simp [commonRows,joinedRows] at count len ⊢; omega
        have good:=cut_input d f a u v p q R ((eq.input d f).mp old)
        exact (eq.solved d).mpr (cut_solution d a u v p q R away (ih _ small _ le_rfl reduced good))
      · obtain ⟨first,others,apart⟩:=isolated (u:=z.1) (v:=raw F) quad touch
        have input := old z List.mem_cons_self
        have shorter:F.length<n := by simp at len; omega
        exact combine_isolated d z F apart (terminal d f z first input.1 input.2)
          (ih _ shorter F le_rfl others (fun t ht=>old t (List.mem_cons_of_mem _ ht)))

/-- A finite quotient of the free group simultaneously prescribing all
boundary orders of an orientable quadratic multiword. An ambient group
witness rules out a trivial boundary or incompatible annular periods. -/
theorem prescribed_quadratic (R:Rows X) (quad:Quadratic R.flatten) (f:X→G) (d:Grade G)
    (valid:∀w∈R,value f w≠1 ∧ 2<d.size (value f w)) :
    ∃(Q:Type) (_:Group Q) (_:Finite Q) (φ:FreeGroup X→*Q),
      ∀w∈R,orderOf (φ (value FreeGroup.of w))=d.size (value f w) := by
  let mark (w:Word X) : Entry X G := (w,[value f w])
  let L:=R.map mark
  have same:raw L=R.flatten := by simp [raw,sheets,L,mark,List.map_map,Function.comp_def]
  have old:Input d f L := by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    refine ⟨fun x hx=>?_,(attains_single _ _ _).mpr ⟨1,by simp [mark]⟩⟩
    have e:x=value f w:=List.mem_singleton.mp hx; exact e ▸ valid w hw
  obtain ⟨Q,_,_,t,solved⟩:=solve_aux d f L.length L le_rfl (same ▸ quad) old
  refine ⟨Q,inferInstance,inferInstance,FreeGroup.lift t,?_⟩
  intro w hw
  have order:=(attains_single _ _ _).mp (solved (mark w) (List.mem_map.mpr ⟨w,hw,rfl⟩))
  have h:FreeGroup.lift t∘FreeGroup.of=t := by funext i; simp
  rw [←val_map,h]; exact order

#print axioms prescribed_quadratic
end WellNestedWordProblem.SurfaceGraph.Polygon

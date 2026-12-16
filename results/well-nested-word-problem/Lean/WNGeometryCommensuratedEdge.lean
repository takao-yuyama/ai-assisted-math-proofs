import WNGeometryPeripheralBudget

/-! A finite-index subgroup of a maximal cyclic axis can be the edge
group. The fixed vertices of all nonzero powers are still covered by
two orbits of that maximal cyclic group. -/
namespace WellNestedWordProblem.Geometry.TreeSplitting
open MullerSchupp.GroupTree WellNestedWordProblem.Geometry.CyclicStabilizers
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G V J:Type} [GroupLaw G] {D:Rooted V} (A:Action G V D)

theorem incident_axis {e:G} {x y:V} (single:OneEdge A x y)
    (inside:(fixes A x ⊓ fixes A y:Subgroup G)≤Subgroup.zpowers e)
    {b:Int} (bn:b≠0) (base:e^b∈(fixes A x ⊓ fixes A y:Subgroup G))
    (mal:∀t:G,∀n:Int,n≠0 → t⁻¹*e^n*t∈Subgroup.zpowers e → t∈Subgroup.zpowers e)
    (v:V) :
    (∃n:Int,n≠0 ∧ e^n∈fixes A v) ↔ ∃k:Int,v=A.act (e^k) x ∨ v=A.act (e^k) y := by
  constructor
  · rintro ⟨n,hn,hv⟩
    by_cases eq:v=x
    · refine ⟨0,Or.inl ?_⟩; rw [zpow_zero]; exact eq.trans (A.unit x).symm
    have h:e^(n*b)∈fixes A v:=by rw [zpow_mul]; exact (fixes A v).zpow_mem hv b
    have f:e^(n*b)∈fixes A x:=by rw [mul_comm n b,zpow_mul]; exact (fixes A x).zpow_mem base.1 n
    obtain ⟨w,adj,fw⟩:=fixed_edge_of_two A (e^(n*b)) eq h f
    obtain ⟨t,shape⟩:=single v w adj
    have belongs:t⁻¹*e^(n*b)*t∈(fixes A x ⊓ fixes A y:Subgroup G):=by
      rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨undo_fixed A _ _ _ h,undo_fixed A _ _ _ fw⟩
      · exact ⟨undo_fixed A _ _ _ fw,undo_fixed A _ _ _ h⟩
    obtain ⟨k,hk⟩:=mal t _ (mul_ne_zero hn bn) (inside belongs)
    change e^k=t at hk
    exact ⟨k,hk ▸ (shape.imp And.left And.left)⟩
  · rintro ⟨k,where_⟩
    have stay (u:V) (fixed:e^b∈fixes A u): e^b∈fixes A (A.act (e^k) u) := by
      change A.act (e^b) (A.act (e^k) u)=_
      rw [←act_mul,←zpow_add,add_comm,zpow_add,act_mul,show A.act (e^b) u=u from fixed]
    exact ⟨b,bn,where_.elim (fun eq=>eq ▸ stay x base.1) (fun eq=>eq ▸ stay y base.2)⟩

/-- The same cardinal bound counts double cosets, allowing the right
cyclic translations which identify different fixed vertices of a root. -/
theorem cyclic_edge_budget [Fintype J] (dirs:J→G) (e k:J) (distinct:e≠k) (x y:V)
    (single:OneEdge A x y) (inside:(fixes A x ⊓ fixes A y:Subgroup G)≤Subgroup.zpowers (dirs e))
    {b:Int} (bn:b≠0) (base:(dirs e)^b∈(fixes A x ⊓ fixes A y:Subgroup G))
    (mal:∀t:G,∀n:Int,n≠0 → t⁻¹*(dirs e)^n*t∈Subgroup.zpowers (dirs e) → t∈Subgroup.zpowers (dirs e))
    (apart:∀i:J,i≠e → ∀t:G,∀n:Int,n≠0 → t*(dirs i)^n*t⁻¹∉(fixes A x ⊓ fixes A y:Subgroup G))
    (lost:∀v:V,A.act (dirs k) v≠v) :
    ∃F:Finset (J×V),F.card≤Fintype.card J ∧
      (∀p∈F,∃z:Int,z≠0 ∧ (dirs p.1)^z∈fixes A p.2) ∧
      ∀i:J,∀v:V,∀t:G,∀n:Int,n≠0 → t*(dirs i)^n*t⁻¹∈fixes A v →
        ∃w:V,(i,w)∈F ∧ ∃j:Int,A.act t⁻¹ v=A.act ((dirs i)^j) w := by
  classical
  let S:Finset J:=(Finset.univ.erase e).erase k
  let R:=S.filter (fun i=>∃v:V,dirs i∈fixes A v)
  let pick (i:J):V:=if h:∃v:V,dirs i∈fixes A v then h.choose else x
  have yes {i:J} (h:∃v:V,dirs i∈fixes A v): dirs i∈fixes A (pick i):=by simp only [pick,dite_eq_left h]; exact h.choose_spec
  let B:=R.image (fun i=>(i,pick i))
  let F:=insert (e,x) (insert (e,y) B)
  refine ⟨F,?_,?_,?_⟩
  · have ke:k∈(Finset.univ.erase e):=Finset.mem_erase.mpr ⟨Ne.symm distinct,Finset.mem_univ _⟩
    have kstep:=Finset.card_erase_add_one ke
    have estep:=Finset.card_erase_add_one (Finset.mem_univ e)
    have sb:R.card≤S.card:=Finset.card_le_card (Finset.filter_subset ..)
    have br:B.card≤R.card:=Finset.card_image_le
    have c1:=Finset.card_insert_le (e,y) B; have c2:=Finset.card_insert_le (e,x) (insert (e,y) B)
    change (insert (e,x) (insert (e,y) B)).card≤_
    dsimp only [S] at sb; rw [Finset.card_univ] at estep; omega
  · intro p mem
    rcases Finset.mem_insert.mp mem with rfl|h
    · exact ⟨b,bn,base.1⟩
    rcases Finset.mem_insert.mp h with rfl|s
    · exact ⟨b,bn,base.2⟩
    obtain ⟨i,ir,rfl⟩:=Finset.mem_image.mp s
    exact ⟨1,one_ne_zero,by simpa using yes (Finset.mem_filter.mp ir).2⟩
  · intro i v t n hn h
    let w:=A.act t⁻¹ v
    have f:(dirs i)^n∈fixes A w:=(conjugate_fixes A t _ v).mp h
    by_cases eq:i=e
    · subst i
      obtain ⟨j,left|right⟩:=(incident_axis A single inside bn base mal w).mp ⟨n,hn,f⟩
      · exact ⟨x,Finset.mem_insert_self ..,j,left⟩
      · exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),j,right⟩
    have noedge:=no_edge_conjugate A single (apart i eq)
    have whole:=fixes_of_power A noedge n hn f
    have notk:i≠k:=by rintro rfl; exact lost w whole
    have ir:i∈R:=Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨notk,Finset.mem_erase.mpr ⟨eq,Finset.mem_univ i⟩⟩,w,whole⟩
    have same:pick i=w:=powers_fix_unique A noedge n hn ((fixes A _).zpow_mem (yes ⟨w,whole⟩) n) f
    refine ⟨w,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,ir,Prod.ext rfl same⟩)),0,?_⟩
    rw [zpow_zero]; exact (A.unit w).symm

#print axioms cyclic_edge_budget
end WellNestedWordProblem.Geometry.TreeSplitting

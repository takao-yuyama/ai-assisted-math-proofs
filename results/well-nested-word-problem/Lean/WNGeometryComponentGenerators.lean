import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! The stabilizer of a component in a translation graph is generated
by its permitted steps. A finite list of double cosets gives finite
generation even when each orbit of neighbours is infinite. -/
namespace WellNestedWordProblem.Geometry.TreeSplitting
open Set
variable {G:Type} [Group G]

theorem translation_paths (S:Set G) (x y:G):
    Relation.EqvGen (fun u v:G=>u⁻¹*v∈S) x y ↔ x⁻¹*y∈Subgroup.closure S := by
  let R:=fun u v:G=>u⁻¹*v∈S
  let H:=Subgroup.closure S
  constructor
  · intro reach; induction reach with
    | rel _ _ h => exact Subgroup.subset_closure h
    | refl => simp
    | @symm u v _ ih => simpa only [mul_inv_rev,inv_inv] using H.inv_mem ih
    | @trans u v w _ _ ih jh => simpa only [mul_assoc,mul_inv_cancel_left] using H.mul_mem ih jh
  · intro member
    have walk {w:G} (inside:w∈Subgroup.closure S):∀z:G,Relation.EqvGen R z (z*w):=by
      induction inside using Subgroup.closure_induction with
      | mem w hw => intro z; exact .rel z (z*w) (by change z⁻¹*(z*w)∈S; simpa using hw)
      | one => intro z; rw [mul_one]; exact .refl z
      | mul a b _ _ ma mb => intro z; rw [←mul_assoc]; exact .trans _ _ _ (ma z) (mb (z*a))
      | inv a _ ma => intro z; have back:=ma (z*a⁻¹); rw [inv_mul_cancel_right] at back; exact .symm _ _ back
    simpa using walk member x

theorem fg_of_double_coset_steps (E:Subgroup G) (ef:E.FG) (S:Set G) (ds:Finset G)
    (cover:∀g∈S,∃d∈ds,∃u∈E,∃v∈E,g=u*d*v) : (Subgroup.closure ((E:Set G)∪S)).FG:=by
  classical
  let H:=Subgroup.closure ((E:Set G)∪S)
  let F:=ds.filter (·∈H)
  let A:=E⊔Subgroup.closure (F:Set G)
  have EH:E≤H:=fun z hz=>Subgroup.subset_closure (Or.inl hz)
  have AH:A≤H:=sup_le EH (by rw [Subgroup.closure_le]; exact fun z hz=>(Finset.mem_filter.mp hz).2)
  have HA:H≤A:=by
    change Subgroup.closure ((E:Set G)∪S)≤A; rw [Subgroup.closure_le]
    intro g h; rcases h with e|step
    · exact (show E≤A from le_sup_left) e
    obtain ⟨d,hd,u,ue,v,ve,eq⟩:=cover g step
    have gh:g∈H:=Subgroup.subset_closure (Or.inr step)
    have dH:d∈H:=by
      have dj:u⁻¹*g*v⁻¹=d:=by rw [eq]; group
      exact dj ▸ H.mul_mem (H.mul_mem (H.inv_mem (EH ue)) gh) (H.inv_mem (EH ve))
    have dA:d∈A:=(show Subgroup.closure (F:Set G)≤A from le_sup_right)
      (Subgroup.subset_closure (Finset.mem_filter.mpr ⟨hd,dH⟩))
    rw [eq]
    exact A.mul_mem (A.mul_mem ((show E≤A from le_sup_left) ue) dA) ((show E≤A from le_sup_left) ve)
  have equal:H=A:=le_antisymm HA AH
  change H.FG; rw [equal]; exact ef.sup ⟨F,rfl⟩

theorem fg_of_cyclic_index (E:Subgroup G) (h:E) [(Subgroup.zpowers h).FiniteIndex]:E.FG:=by
  classical
  let Z:=Subgroup.zpowers h
  let Q:=E⧸Z
  let _ : Fintype Q:=Fintype.ofFinite _
  let F:=insert h.val (Finset.univ.image (fun q:Q=>(q.out:E).val))
  let H:=Subgroup.closure (F:Set G)
  refine ⟨F,le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le]; intro z hz; rcases Finset.mem_insert.mp hz with eq|out
    · exact eq ▸ h.property
    · obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp out; exact q.out.property
  · intro z hz; let x:E:=⟨z,hz⟩; let q:Q:=x
    obtain ⟨n,eq⟩:=QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    change h^n=q.out⁻¹*x at eq
    have val:h.val^n=q.out.val⁻¹*z:=congrArg Subtype.val eq
    have repr:q.out.val∈H:=Subgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩))
    have hz':h.val∈H:=Subgroup.subset_closure (Finset.mem_insert_self ..)
    have e:q.out.val*h.val^n=z:=by rw [val,mul_inv_cancel_left]
    exact e ▸ H.mul_mem repr (H.zpow_mem hz' n)

#print axioms fg_of_double_coset_steps
#print axioms translation_paths
#print axioms fg_of_cyclic_index
end WellNestedWordProblem.Geometry.TreeSplitting

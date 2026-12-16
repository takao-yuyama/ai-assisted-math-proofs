import WNGeometryTreeInducedAxes

/-! Count all induced peripheral conjugacy classes over the vertices
of a one-edge splitting. The common edge group is a maximal malnormal
cyclic group. -/
namespace WellNestedWordProblem.Geometry.TreeSplitting
open MullerSchupp.GroupTree WellNestedWordProblem.Geometry.CyclicStabilizers
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G V J:Type} [GroupLaw G] {D:Rooted V} (A:Action G V D)

def OneEdge (x y:V) : Prop := ∀v w:V,D.Adj v w →
  ∃t:G,(v=A.act t x ∧ w=A.act t y) ∨ (v=A.act t y ∧ w=A.act t x)

theorem undo_fixed (t g:G) (x:V) (fix:g∈fixes A (A.act t x)) :
    t⁻¹*g*t∈fixes A x := by
  have eq:=(conjugate_fixes A t⁻¹ g x).mpr (by simpa only [inv_inv] using fix)
  simpa only [inv_inv] using eq

theorem no_edge_conjugate {x y:V} (single:OneEdge A x y) {d:G}
    (apart:∀t:G,∀n:Int,n≠0 → t*d^n*t⁻¹∉(fixes A x ⊓ fixes A y:Subgroup G)) : MissesEdges A d := by
  intro n hn v w adj hit
  obtain ⟨t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=single v w adj
  · apply apart t⁻¹ n hn; rw [inv_inv]; exact ⟨undo_fixed A t _ x hit.1,undo_fixed A t _ y hit.2⟩
  · apply apart t⁻¹ n hn; rw [inv_inv]; exact ⟨undo_fixed A t _ x hit.2,undo_fixed A t _ y hit.1⟩

/-- In a single orbit of edges, every nonzero power of the distinguished
cyclic generator fixes precisely the two endpoints of the base edge. -/
theorem edge_power_fix {d:G} {x y:V} (single:OneEdge A x y)
    (edgeGroup:(fixes A x ⊓ fixes A y:Subgroup G)=Subgroup.zpowers d)
    (mal:∀t:G,∀n:Int,n≠0 → t⁻¹*d^n*t∈Subgroup.zpowers d → t∈Subgroup.zpowers d)
    (n:Int) (hn:n≠0) (v:V) : d^n∈fixes A v ↔ v=x ∨ v=y := by
  have base:d^n∈(fixes A x ⊓ fixes A y:Subgroup G):=edgeGroup ▸ ⟨n,rfl⟩
  constructor
  · intro hit
    by_cases eq:v=x
    · exact Or.inl eq
    obtain ⟨w,adj,fw⟩:=fixed_edge_of_two A (d^n) eq hit base.1
    obtain ⟨t,shape⟩:=single v w adj
    have lies:t⁻¹*d^n*t∈(fixes A x ⊓ fixes A y:Subgroup G):=by
      rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨undo_fixed A _ _ _ hit,undo_fixed A _ _ _ fw⟩
      · exact ⟨undo_fixed A _ _ _ fw,undo_fixed A _ _ _ hit⟩
    have fixesBoth:t∈(fixes A x ⊓ fixes A y:Subgroup G):=edgeGroup ▸ mal t n hn (edgeGroup ▸ lies)
    rcases shape with ⟨left,_⟩|⟨right,_⟩
    · exact Or.inl (left.trans fixesBoth.1)
    · exact Or.inr (right.trans fixesBoth.2)
  · rintro (rfl|rfl)
    · exact base.1
    · exact base.2

theorem peripheral_budget [Fintype J] (dirs:J→G) (e k:J) (distinct:e≠k) (x y:V)
    (single:OneEdge A x y) (edgeGroup:(fixes A x ⊓ fixes A y:Subgroup G)=Subgroup.zpowers (dirs e))
    (mal:∀t:G,∀n:Int,n≠0 → t⁻¹*(dirs e)^n*t∈Subgroup.zpowers (dirs e) → t∈Subgroup.zpowers (dirs e))
    (apart:∀i:J,i≠e → ∀t:G,∀n:Int,n≠0 → t*(dirs i)^n*t⁻¹∉(fixes A x ⊓ fixes A y:Subgroup G))
    (lost:∀v:V,A.act (dirs k) v≠v) :
    ∃F:Finset (J×V),F.card≤Fintype.card J ∧
      (∀p∈F,dirs p.1∈fixes A p.2) ∧
      ∀i:J,∀v:V,∀t:G,∀n:Int,n≠0 → t*(dirs i)^n*t⁻¹∈fixes A v → (i,A.act t⁻¹ v)∈F := by
  classical
  let S:Finset J:=(Finset.univ.erase e).erase k
  let R:=S.filter (fun i=>∃v:V,dirs i∈fixes A v)
  let pick (i:J):V:=if h:∃v:V,dirs i∈fixes A v then h.choose else x
  have yes {i:J} (h:∃v:V,dirs i∈fixes A v): dirs i∈fixes A (pick i):=by simp only [pick,dite_eq_left h]; exact h.choose_spec
  let B:=R.image (fun i=>(i,pick i))
  let F:=insert (e,x) (insert (e,y) B)
  have edgeD:dirs e∈(fixes A x ⊓ fixes A y:Subgroup G):=edgeGroup ▸ Subgroup.mem_zpowers (dirs e)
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
    · exact edgeD.1
    rcases Finset.mem_insert.mp h with rfl|b
    · exact edgeD.2
    obtain ⟨i,ir,rfl⟩:=Finset.mem_image.mp b
    exact yes (Finset.mem_filter.mp ir).2
  · intro i v t n hn h
    let w:=A.act t⁻¹ v
    have f:(dirs i)^n∈fixes A w:=(conjugate_fixes A t _ v).mp h
    by_cases eq:i=e
    · subst i; rcases (edge_power_fix A single edgeGroup mal n hn w).mp f with r|r
      · change (e,w)∈F; rw [r]; exact Finset.mem_insert_self ..
      · change (e,w)∈F; rw [r]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    have noedge:=no_edge_conjugate A single (apart i eq)
    have whole:=fixes_of_power A noedge n hn f
    have notk:i≠k:=by rintro rfl; exact lost w whole
    have ir:i∈R:=Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨notk,Finset.mem_erase.mpr ⟨eq,Finset.mem_univ i⟩⟩,w,whole⟩
    have same:pick i=w:=powers_fix_unique A noedge n hn ((fixes A _).zpow_mem (yes ⟨w,whole⟩) n) f
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,ir,Prod.ext rfl same⟩))

/-- In a separating one-edge splitting, each single vertex orbit loses
at least one type. The two incident copies of the edge direction land
in different branches and cannot cancel this strict drop. -/
theorem separating_budget [Fintype J] (dirs:J→G) (e k:J) (distinct:e≠k) (x y:V)
    (single:OneEdge A x y) (edgeGroup:(fixes A x ⊓ fixes A y:Subgroup G)=Subgroup.zpowers (dirs e))
    (mal:∀t:G,∀n:Int,n≠0 → t⁻¹*(dirs e)^n*t∈Subgroup.zpowers (dirs e) → t∈Subgroup.zpowers (dirs e))
    (apart:∀i:J,i≠e → ∀t:G,∀n:Int,n≠0 → t*(dirs i)^n*t⁻¹∉(fixes A x ⊓ fixes A y:Subgroup G))
    (lost:∀v:V,A.act (dirs k) v≠v) (separating:∀t:G,A.act t x≠y) (v:V) :
    ∃F:Finset (J×V),F.card<Fintype.card J ∧
      (∀p∈F,dirs p.1∈fixes A p.2) ∧
      ∀i:J,∀t:G,∀n:Int,n≠0 → t*(dirs i)^n*t⁻¹∈fixes A v → (i,A.act t⁻¹ v)∈F := by
  classical
  obtain ⟨Z,_,living,cover⟩:=peripheral_budget A dirs e k distinct x y single edgeGroup mal apart lost
  let F:=Z.filter (fun p=>∃t:G,A.act t v=p.2)
  have kept {p:J×V} (hp:p∈F):dirs p.1∈fixes A p.2:=living p (Finset.mem_filter.mp hp).1
  have orbit {p:J×V} (hp:p∈F):∃t:G,A.act t v=p.2:=(Finset.mem_filter.mp hp).2
  have different {u w:V} (ou:∃t:G,A.act t v=u) (ow:∃t:G,A.act t v=w)
      (hu:u=x ∨ u=y) (hw:w=x ∨ w=y):u=w := by
    obtain ⟨t,ht⟩:=ou; obtain ⟨s,hs⟩:=ow
    have join (a b:G) (hv:A.act a v=x) (hw:A.act b v=y):False := by
      apply separating (b*a⁻¹)
      rw [act_mul,←hv]; rw [show A.act a⁻¹ (A.act a v)=v by simpa only [inv_inv] using inverse_move A a⁻¹ v,hw]
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
    · rfl
    · exact (join t s ht hs).elim
    · exact (join s t hs ht).elim
    · rfl
  have inject:Set.InjOn Prod.fst (F:Set (J×V)):=by
    rintro ⟨i,u⟩ hu ⟨j,w⟩ hw eq; change i=j at eq; subst j
    apply congrArg (Prod.mk i)
    by_cases ie:i=e
    · subst i
      have loc (p:V) (h:dirs e∈fixes A p):p=x ∨ p=y := (edge_power_fix A single edgeGroup mal (1:Int) one_ne_zero p).mp (by simpa using h)
      exact different (orbit hu) (orbit hw) (loc _ (kept hu)) (loc _ (kept hw))
    · exact powers_fix_unique A (no_edge_conjugate A single (apart i ie)) (1:Int) one_ne_zero (by simpa using kept hu) (by simpa using kept hw)
  have sub:F.image Prod.fst⊆Finset.univ.erase k:=by
    intro i hi; obtain ⟨⟨j,w⟩,hw,rfl⟩:=Finset.mem_image.mp hi
    apply Finset.mem_erase.mpr; refine ⟨?_,Finset.mem_univ _⟩
    intro eq; change j=k at eq; subst j; exact lost w (kept hw)
  refine ⟨F,?_,fun _=>kept,fun i t n hn h=>Finset.mem_filter.mpr ⟨cover i v t n hn h,t⁻¹,rfl⟩⟩
  have card:=Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inject] at card
  have enough:=Finset.card_erase_add_one (Finset.mem_univ k); rw [Finset.card_univ] at enough
  omega

#print axioms separating_budget
#print axioms peripheral_budget
end WellNestedWordProblem.Geometry.TreeSplitting

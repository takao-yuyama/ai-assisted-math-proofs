import WellNestedWordProblem.CubicalGeometry.MedianGrading

/-! Every nondegenerate four-cycle used by the grading of the dual
graph is an actual two-wall cube of the chosen orientations. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open Classical
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

theorem choices_from_difference (a b : Orientation seeds) (S : Finset (Set G)) (diff : a.chosen\b.chosen=↑S) :
    ∀ U, U∈b.chosen ↔ flipChoice a S U := by
  intro U
  have member (V : Set G) : V∈S ↔ V∈a.chosen ∧ V∉b.chosen := by
    change V∈(↑S : Set (Set G)) ↔ _
    rw [←diff]; rfl
  change (_ ↔ (_ ∧ _) ∨ _)
  rw [member,member]
  constructor
  · intro hb
    by_cases ha : U∈a.chosen
    · exact Or.inl ⟨ha,fun h => h.2 hb⟩
    · exact Or.inr ⟨(a.opposite U (b.contained hb)).mpr ha,fun h => (b.opposite U (b.contained hb)).mp h hb⟩
  · rintro (⟨ha,n⟩|⟨ha,n⟩)
    · by_contra no; exact n ⟨ha,no⟩
    · have wu : U∈orbits seeds := by simpa using closed_compl seeds (a.contained ha)
      by_contra no; exact n ((b.opposite U wu).mpr no)

theorem difference_injective (a b c : Orientation seeds) (S : Finset (Set G))
    (ib : a.chosen\b.chosen=↑S) (ic : a.chosen\c.chosen=↑S) : b=c := by
  apply Orientation.ext_chosen; ext U
  exact (choices_from_difference a b S ib U).trans (choices_from_difference a c S ic U).symm

theorem square_opposite_wall_difference {a b c d : Vertices seeds} (ab : (dualGraph seeds).Adj a.val b.val)
    (bd : (dualGraph seeds).Adj b.val d.val) (ac : (dualGraph seeds).Adj a.val c.val)
    (cd : (dualGraph seeds).Adj c.val d.val) (bc : b≠c) (ad : a≠d)
    {U V : Set G} (ub : a.val.chosen\b.val.chosen={U}) (vc : a.val.chosen\c.val.chosen={V}) :
    a.val.chosen\d.val.chosen=(↑({U,V} : Finset (Set G)) : Set (Set G)) := by
  classical
  have base : a.val.chosen\a.val.chosen=(↑(∅ : Finset (Set G)) : Set (Set G)) := by simp
  have db : a.val.chosen\b.val.chosen=(↑({U} : Finset (Set G)) : Set (Set G)) := by simpa using ub
  have dc : a.val.chosen\c.val.chosen=(↑({V} : Finset (Set G)) : Set (Set G)) := by simpa using vc
  have path := bd.reachable.trans cd.symm.reachable
  have short := bd.reachable.dist_triangle_left c.val
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr bd,SimpleGraph.dist_eq_one_iff_adj.mpr cd.symm] at short
  have far := path.one_lt_dist_of_ne_of_not_adj (fun e => bc (Subtype.ext e)) (fun edge => by
    have h1 := adjacent_heights (x:=a) (y:=b) ab
    have h2 := adjacent_heights (x:=a) (y:=c) ac
    have h3 := adjacent_heights (x:=b) (y:=c) edge
    omega)
  have mid : Between b.val d.val c.val := ⟨bd.reachable,cd.symm.reachable,by
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr bd,SimpleGraph.dist_eq_one_iff_adj.mpr cd.symm]; omega⟩
  let S := a.val.chosen\d.val.chosen
  have sub : S⊆({U,V} : Set (Set G)) := by
    intro W h
    by_contra missing
    have hb : W∈b.val.chosen := by
      by_contra nb
      have old : W∈a.val.chosen\b.val.chosen := ⟨h.1,nb⟩
      rw [ub] at old; exact missing (Or.inl old)
    have hc : W∈c.val.chosen := by
      by_contra nc
      have old : W∈a.val.chosen\c.val.chosen := ⟨h.1,nc⟩
      rw [vc] at old; exact missing (Or.inr old)
    exact h.2 (common_of_between mid ⟨hb,hc⟩)
  have missEq {w : Vertices seeds} (neq : d≠w) (Q : Finset (Set G))
      (eq : a.val.chosen\w.val.chosen=↑Q) : S≠↑Q :=
    fun eq' => neq (Subtype.ext (difference_injective _ _ _ Q eq' eq))
  have no0 := missEq ad.symm ∅ base
  have noU := missEq (fun eq => bd.ne (congrArg Subtype.val eq.symm)) {U} db
  have noV := missEq (fun eq => cd.ne (congrArg Subtype.val eq.symm)) {V} dc
  change S=_
  have force (i j : Set G) (ex : S≠↑({j}:Finset (Set G))) (ij : ∀w∈S,w=i ∨ w=j) : i∈S := by
    by_contra no
    by_cases inside : j∈S
    · apply ex; ext w
      simpa using (show w∈S ↔ w=j from ⟨fun hw => (ij w hw).resolve_left (fun e => no (e ▸ hw)),fun e => e ▸ inside⟩)
    · apply no0; ext w
      simp only [Finset.coe_empty,Set.mem_empty_iff_false,iff_false]
      intro hw
      exact (ij w hw).elim (fun e => no (e ▸ hw)) (fun e => inside (e ▸ hw))
  have memU := force U V noV (fun w hw => sub hw)
  have memV := force V U noU (fun w hw => (sub hw).symm)
  ext w
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨fun hw => sub hw,fun h => h.elim (fun e => e ▸ memU) (fun e => e ▸ memV)⟩

theorem square_opposite_vertex_unique {a b c d d' : Vertices seeds}
    (ab : (dualGraph seeds).Adj a.val b.val) (ac : (dualGraph seeds).Adj a.val c.val) (bc : b≠c)
    (bd : (dualGraph seeds).Adj b.val d.val) (cd : (dualGraph seeds).Adj c.val d.val) (ad : a≠d)
    (bd' : (dualGraph seeds).Adj b.val d'.val) (cd' : (dualGraph seeds).Adj c.val d'.val) (ad' : a≠d') : d=d' := by
  classical
  obtain ⟨U,sidesB,backB⟩ := ab
  obtain ⟨V,sidesC,backC⟩ := ac
  have first := square_opposite_wall_difference ⟨U,sidesB,backB⟩ bd ⟨V,sidesC,backC⟩ cd bc ad sidesB sidesC
  have last := square_opposite_wall_difference ⟨U,sidesB,backB⟩ bd' ⟨V,sidesC,backC⟩ cd' bc ad' sidesB sidesC
  exact Subtype.ext (difference_injective _ _ _ {U,V} first last)

theorem actual_square {a b c d : Vertices seeds} (ab : (dualGraph seeds).Adj a.val b.val)
    (bd : (dualGraph seeds).Adj b.val d.val) (ac : (dualGraph seeds).Adj a.val c.val)
    (cd : (dualGraph seeds).Adj c.val d.val) (bc : b≠c) (ad : a≠d) :
    IsDualCube {a.val,b.val,c.val,d.val} := by
  classical
  obtain ⟨U,ub,revB⟩ := ab
  obtain ⟨V,vc,revC⟩ := ac
  have base : a.val.chosen\a.val.chosen=(↑(∅ : Finset (Set G)) : Set (Set G)) := by simp
  have db : a.val.chosen\b.val.chosen=(↑({U} : Finset (Set G)) : Set (Set G)) := by simpa using ub
  have dc : a.val.chosen\c.val.chosen=(↑({V} : Finset (Set G)) : Set (Set G)) := by simpa using vc
  have srcU : U∈a.val.chosen := (show U∈a.val.chosen\b.val.chosen from ub.symm ▸ Set.mem_singleton U).1
  have srcV : V∈a.val.chosen := (show V∈a.val.chosen\c.val.chosen from vc.symm ▸ Set.mem_singleton V).1
  have ab' : (dualGraph seeds).Adj a.val b.val := ⟨U,ub,revB⟩
  have ac' : (dualGraph seeds).Adj a.val c.val := ⟨V,vc,revC⟩
  have both := square_opposite_wall_difference ab' bd ac' cd bc ad ub vc
  refine ⟨a.val,by simp,{U,V},by simpa using And.intro srcU srcV,?_,?_⟩
  · intro J subJ
    have restrict (w : Set G) (h : w∈J) : w=U ∨ w=V := by simpa using subJ h
    by_cases u : U∈J <;> by_cases v : V∈J
    · have eq : J={U,V} := Finset.Subset.antisymm subJ (by
        intro w hw
        rcases (show w=U ∨ w=V by simpa using hw) with rfl|rfl <;> assumption)
      exact ⟨d.val,by simp,eq ▸ choices_from_difference _ _ _ both⟩
    · have eq : J={U} := by
        apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr u)
        intro w hw
        exact Finset.mem_singleton.mpr ((restrict w hw).resolve_right (fun e => v (e ▸ hw)))
      exact ⟨b.val,by simp,eq ▸ choices_from_difference _ _ _ db⟩
    · have eq : J={V} := by
        apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr v)
        intro w hw
        exact Finset.mem_singleton.mpr ((restrict w hw).resolve_left (fun e => u (e ▸ hw)))
      exact ⟨c.val,by simp,eq ▸ choices_from_difference _ _ _ dc⟩
    · have eq : J=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw =>
        (restrict w hw).elim (fun e => u (e ▸ hw)) (fun e => v (e ▸ hw)))
      exact ⟨a.val,by simp,eq ▸ choices_from_difference _ _ _ base⟩
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨∅,Finset.empty_subset _,choices_from_difference _ _ _ base⟩
    · exact ⟨{U},by simp,choices_from_difference _ _ _ db⟩
    · exact ⟨{V},by simp,choices_from_difference _ _ _ dc⟩
    · exact ⟨{U,V},Finset.Subset.refl _,choices_from_difference _ _ _ both⟩

#print axioms actual_square
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPathNormalization
import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicCompletionKernel
import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedIntrinsicCompletionCovers

/-! Two boundary charts can have ambient commuting labels
with no common corner in the boundary. Adding such relations
does not change the boundary loop group or the completion
test, with return labels mapped into the enlarged Artin group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section

variable {L U : Type} {E F : L → L → Prop}
variable (X : Local E U) (Y : Local F U)
variable (inc : ∀ a b,E a b → F a b)
variable (same : ∀ a x y,X.edge a x y ↔ Y.edge a x y)
variable (corners : ∀ (d e : L × Bool) {x y z : U},
    step X d.2 d.1 x y → step X e.2 e.1 y z → ArtinWords.link F d.1 e.1 → ArtinWords.link E d.1 e.1)

include corners in
theorem new_swaps_keep_original_path_and_value {u v : Word L} (swaps : Swaps F u v)
    {x y : U} (path : Reads X x u y) :
    Reads X x v y ∧ eval E u=eval E v := by
  induction swaps generalizing x y with
  | refl => exact ⟨path,rfl⟩
  | cons d _ ih =>
    cases path with
    | cons _ s tail =>
      obtain ⟨tail,eq⟩ := ih tail
      exact ⟨.cons d s tail,by rw [cons_eval,cons_eval,eq]⟩
  | swap d e w relation =>
    cases path with
    | cons _ xy rest =>
      cases rest with
      | cons _ yz tail =>
        have safe := corners d e xy yz relation
        obtain ⟨_,first,last⟩ := square_move X d e safe xy yz
        exact ⟨.cons e first (.cons d last tail),swaps_eval E (.swap d e w safe)⟩
  | trans _ _ h k =>
    obtain ⟨inter,first⟩ := h path
    obtain ⟨finish,last⟩ := k inter
    exact ⟨finish,first.trans last⟩

include corners in
theorem new_shortest_keeps_original_path_and_value {x y : U} {w : Word L} (path : Reads X x w y) :
    ∃ u : Word L, Minimal F u ∧ Reads X x u y ∧ eval E u=eval E w := by
  induction path with
  | nil => exact ⟨[],fun _ _=>Nat.zero_le _,.nil _,rfl⟩
  | @cons x y z d w xy tail ih =>
    obtain ⟨v,mv,read,ev⟩ := ih
    rcases prepend_shortest (E:=F) d v mv with minimal|⟨u,moves,mu⟩
    · exact ⟨d::v,minimal,.cons d xy read,by rw [cons_eval,cons_eval,ev]⟩
    · obtain ⟨short,eq⟩ := new_swaps_keep_original_path_and_value X corners moves read
      cases short with
      | cons _ yz rest =>
        obtain rfl:=back X xy yz
        refine ⟨u,mu,rest,?_⟩
        rw [cons_eval,←ev,eq,cons_eval,signed_inv,mul_inv_cancel_left]

private theorem append_reads {x y z : U} {w v : Word L} (p : Reads X x w y) (q : Reads X y v z) :
    Reads X x (w++v) z := by
  induction p with
  | nil => exact q
  | cons d e _ ih => exact .cons d e (ih q)

private theorem paths_can_be_read_as_words {x y : U} {g : Artin E} (path : Path X x g y) :
    ∃ w : Word L, Reads X x w y ∧ eval E w=g := by
  induction path with
  | nil => exact ⟨[],.nil _,nil_eval _⟩
  | @plus u v g a _ ed ih =>
    obtain ⟨w,read,eq⟩ := ih
    refine ⟨w++[(a,true)],append_reads X read (.cons (a,true) ed (.nil _)),?_⟩
    simp only [app_eval,cons_eval,nil_eval,eq,mul_one]
    rfl
  | @minus u v g a _ ed ih =>
    obtain ⟨w,read,eq⟩ := ih
    refine ⟨w++[(a,false)],append_reads X read (.cons (a,false) ed (.nil _)),?_⟩
    simp only [app_eval,cons_eval,nil_eval,eq,mul_one]
    rfl

theorem expanded_relation_reads_word (w : Word L) :
    Artin.reindex id inc (eval E w)=eval F w := by
  induction w with
  | nil => simp only [nil_eval,map_one]
  | cons a w ih =>
    obtain ⟨l,sign⟩ := a
    rw [cons_eval,cons_eval,map_mul,ih]
    cases sign
    · change Artin.reindex id inc ((gen E l)⁻¹)*eval F w=(gen F l)⁻¹*eval F w
      rw [map_inv,Artin.reindex_gen]
      rfl
    · exact congrArg (fun t=>t*eval F w) (Artin.reindex_gen id inc l)

include inc corners in
theorem expanded_relation_is_faithful_on_paths {x y : U} {g : Artin E}
    (path : Path X x g y) (killed : Artin.reindex id inc g=1) : g=1 := by
  obtain ⟨w,reads,eq⟩ := paths_can_be_read_as_words X path
  obtain ⟨u,minimal,_,read⟩ := new_shortest_keeps_original_path_and_value X corners reads
  have newVal : eval F u=1 := by
    rw [←expanded_relation_reads_word inc,read,eq,killed]
  have len : u.length ≤ 0 := minimal [] (by rw [newVal,nil_eval])
  have empty : u=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
  rw [←eq,←read,empty,nil_eval]

include same in
theorem expanded_relation_path {x y : U} {g : Artin E} (h : Path X x g y) :
    Path Y x (Artin.reindex id inc g) y :=
  reindexed_local_path X Y id inc id (fun a x y=>(same a x y).mp) h

include same in
theorem expanded_relation_has_path_preimage {x y : U} {g : Artin F} (h : Path Y x g y) :
    ∃ u : Artin E, Path X x u y ∧ Artin.reindex id inc u=g := by
  induction h with
  | nil => exact ⟨1,.nil _,map_one _⟩
  | @plus u v g a _ edge ih =>
    obtain ⟨z,walk,read⟩ := ih
    exact ⟨z*gen E a,walk.plus a ((same a u v).mpr edge),by rw [map_mul,read,Artin.reindex_gen];rfl⟩
  | @minus u v g a _ edge ih =>
    obtain ⟨z,walk,read⟩ := ih
    exact ⟨z*(gen E a)⁻¹,walk.minus a ((same a v u).mpr edge),by rw [map_mul,map_inv,read,Artin.reindex_gen];rfl⟩

include same corners in
def expandedRelationLoopEquiv (o : U) : loops X o≃*loops Y o := by
  let hom : loops X o→*loops Y o :=
    ((Artin.reindex id inc).comp (loops X o).subtype).codRestrict _ (fun g=>expanded_relation_path X Y inc same g.property)
  have faith : Function.Injective hom := by
    apply (injective_iff_map_eq_one hom).mpr
    intro x hx
    exact Subtype.ext (expanded_relation_is_faithful_on_paths X inc corners x.property (congrArg Subtype.val hx))
  have onto : Function.Surjective hom := by
    intro y
    obtain ⟨u,h,read⟩ := expanded_relation_has_path_preimage X Y inc same y.property
    exact ⟨⟨u,h⟩,Subtype.ext read⟩
  exact MulEquiv.ofBijective hom ⟨faith,onto⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.expandedRelationLoopEquiv

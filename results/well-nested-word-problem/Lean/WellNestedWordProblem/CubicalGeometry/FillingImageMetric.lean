import WellNestedWordProblem.CubicalGeometry.FillingSpelledGeodesics

/-! The projected relative alphabet and its exact word metric. After a
peripherally finite filling the alphabet is finite, so its metric is
an ordinary finite generating word metric for the quotient. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G J T I : Type} [GroupLaw G] [GroupLaw J] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

theorem short_letter (x y : G) (close : (electricDistance m P).d x y≤1) :
    ∃ a : Letter P, Small m a ∧ a.value=x⁻¹*y := by
  rcases short_raw m P close with h|⟨u,hx,hy⟩
  · exact ⟨.ordinary (x⁻¹*y),h,rfl⟩
  · exact ⟨.peripheral u.label ⟨_,same_carrier hx hy⟩,trivial,rfl⟩

theorem electric_word (m : Marking ev) (P : I → Subgroup G) (g : G) :
    ∃w : List (Letter P), read w=g ∧ Straight m w := by
  obtain ⟨a,src,dst,len⟩ := electric_geodesic m P 1 g
  have lift (n : Nat) (hn : n≤a.n) : ∃w : List (Letter P), read w=a.v n ∧ w.length=n ∧ ∀t∈w,Small m t := by
    induction n with
    | zero => exact ⟨[],src.symm,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨w,val,size,small⟩ := ih (by omega)
      obtain ⟨t,ht,eq⟩ := short_letter (a.v n) (a.v (n+1)) (m:=m) (P:=P) (by rw [a.iso _ _ (by omega) hn]; omega)
      refine ⟨w++[t],by simp [val,eq],by simp [size],?_⟩
      intro z hz
      rcases List.mem_append.mp hz with hw|hs
      · exact small z hw
      · exact List.mem_singleton.mp hs ▸ ht
  obtain ⟨w,val,size,all_⟩ := lift a.n le_rfl
  exact ⟨w,val.trans dst,all_,by rw [val.trans dst,size]; exact len.symm⟩

def projected (π : G→*J) (w : List (Letter P)) : List J := w.map (fun a => π a.value)

theorem projected_prod (π : G→*J) (w : List (Letter P)) : (projected π w).prod=π (read w) := by
  induction w with | nil => simp [projected] | cons a w ih => simpa only [projected,List.map_cons,List.prod_cons,read_cons,map_mul] using congrArg (π a.value*·) ih

def generators (m : Marking ev) (P : I → Subgroup G) (π : G→*J) : Set J :=
  {v | ∃a : Letter P,Small m a ∧ π a.value=v}

theorem unit_small (m : Marking ev) (t : T) : m.norm.len (ev t)≤1 := by
  have e := m.read_le [t]
  change m.norm.len (ev t*1)≤1 at e
  simpa using e

theorem generators_finite [Fintype I] (m : Marking ev) (P : I → Subgroup G) (π : G→*J)
    (fin : ∀i, Finite ((π.comp (P i).subtype).range)) : (generators m P π).Finite := by
  classical
  have ordinary : {h:G | m.norm.len h≤1}.Finite := by
    apply (MullerSchupp.Treewidth.finiteBall m 1 1).finite_toSet.subset
    intro h small
    have e : MullerSchupp.CenterGeometry.dist m.norm 1 ((1:G)*h)=m.norm.len h := MullerSchupp.CenterGeometry.dist_offset .. 
    apply MullerSchupp.Treewidth.contains_ball
    simpa only [one_mul] using e.le.trans small
  let _ := fin
  have full := (ordinary.image π).union (Set.finite_iUnion (fun i : I => Set.toFinite (((π.comp (P i).subtype).range : Subgroup J) : Set J)))
  apply full.subset
  rintro _ ⟨a,ha,rfl⟩
  cases a with
  | ordinary x => exact Or.inl ⟨x,ha,rfl⟩
  | peripheral i x => exact Or.inr (Set.mem_iUnion.mpr ⟨i,⟨x,rfl⟩⟩)

theorem project_alphabet (m : Marking ev) (P : I → Subgroup G) (π : G→*J) (w : List (Letter P))
    (small : ∀a∈w,Small m a) :
    ∃v : List (generators m P π), v.map Subtype.val=projected π w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a r ih =>
    obtain ⟨v,eq⟩ := ih (fun t ht => small t (List.mem_cons_of_mem _ ht))
    exact ⟨⟨π a.value,a,small _ List.mem_cons_self,rfl⟩::v,congrArg (_::·) eq⟩

theorem lift_alphabet (m : Marking ev) (P : I → Subgroup G) (π : G→*J) (v : List (generators m P π)) :
    ∃w : List (Letter P), projected π w=v.map Subtype.val ∧ ∀a∈w,Small m a := by
  induction v with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x r ih =>
    obtain ⟨a,h,eq⟩ := x.property
    obtain ⟨w,hw,sw⟩ := ih
    exact ⟨a::w,by simp [projected,eq,←hw],by simpa [h] using sw⟩

theorem group_read {U : Type} (f : U→J) (w : List U) : MullerSchupp.GrammarDifferences.read f w=(w.map f).prod := by
  induction w with | nil => rfl | cons t w ih => exact congrArg (f t*·) ih

noncomputable def imageMarking [Fintype I] (m : Marking ev) (P : I → Subgroup G) (π : G→*J)
    (onto : Function.Surjective π) (fin : ∀i, Finite ((π.comp (P i).subtype).range)) :
    Marking (Subtype.val : generators m P π → J) := by
  classical
  have _ := (generators_finite m P π fin).fintype
  refine ⟨Finset.univ.toList,by simp,?_,?_⟩
  · intro a
    obtain ⟨r,h,eq⟩ := a.property
    have inside : a.val⁻¹∈generators m P π := by
      rw [←eq]
      cases r with
      | ordinary x =>
        exact ⟨.ordinary x⁻¹,(m.norm.inverse x).le.trans h,map_inv π x⟩
      | peripheral i x => exact ⟨.peripheral i x⁻¹,trivial,map_inv π (x:G)⟩
    exact ⟨⟨_,inside⟩,rfl⟩
  · intro y
    obtain ⟨g,rfl⟩ := onto y
    obtain ⟨w,eq,h⟩ := electric_word m P g
    obtain ⟨v,proj⟩ := project_alphabet m P π w h.1
    exact ⟨v,by rw [group_read,proj,projected_prod,eq]⟩

theorem image_contract (m : Marking ev) (P : I → Subgroup G) (π : G→*J)
    (v : Marking (Subtype.val : generators m P π → J)) (x y : G) :
    (wordDistance v).d (π x) (π y)≤(electricDistance m P).d x y := by
  obtain ⟨w,eq,h⟩ := electric_word m P (x⁻¹*y)
  obtain ⟨r,values⟩ := project_alphabet m P π w h.1
  have norm := v.read_le r
  rw [group_read,values,projected_prod,eq,map_mul,map_inv] at norm
  have size := congrArg List.length values
  simp [projected] at size
  have orig := h.2
  rw [eq,cut_displacement] at orig
  exact norm.trans (size.trans orig.symm).le

#print axioms imageMarking
#print axioms image_contract
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

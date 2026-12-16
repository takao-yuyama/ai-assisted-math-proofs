import WNGeometryAmalgamExtension

/-! A shortest mixed word has a reduced middle. Only its first and last
pair need to be discarded to get the cyclic word condition. -/
namespace WellNestedWordProblem.Geometry.Amalgam
variable {G : Type} [Group G]

private theorem occurrence {α : Type*} {w : List α} (v : α) (h : v∈w) : ∃l r,w=l++v::r := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],w,rfl⟩
    · obtain ⟨l,r,e⟩ := ih h; exact ⟨x::l,r,by simp [e]⟩

private theorem last_pair {α : Type*} (w:List α) (h:w≠[]) : ∃l x,w=l++[x] := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    by_cases v : w=[]
    · exact ⟨[],x,by simp [v]⟩
    · obtain ⟨l,y,e⟩ := ih v; exact ⟨x::l,y,by simp [e]⟩

/-- Any element of the supremum has two end pairs and a middle in which
every H member lies outside K and every K member lies outside H. -/
theorem reduced_middle (H K : Subgroup G) {g:G} (hg : g∈H⊔K) :
    ∃ (p q : K×H) (w : List (K×H)), written K H K.subtype H.subtype (p::(w++[q]))=g ∧
      ∀ v∈w, v.1.val∉H ∧ v.2.val∉K := by
  classical
  let amb := written K H K.subtype H.subtype
  have ex : ∃n,∃s,amb s=g ∧ s.length=n := by
    obtain ⟨w,hw⟩ := spelling H K g hg; exact ⟨_,w,hw,rfl⟩
  obtain ⟨s,eq,size⟩ := Nat.find_spec ex
  have least (v) (e:amb v=g) : s.length≤v.length := by
    rw [size]; exact Nat.find_min' ex ⟨v,e,rfl⟩
  rcases s with _|⟨p,tail⟩
  · exact ⟨(1,1),(1,1),[],by simpa [amb] using eq,by simp⟩
  by_cases empty : tail=[]
  · subst tail
    exact ⟨p,(1,1),[],by simpa [amb] using eq,by simp⟩
  obtain ⟨w,q,form⟩ := last_pair tail empty
  subst tail
  refine ⟨p,q,w,eq,?_⟩
  intro v hv
  obtain ⟨l,r,ew⟩ := occurrence v hv
  subst w
  constructor
  · intro h
    obtain ⟨u,a,el⟩ := last_pair (p::l) (by simp)
    let v' : H := ⟨v.1.val,h⟩
    let ex : K×H := (a.1,a.2*v'*v.2)
    let rem := r++[q]
    have word : p::((l++v::r)++[q]) = u++a::v::rem := by
      calc _ = (p::l)++v::(r++[q]) := by simp [List.append_assoc]
           _ = _ := by rw [el]; simp [rem]
    have keep : amb (u++ex::rem)=g := by
      rw [←eq,word]; simp [amb,ex,v',mul_assoc]
    have hsmall := least _ keep
    rw [word] at hsmall
    simp at hsmall
  · intro h
    obtain ⟨b,z,er⟩ := List.exists_cons_of_ne_nil (show r++[q]≠[] by simp)
    let u := p::l
    let v' : K := ⟨v.2.val,h⟩
    let ex : K×H := (v.1*v'*b.1,b.2)
    have word : p::((l++v::r)++[q])=u++v::b::z := by
      calc _ = (p::l)++v::(r++[q]) := by simp [List.append_assoc]
           _ = _ := by rw [er]
    have keep : amb (u++ex::z)=g := by
      rw [←eq,word]; simp [amb,ex,v',mul_assoc]
    have hsmall := least _ keep
    rw [word] at hsmall
    simp at hsmall

#print axioms reduced_middle
end WellNestedWordProblem.Geometry.Amalgam

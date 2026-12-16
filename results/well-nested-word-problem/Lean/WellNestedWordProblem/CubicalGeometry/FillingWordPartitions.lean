import WellNestedWordProblem.CubicalGeometry.FillingPolygonLift

/-! A partitioned exterior word, including empty factors. An edit
of a single letter belongs to exactly one nonempty factor. The
pressures on the number of geodesic sides add over these factors. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {X A : Type}

inductive Partition (R : A→List X→Prop) : List A→List X→Prop where
  | nil : Partition R [] []
  | cons {a s w v} : R a w → Partition R s v → Partition R (a::s) (w++v)

theorem Partition.mono {R S : A→List X→Prop} {s w} (h : Partition R s w) (weaken : ∀a u,R a u → S a u) :
    Partition S s w := by
  induction h with
  | nil => exact .nil
  | cons part _ ih => exact .cons (weaken _ _ part) ih

private theorem location {v w l r : List X} {a : X} (eq : v++w=l++a::r) :
    (∃t,l=v++t ∧ w=t++a::r) ∨ (∃t,v=l++a::t ∧ r=t++w) := by
  rcases List.append_eq_append_iff.mp eq with before|⟨t,e,rest⟩
  · exact Or.inl before
  cases t with
  | nil => exact Or.inl ⟨[],by simpa using e.symm,by simpa using rest.symm⟩
  | cons x t =>
    have both : a=x ∧ r=t++w := List.cons.inj rest
    exact Or.inr ⟨t,both.1 ▸ e,both.2⟩

theorem Partition.edit {R S : A→List X→Prop} (weaken : ∀a u,R a u → S a u) (x y : X)
    (allow : ∀a l r,R a (l++x::r) → S a (l++y::r)) {s w} (parts : Partition R s w) :
    ∀l r,w=l++x::r → Partition S s (l++y::r) := by
  induction parts with
  | nil => intro l r eq; simp at eq
  | @cons a s w v first rest ih =>
    intro l r eq
    rcases location eq with ⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
    · simpa using Partition.cons (weaken _ _ first) (ih t r rfl)
    · simpa using Partition.cons (allow a l t first) (rest.mono weaken)

variable {G T I : Type} [Group G] {P : I→Subgroup G}

theorem Partition.rewrite {R S : A→List (Letter P)→Prop}
    (prepare : ∀a w,R a w → ∃v,S a v ∧ read v=read w) {s w} (h : Partition R s w) :
    ∃v,Partition S s v ∧ read v=read w := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons first _ ih =>
    obtain ⟨u,hu,eu⟩ := prepare _ _ first
    obtain ⟨v,hv,ev⟩ := ih
    exact ⟨u++v,.cons hu hv,by rw [read_append,read_append,eu,ev]⟩

theorem Partition.split_cost {R : A→List X→Prop} (cost : A→Nat) (S : List X→Prop)
    (split_ : ∀a w,R a w → ∃v : List (List X),v.flatten=w ∧ v.length≤cost a ∧ ∀u∈v,S u)
    {s w} (h : Partition R s w) :
    ∃v : List (List X),v.flatten=w ∧ v.length≤(s.map cost).sum ∧ ∀u∈v,S u := by
  induction h with
  | nil => exact ⟨[],rfl,le_rfl,by simp⟩
  | cons first _ ih =>
    obtain ⟨u,hu,cu,su⟩ := split_ _ _ first
    obtain ⟨v,hv,cv,sv⟩ := ih
    refine ⟨u++v,by simp [hu,hv],by simpa only [List.length_append,List.map_cons,List.sum_cons] using Nat.add_le_add cu cv,?_⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (su a) (sv a)

#print axioms Partition.edit
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

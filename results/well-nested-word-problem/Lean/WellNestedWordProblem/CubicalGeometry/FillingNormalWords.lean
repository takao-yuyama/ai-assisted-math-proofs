import WellNestedWordProblem.CubicalGeometry.TaggedCosets

/-! Algebraic hole number in a peripheral filling. A minimal factorization
in the normal closure cannot use the same translated peripheral twice.
The intervening factors can be conjugated, so adjacency is unnecessary. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

structure Hole (P : I → Subgroup G) (N : (i : I) → Subgroup (P i)) where
  i : I
  r : G
  h : N i

namespace Hole
def tag (a : Hole P N) : Coset P := representative P a.i a.r
def effect (a : Hole P N) : G := a.r * (a.h.val.val) * a.r⁻¹
def move (g : G) (a : Hole P N) : Hole P N := {a with r := g*a.r}
def flip (a : Hole P N) : Hole P N := {a with h := a.h⁻¹}

@[simp] theorem effect_move (g : G) (a : Hole P N) : (a.move g).effect=g*a.effect*g⁻¹ := by
  simp [move,effect,mul_assoc]
@[simp] theorem effect_flip (a : Hole P N) : a.flip.effect=a.effect⁻¹ := by
  simp [flip,effect,mul_assoc]

theorem common [∀i,(N i).Normal] (a b : Hole P N) (same : a.tag=b.tag) :
    ∃ c : Hole P N, c.tag=a.tag ∧ c.effect=a.effect*b.effect := by
  cases a with | mk i r h =>
  cases b with | mk j s k =>
  obtain rfl : i=j := congrArg Coset.label same
  have eq : (QuotientGroup.mk r : G ⧸ P i) = QuotientGroup.mk s := coset_mk_inj P i same
  let t : P i := ⟨r⁻¹*s,QuotientGroup.eq.mp eq⟩
  let z : N i := ⟨t*k.val*t⁻¹,Subgroup.Normal.conj_mem inferInstance _ k.property _⟩
  refine ⟨⟨i,r,h*z⟩,rfl,?_⟩
  change r*((h.val:G)*((r⁻¹*s)*(k.val:G)*(r⁻¹*s)⁻¹))*r⁻¹=(r*(h.val:G)*r⁻¹)*(s*(k.val:G)*s⁻¹)
  group
end Hole

def product (s : List (Hole P N)) : G := (s.map Hole.effect).prod

@[simp] theorem product_append (s t : List (Hole P N)) : product (s++t) = product s * product t := by
  simp [product]
@[simp] theorem product_cons (a : Hole P N) (s : List (Hole P N)) : product (a::s)=a.effect*product s := rfl
@[simp] theorem product_nil : product ([] : List (Hole P N))=1 := rfl
@[simp] theorem product_shift (g : G) (s : List (Hole P N)) : product (s.map (Hole.move g))=g*product s*g⁻¹ := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih,mul_assoc]

def relations (P : I → Subgroup G) (N : (i : I) → Subgroup (P i)) : Set G :=
  {g | ∃ i, ∃h : N i, (h.val:G)=g}

theorem in_kernel_iff (g : G) : g∈Subgroup.normalClosure (relations P N) ↔ ∃s,product (P:=P) (N:=N) s=g := by
  classical
  let H : Subgroup G := {
    carrier := {g | ∃ s : List (Hole P N), product s=g}
    one_mem' := ⟨[],rfl⟩
    mul_mem' := by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s++t,product_append _ _⟩
    inv_mem' := by
      rintro _ ⟨s,rfl⟩
      refine ⟨s.reverse.map Hole.flip,?_⟩
      induction s with
      | nil => simp
      | cons a s ih =>
        simp only [List.reverse_cons,List.map_append,List.map_singleton,product_append,product_cons,product_nil,
          mul_one,Hole.effect_flip,mul_inv_rev,ih] }
  have norm : H.Normal := ⟨by
    rintro _ ⟨s,rfl⟩ t
    exact ⟨s.map (Hole.move t),product_shift _ _⟩⟩
  constructor
  · apply (Subgroup.normalClosure_le_normal (N:=H) ?_ : Subgroup.normalClosure _ ≤ H)
    rintro _ ⟨i,h,rfl⟩
    exact ⟨[⟨i,1,h⟩],by simp [Hole.effect]⟩
  · rintro ⟨s,rfl⟩
    induction s with
    | nil => exact (Subgroup.normalClosure _).one_mem
    | cons a s ih =>
      have base : (a.h.val:G)∈Subgroup.normalClosure (relations P N) :=
        Subgroup.subset_normalClosure ⟨a.i,a.h,rfl⟩
      exact (Subgroup.normalClosure _).mul_mem
        (Subgroup.Normal.conj_mem inferInstance _ base _) ih

theorem shorten [∀i,(N i).Normal] (l m r : List (Hole P N)) (a b : Hole P N) (eq : a.tag=b.tag) :
    ∃ t : List (Hole P N), product t=product (l++a::(m++b::r)) ∧ t.length+1=(l++a::(m++b::r)).length := by
  obtain ⟨c,_,he⟩ := a.common b eq
  refine ⟨l++c::(m.map (Hole.move b.effect⁻¹)++r),?_,?_⟩
  · simp [he,mul_assoc]
  · simp; omega

structure Minimal (g : G) (s : List (Hole P N)) : Prop where
  equals : product s = g
  least : ∀t : List (Hole P N), product t=g → s.length≤t.length

theorem minimal (g : G) (h : g∈Subgroup.normalClosure (relations P N)) : ∃s : List (Hole P N), Minimal g s := by
  classical
  obtain ⟨s,eq⟩ := (in_kernel_iff g).mp h
  let E n := ∃t : List (Hole P N), product t=g ∧ t.length=n
  have some_ : ∃n,E n := ⟨_,s,eq,rfl⟩
  obtain ⟨t,eq',len⟩ := Nat.find_spec some_
  exact ⟨t,eq',fun q hq => len ▸ Nat.find_min' some_ ⟨q,hq,rfl⟩⟩

theorem Minimal.reduced [∀i,(N i).Normal] {g : G} {s : List (Hole P N)} (min_ : Minimal g s) :
    (∀a∈s,a.effect≠1) ∧ (s.map Hole.tag).Nodup := by
  classical
  have diff (l m r : List (Hole P N)) (a b : Hole P N) (eq : s=l++a::(m++b::r)) : a.tag≠b.tag := by
    intro same
    obtain ⟨t,prod,len⟩ := shorten l m r a b same
    rw [←eq] at prod len
    have := min_.least t (prod.trans min_.equals)
    omega
  constructor
  · intro a mem one
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp mem
    have cap := min_.least (l++r) (by rw [←min_.equals,eq]; simp [one])
    rw [eq] at cap; simp at cap
  · have go (l t : List (Hole P N)) (eq : s=l++t) : (t.map Hole.tag).Nodup := by
      induction t generalizing l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih (l++[a]) (by simpa using eq)⟩
        intro h
        obtain ⟨b,hb,be⟩ := List.mem_map.mp h
        obtain ⟨m,r,shape⟩ := List.mem_iff_append.mp hb
        exact diff l m r a b (by rwa [←shape]) be.symm
    exact go [] s (by simp)

#print axioms Minimal.reduced
#print axioms in_kernel_iff
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

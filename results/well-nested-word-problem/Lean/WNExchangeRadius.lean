import WNExchangeWord

/-! Positive and inverse spellings in a common grammar alphabet. The
record's coefficient budget can use the shortest symmetric spelling radius. -/
namespace WellNestedWordProblem.Exchange.Radius
open WellNestedWordProblem.Exchange.Word
variable {G T : Type} [Group G]

def Radius (e : T→G) (d : Nat) (g : G) :=
  ∃ u v : List T, u.length≤d ∧ v.length≤d ∧ value e u=g ∧ value e v=g⁻¹

protected theorem Radius.mono {e : T→G} {a b : Nat} {g : G} (h : Radius e a g) (le : a≤b) : Radius e b g := by
  obtain ⟨u,v,lu,lv,hu,hv⟩ := h; exact ⟨u,v,lu.trans le,lv.trans le,hu,hv⟩
protected theorem Radius.one (e : T→G) : Radius e 0 1 := ⟨[],[],le_rfl,le_rfl,rfl,by simp [value]⟩
protected theorem Radius.inv {e : T→G} {d : Nat} {g : G} (h : Radius e d g) : Radius e d g⁻¹ := by
  obtain ⟨u,v,lu,lv,hu,hv⟩ := h; exact ⟨v,u,lv,lu,hv,by simpa using hu⟩
protected theorem Radius.mul {e : T→G} {a b : Nat} {g h : G} (gx : Radius e a g) (hx : Radius e b h) : Radius e (a+b) (g*h) := by
  obtain ⟨u,U,pu,pU,ru,rU⟩ := gx; obtain ⟨v,V,pv,pV,rv,rV⟩ := hx
  exact ⟨u++v,V++U,by simp; omega,by simp; omega,by simp [ru,rv],by simp [rU,rV]⟩

theorem product {e : T→G} {I : Type} (xs : List I) (f : I→G) (r : I→Nat) (h : ∀ i∈xs, Radius e (r i) (f i)) :
    Radius e (xs.map r).sum (xs.map f).prod := by
  induction xs with
  | nil => exact Radius.one e
  | cons j js ih => exact (h j (by simp)).mul (ih (fun i hi => h i (by simp [hi])))

protected theorem Radius.padded {e : T→G} {d : Nat} {g : G} (h : Radius e d g) (mark : T) (one : e mark=1) :
    ∃ u v : List T, u.length=d ∧ v.length=d ∧ value e u=g ∧ value e v=g⁻¹ := by
  obtain ⟨u,v,lu,lv,hu,hv⟩ := h
  let pad (q : List T) := q ++ List.replicate (d-q.length) mark
  refine ⟨pad u,pad v,by simp [pad]; omega,by simp [pad]; omega,?_,?_⟩
  · simpa [pad,WellNestedWordProblem.Exchange.Word.value,one] using hu
  · simpa [pad,WellNestedWordProblem.Exchange.Word.value,one] using hv

structure Generating (e : T→G) : Prop where
  represents : ∀ g, ∃ u, value e u = g
  inverses : ∀ t, ∃ s, e s=(e t)⁻¹

protected theorem Generating.finite {e : T→G} (gen : Generating e) (g : G) : ∃ d, Radius e d g := by
  obtain ⟨u,hu⟩ := gen.represents g; obtain ⟨v,hv⟩ := gen.represents g⁻¹
  exact ⟨u.length+v.length,u,v,by omega,by omega,hu,hv⟩

noncomputable def norm {e : T→G} (gen : Generating e) (g : G) := by
  classical exact Nat.find (gen.finite g)

theorem has_norm {e : T→G} (gen : Generating e) (g : G) : Radius e (norm gen g) g := by
  classical exact Nat.find_spec (gen.finite g)
theorem minimal {e : T→G} (gen : Generating e) (g : G) {d : Nat} (h : Radius e d g) : norm gen g≤d := by
  classical exact Nat.find_min' (gen.finite g) h

theorem alphabet_bound {e : T→G} (gen : Generating e) (u : List T) : norm gen (value e u) ≤ u.length := by
  apply minimal
  induction u with
  | nil => exact Radius.one e
  | cons a xs ih =>
    obtain ⟨s,hs⟩ := gen.inverses a
    have sing : Radius e 1 (e a) := ⟨[a],[s],le_rfl,le_rfl,by simp [value],by simp [value,hs]⟩
    simpa [value,Nat.add_comm] using sing.mul ih

#print axioms alphabet_bound
end WellNestedWordProblem.Exchange.Radius

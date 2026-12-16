import WellNestedWordProblem.CubicalGeometry.FillingDiagrams

/-! Context calculus for simultaneous diagram edits. The multiplier of
an edit is computed at its original developed position. Consequently
successive edits multiply in order even if the first changes the
developed prefix of the second. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

structure Change (N : (i : I) → Subgroup (P i)) (d : G → Nat) (x : G) (s : Tape P)
    (δ : G) (remove add save spend : Nat) where
  result : Tape P
  outside : result.outer=s.outer
  evaluation : x*result.walk=δ*(x*s.walk)
  legal : s.Good N → result.Good N
  count : result.holes+remove=s.holes+add
  length : result.cost d+save≤s.cost d+spend

namespace Change
variable {d : G → Nat} {x a b : G} {l r : Tape P}
  {h₁ k₁ s₁ t₁ h₂ k₂ s₂ t₂ : Nat}

def identity (N : (i : I) → Subgroup (P i)) (d : G → Nat) (x : G) (s : Tape P) :
    Change N d x s 1 0 0 0 0 := ⟨s,rfl,by simp,id,rfl,le_rfl⟩

theorem raw (e : Change N d x l a h₁ k₁ s₁ t₁) : e.result.walk=x⁻¹*a*x*l.walk := by
  rw [show x⁻¹*a*x*l.walk=x⁻¹*(a*(x*l.walk)) by group,←e.evaluation]; simp

def join (e : Change N d x l a h₁ k₁ s₁ t₁) (f : Change N d (x*l.walk) r b h₂ k₂ s₂ t₂) :
    Change N d x (l.join r) (a*b) (h₁+h₂) (k₁+k₂) (s₁+s₂) (t₁+t₂) where
  result := e.result.join f.result
  outside := by simp [e.outside,f.outside]
  evaluation := by simp only [Tape.walk_join,e.raw,f.raw]; group
  legal h := by
    obtain ⟨hl,hr⟩ := Tape.good_join _ _ |>.mp h
    exact (Tape.good_join _ _).mpr ⟨e.legal hl,f.legal hr⟩
  count := by simp only [Tape.holes_join]; have := e.count; have := f.count; omega
  length := by simp only [Tape.cost_join]; have := e.length; have := f.length; omega

def write (c : Letter P) (e : Change N d (x*c.value) l a h₁ k₁ s₁ t₁) :
    Change N d x (.write c l) a h₁ k₁ s₁ t₁ where
  result := .write c e.result
  outside := congrArg (c::·) e.outside
  evaluation := by simpa [Tape.walk,mul_assoc] using e.evaluation
  legal := e.legal
  count := e.count
  length := e.length

def graft (t : G) (i : I) (e : Change N d (x*t) l a h₁ k₁ s₁ t₁)
    (f : Change N d (x*t*l.walk*t⁻¹) r b h₂ k₂ s₂ t₂) :
    Change N d x (.graft t i l r) (a*b) (h₁+h₂) (k₁+k₂) (s₁+s₂) (t₁+t₂) where
  result := .graft t i e.result f.result
  outside := f.outside
  evaluation := by simp only [Tape.walk,e.raw,f.raw]; group
  legal h := ⟨e.legal h.1,e.outside ▸ h.2.1,f.legal h.2.2⟩
  count := by simp only [Tape.holes]; have := e.count; have := f.count; omega
  length := by simp only [Tape.cost]; have := e.length; have := f.length; omega
end Change

structure Parcel (N : (i : I) → Subgroup (P i)) (u : Coset P) where
  i : I
  vertex : G
  port : representative P i vertex=u
  body : Tape P
  valid : body.Good N
  boundary : Boundary N i body.outer

def Parcel.spin {u : Coset P} (s : Parcel N u) := s.vertex*s.body.walk*s.vertex⁻¹

#print axioms Change.graft
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

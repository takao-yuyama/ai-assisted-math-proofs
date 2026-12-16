import Std

/-! Connectivity of the edge frontier of two connected vertex sides in a
simply connected flag complex. This is the combinatorial replacement for
the Mayer–Vietoris step in the wall construction of §9. -/
namespace WellNestedWordProblem.Geometry.CutFrontier

variable {V : Type} {E : V → V → Prop}

inductive Path (E : V → V → Prop) : V → V → Type
  | nil (x) : Path E x x
  | cons {x y z} (step : E x y) (tail : Path E y z) : Path E x z

def Path.append {x y z : V} : Path E x y → Path E y z → Path E x z
  | .nil _, q => q
  | .cons e p, q => .cons e (p.append q)

def one {x y : V} (e : E x y) : Path E x y := .cons e (.nil y)

/-- Elementary edge-path homotopies in the flag complex: omit an
immediate return, or pass across a 2-simplex. Both moves can be made in
the middle of a longer path. -/
inductive Homotopic (E : V → V → Prop) : {x y : V} → Path E x y → Path E x y → Prop
  | refl (p) : Homotopic E p p
  | sym {p q : Path E x y} : Homotopic E p q → Homotopic E q p
  | trans {p q r : Path E x y} : Homotopic E p q → Homotopic E q r → Homotopic E p r
  | join {p q : Path E x y} {p' q' : Path E y z} :
      Homotopic E p q → Homotopic E p' q' → Homotopic E (p.append p') (q.append q')
  | cancel (e : E x y) (back : E y x) : Homotopic E (.cons e (one back)) (.nil x)
  | triangle (e : E x y) (f : E y z) (across : E x z) : Homotopic E (.cons e (one f)) (one across)

def SimplyConnected (E : V → V → Prop) : Prop :=
  ∀ x (p : Path E x x), Homotopic E p (.nil x)

def Path.Within (c : V → Bool) (b : Bool) : {x y : V} → Path E x y → Prop
  | x, _, .nil _ => c x=b
  | x, _, .cons _ p => c x=b ∧ p.Within c b

theorem Path.Within.first {c : V → Bool} {b} {p : Path E x y} (h : p.Within c b) : c x=b := by
  cases p with | nil => exact h | cons => exact h.1

/-- Consecutive vertices in the frontier graph are crossing edges of
the same triangle. Orientation is immaterial. -/
inductive Together (E : V → V → Prop) (c : V → Bool) : (V × V) → (V × V) → Prop
  | refl (u) : Together E c u u
  | sym : Together E c u v → Together E c v u
  | trans : Together E c u v → Together E c v w → Together E c u w
  | reverse (e : E x y) (cut : c x≠c y) : Together E c (x,y) (y,x)
  | face (xy : E x y) (yz : E y z) (xz : E x z) (first : c x≠c y) (second : c y≠c z) :
      Together E c (x,y) (y,z)

private noncomputable def bit (E : V → V → Prop) (c : V → Bool) (u : V × V) (x y : V) : Bool := by
  classical exact decide (c x ≠ c y ∧ Together E c u (x,y))

private theorem same_bit {c : V → Bool} (edge : E x y) (cut : c x≠c y) (u : V×V) :
    bit E c u x y = bit E c u y x := by
  classical
  unfold bit
  congr 1
  apply propext
  exact ⟨fun h => ⟨Ne.symm h.1,.trans h.2 (.reverse edge cut)⟩,
    fun h => ⟨cut,.trans h.2 (.sym (.reverse edge cut))⟩⟩

private theorem face_bit {c : V → Bool} (u : V×V) (xy : E x y) (yz : E y z) (xz : E x z)
    (a : c x≠c y) (b : c y≠c z) : bit E c u x y=bit E c u y z := by
  classical
  unfold bit
  congr 1; apply propext
  exact ⟨fun h => ⟨b,.trans h.2 (.face xy yz xz a b)⟩,
    fun h => ⟨a,.trans h.2 (.sym (.face xy yz xz a b))⟩⟩

private theorem uncut {c : V → Bool} (u : V×V) {x y} (same : c x=c y) :
    bit E c u x y=false := by classical simp [bit,same]

private theorem triple {c : V → Bool} (rev : ∀ x y, E x y → E y x) (u : V×V)
    (xy : E x y) (yz : E y z) (xz : E x z) :
    xor (bit E c u x y) (bit E c u y z) = bit E c u x z := by
  by_cases a : c x=c y
  · rw [uncut u a]
    by_cases b : c y=c z
    · simp [uncut (E:=E) u b,uncut (E:=E) u (a.trans b)]
    · have d : c z≠c x := fun eq => b (a.symm.trans eq.symm)
      have h := face_bit u yz (rev _ _ xz) (rev _ _ xy) b d
      rw [←same_bit xz d.symm u] at h
      simpa using h
  · by_cases b : c y=c z
    · rw [uncut u b]
      have d : c x≠c z := fun eq => a (eq.trans b.symm)
      have h := face_bit u (rev _ _ xy) xz yz (Ne.symm a) d
      rw [←same_bit xy a u] at h
      simpa using h
    · have d : c x=c z := by cases h : c x <;> cases h' : c y <;> cases h'' : c z <;> simp_all
      rw [uncut u d,face_bit u xy yz xz a b]
      simp

private def parity (w : V → V → Bool) : {x y : V} → Path E x y → Bool
  | _, _, .nil _ => false
  | x, _, @Path.cons _ _ _ y _ _ tail => xor (w x y) (parity w tail)

private theorem parity_append (w : V → V → Bool) {x y z : V} (p : Path E x y) (q : Path E y z) :
    parity w (p.append q)=xor (parity w p) (parity w q) := by
  induction p with
  | nil => simp [Path.append,parity]
  | cons e p ih => simp [Path.append,parity,ih]

private theorem parity_homotopy {c : V → Bool} (rev : ∀ x y, E x y → E y x) (u : V×V)
    {p q : Path E x y} (h : Homotopic E p q) :
    parity (bit E c u) p=parity (bit E c u) q := by
  induction h with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | join _ _ ih jh => simp only [parity_append,ih,jh]
  | @cancel x y e back =>
    by_cases same : c x=c y
    · simp [parity,one,uncut (E:=E) u same,uncut (E:=E) u same.symm]
    · simp [parity,one,same_bit e same u]
  | triangle e f g => simpa [parity,one] using triple (c:=c) rev u e f g

private theorem parity_within {c : V → Bool} {b : Bool} {p : Path E x y} (u : V×V)
    (h : p.Within c b) : parity (bit E c u) p=false := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp [parity,ih h.2,uncut (E:=E) u (h.1.trans h.2.first.symm)]

/-- If both vertex sides are connected, any two crossing edges are joined
through a chain of incident triangles. We can orient both towards the
true side without losing generality. -/
theorem connected_frontier {c : V → Bool} (rev : ∀ x y, E x y → E y x)
    (simply : SimplyConnected E)
    (sides : ∀ b x y, c x=b → c y=b → ∃ p : Path E x y, p.Within c b)
    (e : E x y) (f : E z w) (cx : c x=false) (cy : c y=true) (cz : c z=false) (cw : c w=true) :
    Together E c (x,y) (z,w) := by
  classical
  obtain ⟨top,ht⟩ := sides true y w cy cw
  obtain ⟨bottom,hb⟩ := sides false z x cz cx
  let u := (x,y)
  let loop := (one e).append (top.append ((one (rev _ _ f)).append bottom))
  have even := parity_homotopy (c:=c) rev u (simply x loop)
  have initial : bit E c u x y=true := by simp [bit,u,cx,cy,Together.refl]
  have cut : c z≠c w := by simp [cz,cw]
  have endBit := same_bit f cut u
  simp only [loop,parity_append,one,parity,Bool.xor_false,initial,parity_within u ht,
    parity_within u hb,Bool.false_xor] at even
  cases last : bit E c u w z with
  | false => simp [last] at even
  | true =>
    have hit := endBit.trans last
    exact (of_decide_eq_true (show decide (c z≠c w ∧ Together E c u (z,w))=true from hit)).2

#print axioms connected_frontier
end WellNestedWordProblem.Geometry.CutFrontier

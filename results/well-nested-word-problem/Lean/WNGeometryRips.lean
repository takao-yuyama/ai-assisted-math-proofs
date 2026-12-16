import WNGeometryBottleneck
import WNGeometryCutFrontier

/-! A four-point proof of simple connectivity of the large Rips flag complex
of an integral geodesic metric space. The Rips edge relation includes the
diagonal, and its constant edges are deduced to be null-homotopic. -/
namespace WellNestedWordProblem.Geometry.Rips
open WellNestedWordProblem.Geometry.CutFrontier
variable {V : Type} {E : V→V→Prop}

private theorem append_nil {x y : V} (p : Path E x y) : p.append (.nil y)=p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [Path.append,ih]

private theorem stutter {x : V} (e : E x x) : Homotopic E (one e) (.nil x) :=
  .trans (.sym (.triangle e e e)) (.cancel e e)

private def Bounded (height : V→Nat) (n : Nat) : {x y : V} → Path E x y → Prop
  | x,_,.nil _ => height x≤n
  | x,_,.cons _ q => height x≤n ∧ Bounded height n q

private theorem first_bound {h : V→Nat} {n} {x y : V} {p : Path E x y}
    (bound : Bounded h n p) : h x≤n := by cases p with | nil => exact bound | cons => exact bound.1

private theorem finite_bound (h : V→Nat) {x y : V} (p : Path E x y) : ∃ n, Bounded h n p := by
  have mono {n m} (le : n≤m) {x y : V} (p : Path E x y) (b : Bounded h n p) : Bounded h m p := by
    induction p with
    | nil => exact Nat.le_trans b le
    | cons _ _ ih => exact ⟨Nat.le_trans b.1 le,ih b.2⟩
  induction p with
  | nil x => exact ⟨_,Nat.le_refl _⟩
  | @cons x y z e p ih =>
    obtain ⟨n,b⟩ := ih
    exact ⟨max (h x) n,Nat.le_max_left ..,mono (Nat.le_max_right ..) p b⟩

private theorem project_path (h : V→Nat) (n : Nat) (f : V→V)
    (lower : ∀ x, h x≤n+1 → h (f x)≤n)
    (vert : ∀ x, E x (f x))
    (faces : ∀ x y, h x≤n+1 → h y≤n+1 → E x y → E x (f y) ∧ E (f x) (f y))
    {x y : V} (p : Path E x y) (bound : Bounded h (n+1) p) :
    ∃ q : Path E (f x) (f y), Bounded h n q ∧
      Homotopic E (p.append (one (vert y))) ((one (vert x)).append q) := by
  induction p with
  | nil x => exact ⟨.nil _,lower x bound,.refl _⟩
  | @cons x y z e p ih =>
    obtain ⟨q,b,move⟩ := ih bound.2
    obtain ⟨diag,e'⟩ := faces x y bound.1 (first_bound bound.2) e
    have sq : Homotopic E (.cons e (one (vert y))) (.cons (vert x) (one e')) :=
      .trans (.triangle e (vert y) diag) (.sym (.triangle (vert x) e' diag))
    have front := Homotopic.join (.refl (one e)) move
    have back := Homotopic.join sq (.refl q)
    exact ⟨.cons e' q,⟨lower x bound.1,b⟩,front.trans back⟩

private theorem project_loop (h : V→Nat) (n : Nat) (f : V→V)
    (lower : ∀ x, h x≤n+1 → h (f x)≤n)
    (vert : ∀ x, E x (f x))
    (faces : ∀ x y, h x≤n+1 → h y≤n+1 → E x y → E x (f y) ∧ E (f x) (f y))
    (o : V) (fixed : f o=o) (p : Path E o o) (bound : Bounded h (n+1) p) :
    ∃ q : Path E o o, Bounded h n q ∧ Homotopic E p q := by
  obtain ⟨q,b,move⟩ := project_path h n f lower vert faces p bound
  have strip {v : V} (e : E o v) (fix : v=o) (s : Path E v v) (bs : Bounded h n s)
      (step : Homotopic E (p.append (one e)) ((one e).append s)) :
      ∃ q : Path E o o, Bounded h n q ∧ Homotopic E p q := by
    subst v
    have left := Homotopic.join (.refl p) (stutter e).sym
    rw [append_nil] at left
    have right := Homotopic.join (stutter e) (.refl s)
    exact ⟨s,bs,left.trans (step.trans right)⟩
  exact strip (vert o) fixed q b move

/-- Integral four-point hyperbolicity with additive error C. -/
def FourPoint (D : Distance V) (C : Nat) :=
  ∀ p y x o, D.d p y + D.d x o ≤ max (D.d p x + D.d y o) (D.d p o + D.d x y) + C

/-- Peel one shell of a ball in the Rips graph. A vertex on the outermost
shell is moved toward the centre by C+1 original edges (or to the centre).
Both diagonals needed to move an edge are still Rips edges. -/
private theorem shell (D : Distance V) (C R : Nat) (large : 2*C+1≤R)
    (hyp : FourPoint D C)
    (geo : ∀ x o k, k≤D.d x o → ∃ p, D.d x p=k ∧ D.d p o+k=D.d x o)
    (o : V) (n : Nat) :
    ∃ f : V→V, f o=o ∧
      (∀ x, D.d (f x) o≤D.d x o) ∧ (∀ x, D.d x o≤n+1 → D.d (f x) o≤n) ∧
      (∀ x, D.d x (f x)≤R) ∧
      (∀ x y, D.d x o≤n+1 → D.d y o≤n+1 → D.d x y≤R →
        D.d x (f y)≤R ∧ D.d (f x) (f y)≤R) := by
  classical
  let shift x := min (C+1) (D.d x o)
  have point (x : V) := geo x o (shift x) (Nat.min_le_right ..)
  let f x := if D.d x o=n+1 then Classical.choose (point x) else x
  have fixed (x : V) (hx : D.d x o≠n+1) : f x=x := by simp [f,hx]
  have mv (x : V) (hx : D.d x o=n+1) : D.d x (f x)=shift x ∧ D.d (f x) o+shift x=D.d x o := by
    simpa [f,hx] using Classical.choose_spec (point x)
  have closer (x : V) : D.d (f x) o≤D.d x o := by
    by_cases hx : D.d x o=n+1
    · have h := (mv x hx).2; omega
    · rw [fixed x hx]; exact Nat.le_refl _
  have lower (x : V) (bx : D.d x o≤n+1) : D.d (f x) o≤n := by
    by_cases hx : D.d x o=n+1
    · have h := (mv x hx).2
      simp only [shift] at h
      omega
    · rw [fixed x hx]; omega
  have vertical (x : V) : D.d x (f x)≤R := by
    by_cases hx : D.d x o=n+1
    · rw [(mv x hx).1]; exact Nat.le_trans (Nat.min_le_left ..) (by omega)
    · rw [fixed x hx,D.refl]; omega
  have near (x y : V) (by' : D.d y o≤n+1) (e : D.d x y≤R) : D.d (f x) y≤R := by
    by_cases hx : D.d x o=n+1
    · obtain ⟨len,rad⟩ := mv x hx
      by_cases close : D.d x o≤C+1
      · simp only [shift,Nat.min_eq_right close] at rad
        have h := D.triangle (f x) o y
        rw [D.symm o y] at h
        omega
      · have h := hyp (f x) y x o
        rw [D.symm (f x) x,len] at h
        simp only [shift,Nat.min_eq_left (by omega : C+1≤D.d x o)] at h rad
        omega
    · simpa only [fixed x hx] using e
  refine ⟨f,fixed o (by rw [D.refl]; omega),closer,lower,vertical,?_⟩
  intro x y bx by' e
  have diag : D.d x (f y)≤R := by rw [D.symm]; exact near y x bx (by rwa [D.symm])
  exact ⟨diag,near x (f y) (Nat.le_trans (closer y) by') diag⟩

/-- Every loop in the Rips graph of radius at least 2C+1 contracts by
edge cancellations and flag triangles. Here C is the additive error in
the four-point inequality. -/
theorem simply_connected (D : Distance V) (C R : Nat) (large : 2*C+1≤R)
    (sep : ∀ x y, D.d x y=0 → x=y) (hyp : FourPoint D C)
    (geo : ∀ x o k, k≤D.d x o → ∃ p, D.d x p=k ∧ D.d p o+k=D.d x o) :
    SimplyConnected (fun x y => D.d x y≤R) := by
  intro o p
  let h x := D.d x o
  obtain ⟨n,b⟩ := finite_bound h p
  induction n generalizing p with
  | zero =>
    have contract {x y : V} (q : Path (fun x y => D.d x y≤R) x y) (a : Bounded h 0 q) :
        ∃ eq : x=y, Homotopic _ q (eq ▸ Path.nil x) := by
      induction q with
      | nil x => exact ⟨rfl,.refl _⟩
      | @cons x y z e q ih =>
        have ex := sep x o (Nat.eq_zero_of_le_zero a.1)
        have ey := sep y o (Nat.eq_zero_of_le_zero (first_bound (h:=h) (p:=q) a.2))
        obtain ⟨rfl,j⟩ := ih a.2
        have eq := ex.trans ey.symm
        cases eq
        have preMove := Homotopic.join (.refl (one (E:=fun x y => D.d x y≤R) e)) j
        exact ⟨rfl,preMove.trans (stutter e)⟩
    exact (contract p b).choose_spec
  | succ n ih =>
    obtain ⟨f,fix,_,lower,vert,faces⟩ := shell D C R large hyp geo o n
    obtain ⟨q,bq,deform⟩ := project_loop h n f lower vert faces o fix p b
    exact .trans deform (ih q bq)

#print axioms simply_connected
end WellNestedWordProblem.Geometry.Rips

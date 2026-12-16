import WNExchangeUniformProducts

/-! An actual bijective factorization of a uniform finite sample. Each
block in a coarser consecutive partition retains an atom bound from one
of its independent coordinates. -/
namespace WellNestedWordProblem.Exchange.Factorization
open WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Donors
variable {G T X Y : Type} [Group G]

structure Factors (e : T→G) (L r : Nat) (δ : ℝ) (Y : Type) (g : Y→G) where
  domain : Type
  [finite : Fintype domain]
  [inhabited : Nonempty domain]
  coords : Y≃(Fin L→domain)
  factor : Fin L→domain→G
  bounded : ∀i x, Radius e r (factor i x)
  atoms : ∀i t,mass (uniform domain) (factor i) t≤δ
  reads : ∀y,g y=product factor (coords y)

attribute [instance] Factors.finite Factors.inhabited

def direct [Fintype X] [Nonempty X] {e : T→G} {L r : Nat} {δ : ℝ} (f : Fin L→X→G)
    (bound : ∀i x,Radius e r (f i x)) (atom : ∀i t,mass (uniform X) (f i) t≤δ) :
    Factors e L r δ (Fin L→X) (product f) := ⟨X,.refl _,f,bound,atom,fun _ => rfl⟩

def merge {e : T→G} {t l r : Nat} {δ : ℝ} {g : Y→G} (z : Factors e (t*l) r δ Y g) (positive : 0<l) :
    Factors e t (l*r) δ Y g := by
  let blocks (i : Fin t) (s : Fin l→z.domain) := product (fun j => z.factor (index i j)) s
  refine ⟨Fin l→z.domain,z.coords.trans (chop t l z.domain),blocks,fun i s => product_radius _ (fun j a => z.bounded _ a) s,
    fun i => product_atom positive _ δ (fun j => z.atoms _),?_⟩
  intro y
  exact (z.reads y).trans (regroup t l z.factor (z.coords y))

def weaken {e : T→G} {t r b : Nat} {δ η : ℝ} {g : Y→G} (z : Factors e t r δ Y g) (rle : r≤b) (dle : δ≤η) :
    Factors e t b η Y g := {z with bounded := fun i x => (z.bounded i x).mono rle, atoms := fun i g => (z.atoms i g).trans dle}

theorem radius {e : T→G} {t r : Nat} {δ : ℝ} {g : Y→G} (z : Factors e t r δ Y g) (y : Y) : Radius e (t*r) (g y) := by
  rw [z.reads]; exact product_radius _ z.bounded _

theorem atom [Fintype Y] [Nonempty Y] {e : T→G} {t r : Nat} {δ : ℝ} {g : Y→G}
    (z : Factors e t r δ Y g) (pos : 0<t) (b : G) : mass (uniform Y) g b≤δ := by
  classical
  have eq := uniform_equiv z.coords (fun v => if product z.factor v=b then (1:ℝ) else 0)
  have bound := product_atom pos z.factor δ z.atoms b
  simpa [mass,chance,Function.comp_def,←z.reads] using eq.trans_le bound

def ends {L : Nat} (a b : G) (f : Fin L→X→G) (i : Fin L) (x : X) :=
  (if i.val=0 then a else 1)*f i x*(if i.val+1=L then b else 1)

private theorem prefix_prod {L : Nat} (hl : 0<L) (a : G) (xs : Fin L→G) :
    (List.ofFn (fun i : Fin L => (if i.val=0 then a else 1)*xs i)).prod=a*(List.ofFn xs).prod := by
  cases L with
  | zero => omega
  | succ n => simp [List.ofFn_succ,mul_assoc]

private theorem suffix_prod {L : Nat} (hl : 0<L) (b : G) (xs : Fin L→G) :
    (List.ofFn (fun i : Fin L => xs i*(if i.val+1=L then b else 1))).prod=(List.ofFn xs).prod*b := by
  cases L with
  | zero => omega
  | succ n =>
    have diff (j : Fin n) : ¬(j.val+1=n+1) := by omega
    rw [List.ofFn_succ',List.ofFn_succ' xs]
    simp only [Fin.val_castSucc,Fin.val_last,diff,ite_false,mul_one,ite_true,List.concat_eq_append,List.prod_append,List.prod_singleton,mul_assoc]

def translated {e : T→G} {t r a b : Nat} {δ : ℝ} {g : Y→G} (z : Factors e t r δ Y g) (pos : 0<t)
    (l u : G) (L : Radius e a l) (R : Radius e b u) :
    Factors e t (a+r+b) δ Y (fun y => l*g y*u) := by
  classical
  refine ⟨z.domain,z.coords,ends l u z.factor,?_,?_,?_⟩
  · intro i x
    unfold ends
    have lrad : Radius e a (if i.val=0 then l else 1) := by split <;> first | exact L | exact (Radius.one e).mono (Nat.zero_le _)
    have rrad : Radius e b (if i.val+1=t then u else 1) := by split <;> first | exact R | exact (Radius.one e).mono (Nat.zero_le _)
    exact (lrad.mul (z.bounded i x)).mul rrad
  · intro i
    exact translate_atom (uniform z.domain) (z.factor i) _ _ δ (z.atoms i)
  · intro y
    rw [z.reads]
    unfold WellNestedWordProblem.Exchange.UniformProducts.product ends
    rw [suffix_prod pos,prefix_prod pos]

#print axioms merge
#print axioms translated
end WellNestedWordProblem.Exchange.Factorization

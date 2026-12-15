import Marsh.AhoNormalization
import Marsh.BalancedBlocks
import Marsh.Transduction

/-! An explicit two-state finite transducer decodes the lattice letters
x, y, x⁻¹y⁻¹ as a, b, c. Its product with a binary indexed grammar
preserves independent stack copies and its terminal-word bound. -/

namespace Marsh.O2Reduction

open ReturnReplay AhoNormalization BalancedBlocks

inductive Generator where
  | x | xInv | y | yInv
  deriving DecidableEq

instance : Fintype Generator where
  elems := {.x,.xInv,.y,.yInv}
  complete t := by cases t <;> simp

def InO2 (w : List Generator) : Prop :=
  w.count .x = w.count .xInv ∧ w.count .y = w.count .yInv

def groupStep : Generator → ℤ × ℤ
  | .x => (1,0)
  | .xInv => (-1,0)
  | .y => (0,1)
  | .yInv => (0,-1)

def groupValue (w : List Generator) : ℤ × ℤ := (w.map groupStep).sum

/-- The word problem of ℤ × ℤ over the standard symmetric generators. -/
def wordProblem : Set (List Generator) := {w | groupValue w = 0}

theorem groupValue_eq_count_sub_count (w : List Generator) : groupValue w =
    ((w.count .x : ℤ)-w.count .xInv,(w.count .y : ℤ)-w.count .yInv) := by
  induction w with
  | nil => simp [groupValue]; rfl
  | cons g w ih =>
    change groupStep g + groupValue w = _
    rw [ih]
    cases g <;> ext <;> simp [groupStep] <;> omega

theorem groupValue_eq_zero_iff_inO2 (w : List Generator) : groupValue w = 0 ↔ InO2 w := by
  rw [groupValue_eq_count_sub_count]
  simp [InO2, Prod.ext_iff,sub_eq_zero]

def code : Letter → List Generator
  | .a => [.x]
  | .b => [.y]
  | .c => [.xInv,.yInv]

def encode (w : List Letter) := w.flatMap code

theorem encode_append (u v : List Letter) : encode (u++v) = encode u++encode v :=
  List.flatMap_append ..

theorem count_encode (w : List Letter) :
    (encode w).count .x = w.count .a ∧ (encode w).count .y = w.count .b ∧
      (encode w).count .xInv = w.count .c ∧ (encode w).count .yInv = w.count .c := by
  induction w with
  | nil => simp [encode]
  | cons t w ih =>
    rcases ih with ⟨ha,hb,hx,hy⟩
    cases t <;> simp_all [encode,code]

theorem inO2_encode_iff (w : List Letter) :
    InO2 (encode w) ↔ w.count .a = w.count .c ∧ w.count .b = w.count .c := by
  obtain ⟨ha,hb,hx,hy⟩ := count_encode w
  simp [InO2,ha,hb,hx,hy]

inductive Move : Bool → Generator → Bool → List Letter → Prop
  | x : Move false .x false [.a]
  | y : Move false .y false [.b]
  | open_pair : Move false .xInv true []
  | close_pair : Move true .yInv false [.c]

abbrev Run := Transduction.Run Move

abbrev Run.nil (p : Bool) : Run p [] p [] := Transduction.Run.nil p

abbrev Run.cons {p a q v u e w} (step : Move p a q v) (r : Run q u e w) :
    Run p (a::u) e (v++w) := Transduction.Run.cons step r

theorem Run.append {s p q u v x y} (a : Run s u p x) (b : Run p v q y) :
    Run s (u++v) q (x++y) := Transduction.Run.append a b

theorem Run.exists_split (u v : List Generator) {s e w} (d : Run s (u++v) e w) :
    ∃ (m : Bool) (x y : List Letter), w=x++y ∧ Run s u m x ∧ Run m v e y :=
  Transduction.Run.exists_split u v d

def pending : Bool → List Generator
  | false => []
  | true => [.xInv]

theorem Run.spells {p u q w} (d : Run p u q w) : pending p ++ u = encode w ++ pending q := by
  induction d with
  | nil => simp [encode]
  | @cons p a m v u q w step _ ih =>
    rw [encode_append,List.append_assoc,← ih]
    cases step <;> rfl

theorem run_code (letter : Letter) : Run false (code letter) false [letter] := by
  cases letter with
  | a => exact .cons .x (.nil false)
  | b => exact .cons .y (.nil false)
  | c => exact .cons .open_pair (.cons .close_pair (.nil false))

theorem run_encode (w : List Letter) : Run false (encode w) false w := by
  induction w with
  | nil => exact .nil false
  | cons letter w ih => exact (run_code letter).append ih

theorem run_closed_iff {u w} : Run false u false w ↔ u = encode w :=
  ⟨fun h => by simpa [pending] using h.spells,fun h => h ▸ run_encode w⟩

private theorem move_length (p a q w) (step : Move p a q w) : w.length ≤ 1 := by
  cases step <;> decide

theorem Run.output_length_le_input_length {s u e w} (h : Run s u e w) : w.length ≤ u.length :=
  Transduction.Run.output_length_le_input_length move_length h

abbrev ProductState (N : Type*) := Transduction.State Bool N

abbrev ProductGrammar {N F : Type*} (G : Grammar N F Generator) :=
  Transduction.Product Move G

variable {N F : Type*} {G : Grammar N F Generator}

namespace ProductGrammar

abbrev finish {a u p q w} (rule : G (.finish a u)) (run : Run p u q w) :
    ProductGrammar G (.finish (p,a,q) w) := Transduction.Product.finish rule run

abbrev pass {a b p q} (rule : G (.pass a b)) :
    ProductGrammar G (.pass (p,a,q) (p,b,q)) := Transduction.Product.pass rule

abbrev branch {a b c p m q} (rule : G (.branch a b c)) :
    ProductGrammar G (.branch (p,a,q) (p,b,m) (m,c,q)) := Transduction.Product.branch rule

abbrev push {a b f p q} (rule : G (.push a b f)) :
    ProductGrammar G (.push (p,a,q) (p,b,q) f) := Transduction.Product.push rule

abbrev pop {a f b p q} (rule : G (.pop a f b)) :
    ProductGrammar G (.pop (p,a,q) f (p,b,q)) := Transduction.Product.pop rule

end ProductGrammar

theorem product_terminal_bound {M : ℕ} (h : ∀ a u, G (.finish a u) → u.length ≤ M)
    {a w} (hr : ProductGrammar G (.finish a w)) : w.length ≤ M :=
  Transduction.terminal_bound move_length h hr

theorem product_sound {s σ w} (d : Derives (ProductGrammar G) s σ w) :
    ∃ u, Derives G s.2.1 σ u ∧ Run s.1 u s.2.2 w :=
  Transduction.sound d

theorem product_complete {a σ u} (d : Derives G a σ u) {p q w} (r : Run p u q w) :
    Derives (ProductGrammar G) (p,a,q) σ w :=
  Transduction.complete d r

theorem derives_productGrammar_iff (a : N) (σ : List F) (w : List Letter) :
    Derives (ProductGrammar G) (false,a,false) σ w ↔ Derives G a σ (encode w) := by
  constructor
  · intro d
    obtain ⟨u,h,run⟩ := product_sound d
    exact (run_closed_iff.mp run) ▸ h
  · intro h
    exact product_complete h (run_encode w)

/-- Any conventional Aho grammar for the balanced four-letter group word
problem would give a bounded-terminal binary grammar for three-letter MIX. -/
theorem o2_to_mix (S : AhoGrammar N F Generator) (start : N)
    (language : ∀ u, Generates S start [] u ↔ InO2 u) (w : List Letter) :
    Derives (ProductGrammar (Normal S)) (false,original S start,false) [] w ↔
      w.count .a = w.count .c ∧ w.count .b = w.count .c := by
  rw [derives_productGrammar_iff,← language_iff,language,inO2_encode_iff]

theorem product_normal_finite [Finite N] [Finite F] (S : AhoGrammar N F Generator) :
    {p | ProductGrammar (Normal S) p}.Finite := by
  classical
  let : Fintype Letter := ⟨{.a,.b,.c},fun x => by cases x <;> simp⟩
  have : Finite (State S) := inferInstance
  exact bounded_rules_finite _ (fun _ _ h => product_terminal_bound (fun _ _ => terminal_bound) h)

theorem word_problem_to_mix (S : AhoGrammar N F Generator) (start : N)
    (language : ∀ u, Generates S start [] u ↔ groupValue u = 0) (w : List Letter) :
    Derives (ProductGrammar (Normal S)) (false,original S start,false) [] w ↔
      w.count .a = w.count .c ∧ w.count .b = w.count .c :=
  o2_to_mix S start (fun u => (language u).trans (groupValue_eq_zero_iff_inO2 u)) w

#print axioms derives_productGrammar_iff
#print axioms product_normal_finite
#print axioms word_problem_to_mix

end Marsh.O2Reduction

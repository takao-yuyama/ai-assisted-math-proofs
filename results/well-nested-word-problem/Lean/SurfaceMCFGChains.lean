import SurfaceMCFGCayley

/-! Finite integral face chains from presentation congruences, paired with
arbitrary edge cochains. -/

namespace WellNestedWordProblem.SurfaceMCFG
namespace Cells
open WellNestedWordProblem.SurfaceMCFG.Cayley

def sumZ (l : List A) (f : A→Int) := (l.map f).sum
@[simp] theorem sumZ_nil (f : A→Int) : sumZ [] f=0 := rfl
@[simp] theorem sumZ_cons (a : A) (l : List A) (f : A→Int) : sumZ (a::l) f=f a+sumZ l f := rfl
theorem sumZ_eq (l : List A) {f h : A→Int} (eq : ∀a∈l,f a=h a) : sumZ l f=sumZ l h := by
  induction l with | nil => rfl | cons a l ih => simp [eq a (by simp),ih (fun b hb => eq b (by simp [hb]))]
theorem sumZ_map (l : List A) (f : A→B) (h : B→Int) : sumZ (l.map f) h=sumZ l (fun i => h (f i)) := by
  simp [sumZ,List.map_map,Function.comp_def]
theorem sumZ_append (l r : List A) (f : A→Int) : sumZ (l++r) f=sumZ l f+sumZ r f := by
  induction l with | nil => simp | cons a l ih => simp [ih,Int.add_assoc]
theorem sumZ_add (l : List A) (f h : A→Int) : sumZ l (fun a => f a+h a)=sumZ l f+sumZ l h := by
  induction l with | nil => simp | cons a l ih => simp [ih]; omega
theorem sumZ_sub (l : List A) (f h : A→Int) : sumZ l (fun a => f a-h a)=sumZ l f-sumZ l h := by
  induction l with | nil => simp | cons a l ih => simp [ih]; omega
theorem sumZ_mul (l : List A) (n : Int) (f : A→Int) : sumZ l (fun a => n*f a)=n*sumZ l f := by
  induction l with | nil => simp | cons a l ih => simp [ih,Int.mul_add]
theorem sumZ_mul_right (l : List A) (n : Int) (f : A→Int) : sumZ l (fun a => f a*n)=sumZ l f*n := by
  induction l with | nil => simp | cons a l ih => simp [ih,Int.add_mul]
theorem sumZ_const (l : List A) (n : Int) : sumZ l (fun _ => n)=(l.length:Int)*n := by
  induction l with | nil => simp | cons a l ih => simp [ih]; grind
theorem sumZ_flatMap (l : List A) (f : A→List B) (h : B→Int) : sumZ (l.flatMap f) h=sumZ l (fun i => sumZ (f i) h) := by
  induction l with | nil => rfl | cons a l ih => simp [sumZ_append,ih]
theorem sumZ_swap (l : List A) (m : List B) (f : A→B→Int) :
    sumZ l (fun a => sumZ m (f a))=sumZ m (fun b => sumZ l (fun a => f a b)) := by
  induction l with
  | nil => simp [sumZ_const]
  | cons a l ih => simp only [sumZ_cons,ih,sumZ_add]
theorem sumZ_le (l : List A) {f h : A→Int} (le : ∀a∈l,f a≤h a) : sumZ l f≤sumZ l h := by
  induction l with | nil => exact Int.le_refl _ | cons a l ih => exact Int.add_le_add (le a (by simp)) (ih (fun b hb => le b (by simp [hb])))

noncomputable def delta (a b : A) : Int := open Classical in if a=b then 1 else 0
open Classical in
theorem sumZ_single (l : List A) (nd : l.Nodup) (f : A→Int) (x : A) :
    sumZ l (fun a => delta x a*f a)=(if x∈l then f x else 0) := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [sumZ_cons,ih tail]
    by_cases eq : x=a
    · subst x; simp [delta,fresh]
    · simp [delta,eq]

noncomputable def unique : List A→List A := open Classical in
  fun l => match l with | [] => [] | a::as => if a∈as then unique as else a::unique as

theorem mem_unique (x : A) (l : List A) : x∈unique l ↔ x∈l := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases p : a∈l
    · simp [unique,p,ih]; grind
    · simp [unique,p,ih]

theorem unique_nodup (l : List A) : (unique l).Nodup := by
  classical
  induction l with
  | nil => simp [unique]
  | cons a l ih => by_cases h : a∈l <;> simp [unique,h,ih,mem_unique]

def arcEval (f : Edge g→Int) (a : Arc g) := if a.2 then f a.1 else -f a.1
def pathEval (f : Edge g→Int) (v : Vertex g) (w : Word g) := sumZ (walk v w) (arcEval f)
def faceEval (f : Edge g→Int) (v : Vertex g) := pathEval f v (relator g)

theorem path_append (f : Edge g→Int) (v : Vertex g) (u w : Word g) :
    pathEval f v (u++w)=pathEval f v u+pathEval f (follow v u) w := by simp [pathEval,walk_append,sumZ_append]

theorem reverse_arc (v : Vertex g) (s : Letter g) :
    pointArc (advance v s) (inverse s)=((pointArc v s).1,!(pointArc v s).2) := by
  rw [←generator_parts s]
  generalize axis s=i; generalize forward s=b
  cases b <;> simp [pointArc]
  simpa only [inverse_generator,Bool.not_true] using rewind v (generator i true)

theorem path_cancel (f : Edge g→Int) (v : Vertex g) (s : Letter g) : pathEval f v [s,inverse s]=0 := by
  simp only [pathEval,walk,sumZ_cons,sumZ_nil,reverse_arc,Int.add_zero]
  cases e : pointArc v s with
  | mk edge positive => cases positive <;> simp [arcEval] <;> omega

abbrev Chain (g : Nat) := List (Vertex g × Int)
def evaluation (h : Chain g) (f : Edge g→Int) := sumZ h (fun a => a.2*faceEval f a.1)
def coefficient (h : Chain g) := sumZ h Prod.snd
def negate (h : Chain g) : Chain g := h.map (fun a => (a.1,-a.2))

theorem evaluation_neg (h : Chain g) (f : Edge g→Int) : evaluation (negate h) f= -evaluation h f := by
  induction h with | nil => rfl | cons a h ih => change (-a.2)*_+evaluation (negate h) f= -(_+evaluation h f); rw [ih]; grind

/-- A congruence proof sends each relator occurrence to its translated face.
The assertion works for every starting vertex and every integer edge cochain. -/
theorem filling {u w : Word g} (rel : Presentation g u w) (v : Vertex g) :
    ∃h : Chain g,∀f,pathEval f v u-pathEval f v w=evaluation h f := by
  induction rel generalizing v with
  | refl w => exact ⟨[],fun _ => Int.sub_self _⟩
  | symm _ ih =>
    obtain ⟨h,prop⟩ := ih v
    exact ⟨negate h,fun f => by rw [evaluation_neg,←prop]; omega⟩
  | trans _ _ ih jh =>
    obtain ⟨h,hv⟩ := ih v
    obtain ⟨k,kv⟩ := jh v
    refine ⟨h++k,fun f => ?_⟩
    have a := hv f; have b := kv f
    change _=sumZ (h++k) _
    rw [sumZ_append]; change _=evaluation h f+evaluation k f
    omega
  | @mul u w s t rel _ ih jh =>
    obtain ⟨h,hv⟩ := ih v
    obtain ⟨k,kv⟩ := jh (follow v w)
    refine ⟨h++k,fun f => ?_⟩
    rw [path_append,path_append,follow_equiv v rel]
    have a := hv f; have b := kv f
    change _=sumZ (h++k) _
    rw [sumZ_append]; change _=evaluation h f+evaluation k f
    omega
  | cancel s => exact ⟨[],fun f => by rw [path_cancel]; rfl⟩
  | face => exact ⟨[(v,1)],fun f => by simp [evaluation,faceEval,pathEval,walk]⟩

theorem fills_null {w : Word g} (h : Null w) (v : Vertex g) (positive : 0<g) :
    ∃c : Chain g,coefficient c=area w ∧ ∀f,pathEval f v w=evaluation c f := by
  obtain ⟨c,ev⟩ := filling h v
  have main (f : Edge g→Int) : pathEval f v w=evaluation c f := by simpa [pathEval,walk] using ev f
  have fix (x : Vertex g) : faceEval cochain x=2 := face_integral x positive
  have left : pathEval cochain v w=2*area w := closed_integral w v positive h
  have sum := main cochain
  rw [left] at sum
  simp only [evaluation,fix,sumZ_mul_right] at sum
  exact ⟨c,by unfold coefficient; omega,main⟩

end Cells
end WellNestedWordProblem.SurfaceMCFG

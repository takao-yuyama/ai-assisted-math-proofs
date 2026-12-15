import Marsh.ReturnReplay

/-! Product of a normalized indexed grammar with a letter-consuming
finite transducer. State pairs annotate each nonterminal; a branch
shares the middle transducer state while copying its stack to both children. -/

namespace Marsh.Transduction

open ReturnReplay
universe u v w n f
variable {S : Type u} {I : Type v} {O : Type w}
variable {N : Type n} {F : Type f}

inductive Run (step : S → I → S → List O → Prop) : S → List I → S → List O → Prop
  | nil (p) : Run step p [] p []
  | cons {p a q v u e w} : step p a q v → Run step q u e w → Run step p (a::u) e (v++w)

variable {step : S → I → S → List O → Prop}

theorem Run.append {s p q u v x y} (a : Run step s u p x) (b : Run step p v q y) :
    Run step s (u++v) q (x++y) := by
  induction a with
  | nil => simpa using b
  | cons mv _ ih => simpa only [List.cons_append,List.append_assoc] using Run.cons mv (ih b)

theorem Run.exists_split (u v : List I) {s e w} (d : Run step s (u++v) e w) :
    ∃ (m : S) (x y : List O), w=x++y ∧ Run step s u m x ∧ Run step m v e y := by
  induction u generalizing s w with
  | nil => exact ⟨s,[],w,rfl,.nil s,d⟩
  | cons a u ih =>
    cases d with
    | cons mv d =>
      obtain ⟨m,x,y,rfl,left,right⟩ := ih d
      exact ⟨m,_++x,y,(List.append_assoc ..).symm,.cons mv left,right⟩

theorem Run.output_length_le_input_length (small : ∀ p a q w, step p a q w → w.length ≤ 1)
    {s u e w} (h : Run step s u e w) : w.length ≤ u.length := by
  induction h with
  | nil => simp
  | cons mv _ ih =>
    have hs := small _ _ _ _ mv
    simp only [List.length_append,List.length_cons]
    omega

abbrev State (S : Type u) (N : Type n) := S × N × S

inductive Product (step : S → I → S → List O → Prop) (G : Grammar N F I) :
    Grammar (State S N) F O
  | finish {a u p q w} : G (.finish a u) → Run step p u q w → Product step G (.finish (p,a,q) w)
  | pass {a b p q} : G (.pass a b) → Product step G (.pass (p,a,q) (p,b,q))
  | branch {a b c p m q} : G (.branch a b c) →
      Product step G (.branch (p,a,q) (p,b,m) (m,c,q))
  | push {a b f p q} : G (.push a b f) → Product step G (.push (p,a,q) (p,b,q) f)
  | pop {a f b p q} : G (.pop a f b) → Product step G (.pop (p,a,q) f (p,b,q))

variable {G : Grammar N F I}

theorem terminal_bound (small : ∀ p a q w, step p a q w → w.length ≤ 1)
    {M : ℕ} (bound : ∀ a u, G (.finish a u) → u.length ≤ M)
    {a w} (hr : Product step G (.finish a w)) : w.length ≤ M := by
  cases hr with
  | finish rule run => exact (run.output_length_le_input_length small).trans (bound _ _ rule)

theorem sound {s σ w} (d : Derives (Product step G) s σ w) :
    ∃ u, Derives G s.2.1 σ u ∧ Run step s.1 u s.2.2 w := by
  induction d with
  | finish hr => cases hr with | finish rule run => exact ⟨_,.finish rule,run⟩
  | pass hr _ ih =>
    cases hr with
    | pass rule =>
      obtain ⟨u,d,run⟩ := ih
      exact ⟨u,.pass rule d,run⟩
  | branch hr _ _ ihl ihr =>
    cases hr with
    | branch rule =>
      obtain ⟨u,du,ru⟩ := ihl
      obtain ⟨v,dv,rv⟩ := ihr
      exact ⟨u++v,.branch rule du dv,ru.append rv⟩
  | push hr _ ih =>
    cases hr with
    | push rule => obtain ⟨u,d,run⟩ := ih; exact ⟨u,.push rule d,run⟩
  | pop hr _ ih =>
    cases hr with
    | pop rule => obtain ⟨u,d,run⟩ := ih; exact ⟨u,.pop rule d,run⟩

theorem complete {a σ u} (d : Derives G a σ u) {p q w} (r : Run step p u q w) :
    Derives (Product step G) (p,a,q) σ w := by
  induction d generalizing p q w with
  | finish hr => exact .finish (.finish hr r)
  | pass hr _ ih => exact .pass (.pass hr) (ih r)
  | branch hr _ _ ihl ihr =>
    obtain ⟨m,x,y,rfl,hx,hy⟩ := r.exists_split _ _
    exact .branch (.branch hr) (ihl hx) (ihr hy)
  | push hr _ ih => exact .push (.push hr) (ih r)
  | pop hr _ ih => exact .pop (.pop hr) (ih r)

theorem language (a : N) (σ : List F) (p q : S) (w : List O) :
    Derives (Product step G) (p,a,q) σ w ↔ ∃ u, Derives G a σ u ∧ Run step p u q w := by
  exact ⟨sound,fun ⟨_,d,r⟩ => complete d r⟩

#print axioms language

end Marsh.Transduction

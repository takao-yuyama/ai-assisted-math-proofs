import WNExchangeWeightedStep
import WNExchangeRadius

/-! Every bounded coefficient/column/auxiliary field has a concrete model
whose terminal words all have one common affine radius. Its exterior reads
the normalized residual signed word. -/
namespace WellNestedWordProblem.Exchange.PaddedModel
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.NodeFields WellNestedWordProblem.Exchange.GrammarCorners
open WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.CompiledExpansion
variable {d : Nat} {sg : Fin d→Bool} {g : Grid d sg} {T G H X Y : Type} [Group G]

noncomputable def spelling (e : T→G) (mark : T) (n : Nat) (a : G) : List T := by
  classical
  exact if h : ∃ word : List T,word.length=n ∧ WellNestedWordProblem.Exchange.Word.value e word=a then h.choose else List.replicate n mark

theorem spelling_length (e : T→G) (mark : T) (n : Nat) (a : G) : (spelling e mark n a).length=n := by
  classical
  unfold spelling
  split
  next h => exact h.choose_spec.1
  next => simp

theorem spelling_read (e : T→G) (mark : T) (one : e mark=1) {n : Nat} {a : G} (h : Radius e n a) :
    WellNestedWordProblem.Exchange.Word.value e (spelling e mark n a)=a := by
  obtain ⟨u,_,len,_,eq,_⟩ := h.padded mark one
  have exists_ : ∃ w : List T,w.length=n ∧ WellNestedWordProblem.Exchange.Word.value e w=a := ⟨u,len,eq⟩
  simpa [spelling,exists_] using exists_.choose_spec.2

structure Values (g : Grid d sg) (G H X Y : Type) where
  coeff : H→Fin d→G
  change : Col g→X→G
  aux : Node g→Y→G×G

def ops (V : Values g G H X Y) (h : H) (n : Node g→Y) (p : List (Fin d)) : Op d G :=
  let uv := lookup g.tree (fun k => V.aux k (n k)) (1,1) p
  ⟨uv.1,uv.2,V.coeff h,sg⟩

def product_ (V : Values g G H X Y) (a : Col g→X) := ((List.finRange g.m).map (fun j => V.change j (a j))).prod

def required (g : Grid d sg) (r : Nat) := (1+d*(g.m+2))*r

noncomputable def model (V : Values g G H X Y) (e : T→G) (mark : T) (r : Nat) : Model g G T H X Y where
  coeff := V.coeff
  change := V.change
  aux := V.aux
  letters h n p := spelling e mark (required g r) (signed p.2 (supply (ops V h n) (fun _ => 1) p.1))
  cell j x b := spelling e mark (required g r) (signed b (V.change j x))
  tail h a := spelling e mark (required g r) (residual (V.coeff h) sg (product_ V a))

structure Bounded (V : Values g G H X Y) (e : T→G) (r : Nat) : Prop where
  coeff : ∀h j,Radius e r (V.coeff h j)
  change : ∀j x,Radius e r (V.change j x)
  aux : ∀j v,Radius e r (V.aux j v).1 ∧ Radius e r (V.aux j v).2

theorem signed_radius {e : T→G} {r : Nat} {a : G} (b : Bool) (h : Radius e r a) : Radius e r (signed b a) := by
  cases b <;> first | exact h | exact h.inv

theorem tail_radius (V : Values g G H X Y) (e : T→G) (r : Nat) (bd : Bounded V e r) (h : H) (a : Col g→X) :
    Radius e (required g r) (residual (V.coeff h) sg (product_ V a)) := by
  have rp : Radius e (g.m*r) (product_ V a) := by
    simpa [product_,List.map_const',List.sum_replicate_nat] using WellNestedWordProblem.Exchange.Radius.product (List.finRange g.m)
      (fun j => V.change j (a j)) (fun _ => r) (fun j _ => bd.change j _)
  have term (j : Fin d) : Radius e ((g.m+2)*r) (conjugate (V.coeff h j) (signed (sg j) (product_ V a))) :=
    (((bd.coeff h j).mul (signed_radius _ rp)).mul (bd.coeff h j).inv).mono (by ring_nf; omega)
  apply Radius.mono (b:=required g r) (a:=d*((g.m+2)*r))
  · simpa [residual,List.map_const',List.sum_replicate_nat] using
      WellNestedWordProblem.Exchange.Radius.product (List.finRange d) (fun j => conjugate (V.coeff h j) (signed (sg j) (product_ V a)))
        (fun _ => (g.m+2)*r) (fun j _ => term j)
  · change d*((g.m+2)*r)≤(1+d*(g.m+2))*r
    rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right r (by omega)

theorem valid (V : Values g G H X Y) (e : T→G) (mark : T) (one : e mark=1) (r : Nat) (bd : Bounded V e r) :
    Spelling (model V e mark r) e (required g r) := by
  have size : r≤required g r := by dsimp [required]; rw [Nat.add_mul]; simp
  have a (h : H) (n : Node g→Y) (q : List (Fin d)) : Radius e r ((ops V h n q).u) ∧ Radius e r ((ops V h n q).v) := by
    by_cases hit : q∈nodes g.tree
    · simpa [ops,lookup,hit] using bd.aux ⟨q,hit⟩ (n ⟨q,hit⟩)
    · simp [ops,lookup,hit]; exact (Radius.one e).mono (Nat.zero_le _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h n p neq
    apply spelling_read e mark one
    apply signed_radius
    apply Radius.mono (a:=r) _ size
    rcases p with ⟨tag,b⟩; cases tag with
    | row i => exact False.elim (neq i rfl)
    | left q => exact (a h n q).1
    | right q => exact (a h n q).2
    | coefficient q j => exact bd.coeff h j
  · intro j x b; exact spelling_read e mark one ((signed_radius b (bd.change j x)).mono size)
  · intro h n p; apply spelling_length
  · intro j x b; apply spelling_length
  · intro h n; apply spelling_length

theorem tail_value (V : Values g G H X Y) (e : T→G) (mark : T) (one : e mark=1) (r : Nat) (bd : Bounded V e r) (h : H) (a : Col g→X) :
    WellNestedWordProblem.Exchange.Word.value e ((model V e mark r).tail h a)=residual (V.coeff h) sg (product_ V a) :=
  spelling_read e mark one (tail_radius V e r bd h a)

#print axioms valid
#print axioms tail_value
end WellNestedWordProblem.Exchange.PaddedModel

import WNBranchSemantics
import KanazawaSalvati.Contribution
import MarkedShorteningTree

/-! The weighted derivation tree is built in the same well-nested grammar
as the interpolation. Each descendant carries an ordered outside context
which literally reconstructs the original marked word. -/
namespace WellNestedWordProblem.OrderedBranch.Marked
open WellNestedMCFG WellNestedWordProblem.MarkedShorteningTree
variable {T N : Type}

structure Occurrence (Γ:Grammar T N) (w:List T) where
  name : N
  outer : Tuple (T⊕ℕ)
  tuple : Tuple T
  context : Branch Γ name outer
  derives : Γ.Derives name tuple
  reconstruct : render outer tuple=w

private theorem sum_children (f:T→ℕ) (args:List (Tuple T)) {n:ℕ} (len:n=args.length) :
    ((List.finRange n).map (fun j => MCFG.value f (args[j.val]'(len ▸ j.isLt)).flatten)).sum=
      MCFG.value f args.flatten.flatten := by
  subst n
  rw [←List.ofFn_eq_map]
  have eq := congrArg (List.map (fun ws:Tuple T => MCFG.value f ws.flatten)) (List.ofFn_getElem (xs:=args))
  rw [List.map_ofFn] at eq
  rw [MCFG.value_flatten_twice]
  exact congrArg List.sum eq

theorem tree {Γ:Grammar T N} (wn:Γ.WellNested) (f:T→ℕ) (a b:ℕ)
    (ownBound:∀p∈Γ.rules,MCFG.value f (terminals p.terms)≤a)
    (branchBound:∀p∈Γ.rules,p.body.length≤b)
    {name:N} {xs:Tuple T} (d:Γ.Derives name xs) {O} (br:Branch Γ name O) :
    ∃t:Tree Unit a b, mass t=MCFG.value f xs.flatten ∧
      ∀u,Below u t → ∃o:Occurrence Γ (render O xs), mass u=MCFG.value f o.tuple.flatten := by
  classical
  let P (s:N) (x:Tuple T) := ∀Q,Branch Γ s Q →
    ∃t:Tree Unit a b, mass t=MCFG.value f x.flatten ∧
      ∀u,Below u t → ∃o:Occurrence Γ (render Q x), mass u=MCFG.value f o.tuple.flatten
  suffices main:P name xs from main O br
  refine Grammar.Derives.rec (motive_1:=fun s x _ => P s x)
    (motive_2:=fun body args _ => List.Forall₂ P body args) ?_ .nil (fun _ _ ih rest => .cons ih rest) d
  intro p hp args rel ih Q ctx
  let n := p.body.length
  let len : n=args.length := rel.length_eq
  let child (i:Fin n) := args[i.val]'(len ▸ i.isLt)
  let out (i:Fin n) := compose Q (layer p i.val args)
  have cases_ (i:Fin n) := ih.get i.isLt (len ▸ i.isLt) (out i) (.step ctx hp i.val i.isLt args rel)
  choose ts wt loc using cases_
  let z := MCFG.value f (terminals p.terms)
  let t : Tree Unit a b := .node () ⟨z,by have := ownBound p hp; omega⟩ n (branchBound p hp) ts
  have wtroot : mass t=MCFG.value f (evalTerms args p.terms).flatten := by
    change z+((List.finRange n).map (fun i => mass (ts i))).sum=_
    rw [MCFG.terminal_contribution_formula f Γ.arity p args (wn p hp).1 (rel.imp fun _ _ hd => hd.arity)]
    congr 1
    calc _ = ((List.finRange n).map (fun i => MCFG.value f (child i).flatten)).sum :=
      congrArg List.sum (List.map_congr_left (fun i _ => wt i))
      _ = _ := sum_children f args len
  refine ⟨t,wtroot,?_⟩
  intro u under
  dsimp only [t] at under
  cases under with
  | refl => exact ⟨⟨p.head,Q,evalTerms args p.terms,ctx,.step p hp args rel,rfl⟩,wtroot⟩
  | under i inside =>
    obtain ⟨o,massEq⟩ := loc i u inside
    have spell : render (out i) (child i)=render Q (evalTerms args p.terms) := by
      dsimp only [out,child]
      rw [render_compose,layer_plug p i.val args (len ▸ i.isLt),List.set_getElem_self]
    exact ⟨⟨o.name,o.outer,o.tuple,o.context,o.derives,o.reconstruct.trans spell⟩,massEq⟩

theorem accepted {Γ:Grammar T N} (wn:Γ.WellNested) (f:T→ℕ) (a b:ℕ)
    (ownBound:∀p∈Γ.rules,MCFG.value f (terminals p.terms)≤a)
    (branchBound:∀p∈Γ.rules,p.body.length≤b) (w:List T) (ok:w∈Γ.language) :
    ∃t:Tree Unit a b,mass t=MCFG.value f w ∧
      ∀u,Below u t → ∃o:Occurrence Γ w,mass u=MCFG.value f o.tuple.flatten := by
  have eq : render (root (T:=T) (Γ.arity Γ.start)) [w]=w := by
    simp [render,root,Γ.start_arity,WNPlane.Contexts.block]
  obtain ⟨t,total,all⟩ := tree wn f a b ownBound branchBound (show Γ.Derives Γ.start [w] from ok) .start
  rw [eq] at all
  exact ⟨t,by simpa using total,all⟩

#print axioms tree
#print axioms accepted
end WellNestedWordProblem.OrderedBranch.Marked

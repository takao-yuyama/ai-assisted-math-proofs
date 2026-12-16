import WNPlaneLift
import WNStandardGrammar
import ThreeTreeParse
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod

/-! Interchange in a finite marked word family. A cut keeps its literal gaps
and replaces the marked node's components simultaneously. Its record includes
occurrences of empty components as well as the lengths on both sides. -/
namespace WellNestedWordProblem.MarkedExchange
open WellNestedWordProblem.ThreeTree (nsum)
open WellNestedWordProblem.ThreeTree.Grammar (Context Pick plug holes markWeight branchCap rankCap)
open WellNestedWordProblem.WellNestedInsertion (Slot RawLanguage)
variable {T N : Type}

/-- The fixed prefix and, for every child component occurrence, the literal gap
immediately following that occurrence. -/
structure ContextGaps (T : Type) where
  front : List T
  afters : List (Nat × List T)

def pieces : Context T → ContextGaps T
  | [] => ⟨[],[]⟩
  | .inl t :: c => let g := pieces c; ⟨t :: g.front,g.afters⟩
  | .inr j :: c => let g := pieces c; ⟨[],(j,g.front)::g.afters⟩

def write (g : ContextGaps T) (v : Nat → List T) : List T :=
  g.front ++ g.afters.flatMap (fun (j,w) => v j ++ w)

theorem write_pieces (c : Context T) (v : Nat → List T) : write (pieces c) v = plug c v := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    cases x <;> simp [pieces,write,plug,List.append_assoc] at ih ⊢ <;> exact ih

theorem slots (c : Context T) : (pieces c).afters.map Prod.fst = holes c := by
  induction c with
  | nil => rfl
  | cons x c ih => cases x <;> simp [pieces,holes] at * <;> exact ih

/-- Actual word intervals. A coordinate encodes the component number first,
its word length second, and the length of the literal gap third. -/
def layout (g : ContextGaps T) (v : Nat → List T) : List (Nat × Nat × Nat) :=
  g.afters.map (fun (j,w) => (j,(v j).length,w.length))

private theorem pieces_bounded (g : ContextGaps T) (v : Nat → List T) :
    g.front.length ≤ (write g v).length ∧
    ∀ j gap, (j,gap) ∈ g.afters →
      (v j).length ≤ (write g v).length ∧ gap.length ≤ (write g v).length := by
  constructor
  · simp [write]
  · intro j w h
    have found (ls : List (Nat × List T)) (hw : (j,w) ∈ ls) :
        (v j ++ w).length ≤ (ls.flatMap (fun (a,s) => v a ++ s)).length := by
      induction ls with
      | nil => contradiction
      | cons z zs ih =>
        rcases List.mem_cons.mp hw with eq | hl
        · subst z; simp
        · exact (ih hl).trans (by simp; omega)
    have a := found g.afters h
    simp only [List.length_append] at a
    simp only [write,List.length_append]
    omega

abbrev Triple (k n : Nat) := Fin (k+1) × Fin (n+1) × Fin (n+1)
abbrev Code (S : Type) (k n : Nat) :=
  S × Fin (n+1) × Fin (k+1) × (Fin k → Option (Triple k n))

private def record (lab : S) (k n : Nat) (g : ContextGaps T) (v : Nat → List T)
    (len : (write g v).length = n) (sz : g.afters.length ≤ k)
    (small : ∀ j w, (j,w) ∈ g.afters → j < k) : Code S k n :=
  let bound := pieces_bounded g v
  (lab,⟨g.front.length,by have := bound.1; omega⟩,⟨g.afters.length,by omega⟩,
    fun i => if h : i.val < g.afters.length then
      let p := g.afters[i.val]
      let hb := bound.2 p.1 p.2 (List.getElem_mem h)
      some (⟨p.1,by exact Nat.lt_succ_of_lt (small p.1 p.2 (List.getElem_mem h))⟩,
        ⟨(v p.1).length,by have := hb.1; omega⟩,⟨p.2.length,by have := hb.2; omega⟩)
    else none)

private def unpack (q : Code S k n) : List (Nat × Nat × Nat) :=
  (List.ofFn (fun i : Fin q.2.2.1.val =>
    ((q.2.2.2 ⟨i.val,by have := i.isLt; have := q.2.2.1.isLt; omega⟩).map
      (fun p => (p.1.val,p.2.1.val,p.2.2.val))).getD (0,0,0)))

private theorem unpack_record (lab : S) (k n : Nat) (g : ContextGaps T) (v : Nat → List T)
    (len : (write g v).length = n) (sz : g.afters.length ≤ k)
    (small : ∀ j w, (j,w) ∈ g.afters → j < k) :
    unpack (record lab k n g v len sz small) = layout g v := by
  apply List.ext_getElem (by simp [unpack,record,layout])
  intro i hi hi'
  simp [unpack,record,layout]

/-- One decomposition per word; a word remains in the language when its literal
gaps are kept and a same-code donor supplies the strings of all the holes. -/
structure Exchange (T : Type) where
  context : ContextGaps T
  child : Nat → List T

def Exchange.indices (e : Exchange T) := e.context.afters.map Prod.fst
def Exchange.inside (e : Exchange T) (f : T → Nat) := nsum e.indices (fun j => nsum (e.child j) f)
def Exchange.fill (e donor : Exchange T) := write e.context donor.child

private theorem card_code [Fintype S] (k n : Nat) :
    Fintype.card (Code S k n) =
      Fintype.card S * ((n+1) * ((k+1) * (((k+1)*((n+1)*(n+1))+1)^k))) := by
  simp [Code,Triple]

/-- A deterministic fixed-length interchange partition. Terminals carry independent
Boolean marks; all resulting statements about membership forget the marks. The
color count is a polynomial in n of degree at most 2k+1, for constants determined
by the grammar. A common color guarantees identical *ordered* intervals. -/
theorem of_wellNested [Finite T] [Nonempty T] {L : WellNestedMCFG.Language T}
    (wn : WellNestedMCFG.IsWellNestedMCFL L) :
    ∃ k B D : Nat, 0 < k ∧ 0 < B ∧
    ∀ (n : Nat) (I : Type) (words : I → List (T × Bool)),
      (∀ i, (words i).length = n) → (∀ i, (words i).map Prod.fst ∈ L) →
      let f := fun t : T × Bool => if t.2 then 1 else 0
      (∀ i, 2 ≤ nsum (words i) f) →
      ∃ (q : I → Fin (D * ((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k)))))
        (cut : I → Exchange (T × Bool)),
      (∀ i, (cut i).fill (cut i) = words i ∧ (cut i).indices.length ≤ k ∧
        (cut i).indices.Nodup ∧ nsum (words i) f ≤ 2*B*(cut i).inside f ∧
        2*(cut i).inside f ≤ nsum (words i) f) ∧
      ∀ i j, q i = q j →
        (cut i).context.front.length = (cut j).context.front.length ∧
        layout (cut i).context (cut i).child = layout (cut j).context (cut j).child ∧
        ((cut i).fill (cut j)).map Prod.fst ∈ L := by
  classical
  let t : T × Bool := (Classical.choice ‹Nonempty T›,false)
  have marked := WNPlane.inverse_letters wn (Prod.fst : T × Bool → T)
    (fun x => (x,false)) (fun _ => rfl)
  obtain ⟨V,syms,tab,s,full,linear,lang⟩ := WellNestedWordProblem.StandardGrammar.standard_of_wellNested marked
  let : Finite V := Finite.of_surjective (fun i : Fin syms.length => syms[i.val]) (fun x => by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (full x)
    exact ⟨⟨i,hi⟩,e⟩)
  let : Finite (Slot V (T × Bool)) := Finite.of_injective
    (fun x : Slot V (T × Bool) => match x with | .literal a => Sum.inr a | .name a => Sum.inl a)
    (by intro x y eq; cases x <;> cases y <;> simp_all)
  let : Fintype (Slot V (T × Bool)) := Fintype.ofFinite _
  let rs := tab.map (WellNestedWordProblem.ThreeTree.Standard.Production.compile · t)
  have safe (π) (hp : π ∈ rs) : WellNestedWordProblem.WellNestedInsertion.Rule.Linear π := by
    obtain ⟨p,hOrig,rfl⟩ := List.mem_map.mp hp
    exact p.compile_linear _ (linear p hOrig)
  have equiv (w) : RawLanguage rs s w ↔ w.map Prod.fst ∈ L :=
    (WellNestedWordProblem.ThreeTree.Standard.compile_language tab t s w).trans (lang w)
  let k := rankCap rs
  let B := branchCap rs
  let S := Slot V (T × Bool)
  refine ⟨k,B,Fintype.card S,by simp [k,rankCap],by simp [B,branchCap],?_⟩
  intro n I ws length accepted f enough
  let pick (i : I) := (WellNestedWordProblem.ThreeTree.Grammar.extract safe f (by intro x; simp [f]; split <;> decide)
    (ws i) ((equiv _).mpr (accepted i)) (enough i)).some
  let cut (i : I) : Exchange (T × Bool) := ⟨pieces (pick i).ctx,(pick i).xs⟩
  have join (i) : (cut i).fill (cut i) = ws i := (write_pieces ..).trans (pick i).rebuild
  have order (i) : (cut i).indices = holes (pick i).ctx := slots _
  have sz (i) : (cut i).context.afters.length ≤ k := by
    have l := WellNestedWordProblem.ThreeTree.Grammar.hole_bound _ (pick i).distinct (pick i).bounds
    simpa only [←order,Exchange.indices,List.length_map] using l
  have sm (i) (j : Nat) (w : List (T × Bool)) (h : (j,w)∈(cut i).context.afters) : j<k := by
    apply (pick i).bounds
    rw [←order]
    exact List.mem_map_of_mem h
  let rc (i : I) : Code S k n := record (pick i).label k n (cut i).context (cut i).child
    (congrArg List.length (join i) |>.trans (length i)) (sz i) (sm i)
  let enumerate := Fintype.equivFinOfCardEq (card_code (S := S) k n)
  refine ⟨fun i => enumerate (rc i),cut,?_,?_⟩
  · intro i
    refine ⟨join i,by rw [Exchange.indices,List.length_map]; exact sz i, order i ▸ (pick i).distinct,?_,?_⟩
    · simpa only [Exchange.inside,order,markWeight,B,cut] using (pick i).lower
    · simpa only [Exchange.inside,order,markWeight,B,cut] using (pick i).upper
  · intro i j same
    have e := enumerate.injective same
    have lab : (pick i).label = (pick j).label := congrArg Prod.fst e
    refine ⟨congrArg (fun x : Code S k n => x.2.1.val) e,?_,?_⟩
    · have dec (u : I) : unpack (rc u) = layout (cut u).context (cut u).child :=
        unpack_record _ k n _ _ _ (sz u) (sm u)
      exact (dec i).symm.trans ((congrArg unpack e).trans (dec j))
    · apply (equiv _).mp
      change RawLanguage rs s (write (pieces (pick i).ctx) (pick j).xs)
      rw [write_pieces]
      exact (pick i).admits _ (lab ▸ (pick j).realized)

#print axioms of_wellNested

end WellNestedWordProblem.MarkedExchange

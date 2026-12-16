import WNQuotientChartStreams
import WNQuotientChartPositions

/-! The three streams recover every local label and the entire ordered
chart. The list of children is parsed using the number of ports. -/
namespace WellNestedWordProblem.Quotient.StreamRecovery
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionPartition
  WellNestedWordProblem.Quotient.CompressedRules WellNestedWordProblem.Quotient.Sketch WellNestedWordProblem.Quotient.ChartStreams WellNestedWordProblem.Quotient.ChartSketches
  WellNestedWordProblem.Quotient.LinearPorts WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.SlotTemplate WellNestedWordProblem.Quotient.ChartPositions
variable {N T : Type} {G : Grammar T N}

abbrev Label (N : Type) := N × List N × List (List Variable) × List Nat
def label (p : Piece G) : Label N := (p.root,p.ports,shape p.terms,(slots p).map List.length)

private theorem slots_count (p : Piece G) :
    ((shape p.terms).map (fun t => t.length+1)).sum=(slots p).length := by
  simp [slots,shape,List.length_flatMap,List.map_map,Function.comp_def,runs]

theorem rows {rs ss : List (Piece G)}
    (rval : ∀p∈rs,Linear p ∧ Packed k B p) (sval : ∀p∈ss,Linear p ∧ Packed k B p)
    (heads : names rs=names ss) (routing : routes k B rs=routes k B ss)
    (lengths : rs.flatMap (fun p=>(slots p).map List.length)=ss.flatMap (fun p=>(slots p).map List.length)) :
    rs.map label=ss.map label := by
  have ns := congrArg undelimit heads
  have cs := congrArg undelimit routing
  simp only [names,decoded] at ns
  simp only [routes,decoded] at cs
  clear heads routing
  induction rs generalizing ss with
  | nil => cases ss <;> simp_all
  | cons p ps ih =>
    cases ss with
    | nil => simp at ns
    | cons q qs =>
      obtain ⟨np,nt⟩ := List.cons.inj ns
      obtain ⟨roots,ports⟩ := List.cons.inj np
      obtain ⟨zp,zt⟩ := List.cons.inj cs
      obtain ⟨lp,rp⟩ := rval p (by simp)
      obtain ⟨lq,rq⟩ := sval q (by simp)
      have a := represents rp
      have b := represents rq
      have plan := code_list a.valid b.valid zp
      have sh : shape p.terms=shape q.terms := by rw [←recovered a lp,←recovered b lq,ports,plan]
      obtain ⟨sl,tl⟩ := List.append_inj lengths (by simpa only [List.length_map,←slots_count] using congrArg (fun x : List (List Variable) => (x.map (fun t=>t.length+1)).sum) sh)
      have lab : label p=label q := by simp [label,roots,ports,sh,sl]
      exact congrArg₂ List.cons lab (ih (fun a h=>rval a (by simp [h])) (fun a h=>sval a (by simp [h])) tl nt zt)

inductive Parsed (N : Type) where
  | node (data : Label N) (children : List (Parsed N))

mutual
def parseTree : Tree G→Parsed N | .node p cs => .node (label p) (parseForest cs)
def parseForest : List (Tree G)→List (Parsed N) | [] => [] | t::ts => parseTree t::parseForest ts
end

theorem forest_map (cs : List (Tree G)) : parseForest cs=cs.map parseTree := by
  induction cs with | nil => rfl | cons t ts ih => simp [parseForest,ih]

def push (data : Label N) (ts : List (Parsed N)) : List (Parsed N) :=
  .node data (ts.take data.2.1.length)::ts.drop data.2.1.length

theorem parse {t : Tree G} (ok : Valid t) (base : List (Parsed N)) :
    ((pieces t).map label).foldr push base=parseTree t::base := by
  induction ok generalizing base with
  | node p cs names values lower ih =>
    have run (ts : List (Tree G)) (ht : ∀s∈ts,∀b,((pieces s).map label).foldr push b=parseTree s::b) :
        ((forest ts).map label).foldr push base=parseForest ts++base := by
      induction ts with
      | nil => rfl
      | cons s ts is =>
        simp only [forest,List.map_append,List.foldr_append,parseForest,List.cons_append]
        rw [ht s (by simp),is (fun u h => ht u (by simp [h]))]
    have count : p.ports.length=(parseForest cs).length := by rw [forest_map,←names]; simp
    simp only [pieces,List.map_cons,List.foldr_cons,parseTree]
    rw [run cs ih]
    simp [push,label,count]

theorem matching {t u : Tree G} (vt : Valid t) (vu : Valid u) (eq : parseTree t=parseTree u) : Same t u := by
  induction vt generalizing u with
  | node p cs names vals lower ih =>
    cases vu with
    | node q ds names' vals' lower' =>
      obtain ⟨lab,kids⟩ := Parsed.node.inj eq
      obtain ⟨h₁,h₂,h₃,h₄⟩ : p.root=q.root ∧ p.ports=q.ports ∧ shape p.terms=shape q.terms ∧
          (slots p).map List.length=(slots q).map List.length := by simpa [label] using lab
      apply Same.node h₁ h₂ h₃ h₄
      have loop (xs ys : List (Tree G)) (h : parseForest xs=parseForest ys)
          (lx : ∀s∈xs,∀{u},Valid u→parseTree s=parseTree u→Same s u)
          (ly : ∀u∈ys,Valid u) : List.Forall₂ Same xs ys := by
        induction xs generalizing ys with
        | nil => cases ys <;> simp_all [parseForest]
        | cons x xs ik =>
          cases ys with
          | nil => simp [parseForest] at h
          | cons y ys =>
            obtain ⟨hd,tl⟩ := List.cons.inj h
            exact .cons (lx x (by simp) (ly y (by simp)) hd)
              (ik ys tl (fun s h=>lx s (by simp [h])) (fun s h=>ly s (by simp [h])))
      exact loop cs ds kids (fun s h _ hu eq => ih s h hu eq) lower'

theorem same {t u : Tree G} (vt : Valid t) (vu : Valid u)
    (eq : (pieces t).map label=(pieces u).map label) : Same t u := by
  have h := congrArg (fun xs : List (Label N) => xs.foldr push []) eq
  exact matching vt vu (List.cons.inj ((parse vt []).symm.trans (h.trans (parse vu [])))).1

#print axioms rows
#print axioms same
end WellNestedWordProblem.Quotient.StreamRecovery

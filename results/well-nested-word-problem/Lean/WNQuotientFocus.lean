import WNQuotientSplice
import WNQuotientLiteralSlots

/-! Locate any selected region in an actual derivation. Its complete
exterior is itself a linear one-hole fragment. A compatible donor can
therefore substitute just that region at its actual position. -/
namespace WellNestedWordProblem.Quotient.Focus
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionPartition
  WellNestedWordProblem.Quotient.Splice WellNestedWordProblem.Quotient.LinearPorts WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.ManyRegions
variable {T N : Type} {G : Grammar T N}

private def frozen (t : Tree G) : Piece G := literal (payload t).root (output (payload t)) (derives (payload t))
private theorem frozen_out (t : Tree G) : output (frozen t)=output (payload t) := literal_out .. 

structure Around (p top c : Piece G) : Prop where
  root : c.root=top.root
  port : c.ports=[p.root]
  fills : c.fills=[output p]
  reconstruct : output c=output top
  linear : Linear c

theorem focus (t : Tree G) (vt : Valid t) (linear : ∀p∈pieces t,Linear p) (p : Piece G) (member : p∈pieces t) :
    ∃c : Piece G,Around p (payload t) c := by
  induction vt generalizing p with
  | node parent cs names values _ ih =>
    change p∈parent::forest cs at member
    rcases List.mem_cons.mp member with rfl|lower
    · exact ⟨boundary p.root (output p) (derives p),rfl,rfl,rfl,output_boundary ..,stopped ..⟩
    · rw [forest_flat] at lower
      obtain ⟨u,hu,pu⟩ := List.mem_flatMap.mp lower
      have lowu : ∀q∈pieces u,Linear q := by
        intro q hq; apply linear q
        change q∈parent::forest cs
        rw [forest_flat]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,hu,hq⟩)
      obtain ⟨c,hit⟩ := ih u hu lowu p pu
      obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp hu
      let children := left.map frozen++c::right.map frozen
      have heads : children.map Piece.root=parent.ports := by
        rw [eq,List.map_append,List.map_cons] at names
        simpa [children,List.map_map,Function.comp_def,frozen,literal,hit.root] using names
      have words : children.map output=parent.fills := by
        rw [eq,List.map_append,List.map_cons] at values
        simpa [children,List.map_map,Function.comp_def,frozen_out,hit.reconstruct] using values
      have one (l : List (Tree G)) : (l.map frozen).flatMap Piece.ports=[] := by
        simp [List.flatMap_map,frozen,literal]
      have fill (l : List (Tree G)) : (l.map frozen).flatMap Piece.fills=[] := by
        simp [List.flatMap_map,frozen,literal]
      refine ⟨splice parent children heads,rfl,?_,?_,?_,?_⟩
      · change children.flatMap Piece.ports=[p.root]
        simp [children,one,hit.port]
      · change children.flatMap Piece.fills=[output p]
        simp [children,fill,hit.fills]
      · rw [output_splice,words]; rfl
      · apply linear_splice _ _ _ (linear parent (List.mem_cons_self ..))
        intro q hq
        simp only [children,List.mem_append,List.mem_cons] at hq
        rcases hq with l|rfl|r
        · obtain ⟨z,_,rfl⟩ := List.mem_map.mp l; exact literal_lin ..
        · exact hit.linear
        · obtain ⟨z,_,rfl⟩ := List.mem_map.mp r; exact literal_lin ..

theorem swap {p top c donor : Piece G} (outside : Around p top c)
    (name : donor.root=p.root) (holes : donor.ports=p.ports) :
    G.Derives top.root (evalTerms [evalTerms p.fills donor.terms] c.terms) := by
  rw [←outside.root]
  apply c.sound.2
  rw [outside.port,←name]
  exact .cons (donor.sound.2 p.fills (holes.symm ▸ p.valid)) .nil

theorem separate_in_accepted {A : N} {ws : Tuple T} (der : G.Derives A ws) (f charge : T→Nat) {M B a k : Nat}
    (positive : 0<M) (wn : G.WellNested) (rank : ∀A,G.arity A≤k)
    (bounds : ∀p∈G.rules,p.body.length≤B ∧ MCFG.value f (terminals p.terms)≤a)
    (enough : 3*(B*(M-1)+a)*MCFG.value charge ws.flatten+2*(M-1)<2*MCFG.value f ws.flatten) :
    ∃p c top : Piece G,top.root=A ∧ output top=ws ∧ Around p top c ∧
      (slots p).length≤3*k ∧ M≤MCFG.value f (slots p).flatten ∧ MCFG.value f (slots p).flatten≤B*(M-1)+a ∧
      MCFG.value charge (slots p).flatten=0 ∧ p.ports.length≤2 ∧ Linear p := by
  obtain ⟨cut,root,result,st⟩ := partition f positive wn bounds der
  obtain ⟨supply,mass⟩ := WellNestedWordProblem.Quotient.ManyRegions.supply st
  have many : MCFG.value charge (output cut.top).flatten<(good (forest cut.children)).length := by
    by_contra! no
    have eq := Nat.mul_le_mul_left (B*(M-1)+a) (supply.trans (Nat.mul_le_mul_left 3 no))
    rw [result] at mass no
    rw [result] at eq
    nlinarith
  obtain ⟨p,mem,two,lo,hi,none⟩ := avoids st charge many
  have lin := st.portLinearity p (by simp [mem])
  have wd := width rank (budget_of_linear lin) two
  have witness := focus (enclose cut) (sealed cut) st.portLinearity p (List.mem_cons_of_mem _ mem)
  obtain ⟨c,exterior⟩ := witness
  exact ⟨p,c,cut.top,root,result,exterior,wd,(slots_weight f p).symm ▸ lo,(slots_weight f p).symm ▸ hi,(slots_weight charge p).trans none,two,lin⟩

#print axioms focus
#print axioms separate_in_accepted
end WellNestedWordProblem.Quotient.Focus

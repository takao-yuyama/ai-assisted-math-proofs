import WNQuotientChartPositions

/-! Two region trees with the same complete structural record admit
simultaneous substitution of any collection of regions. Each coordinate
of the resulting word uses the entry of exactly that receiving or donor
word at the same physical position. -/
namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots
open WellNestedWordProblem.Quotient.SlotTemplate (shape)
variable {N T A:Type} {G:Grammar T N}

abbrev Joint (T:Type) := Tagged (T×T)
def leftCell : Joint T→Tagged T := Prod.map id Prod.fst
def rightCell : Joint T→Tagged T := Prod.map id Prod.snd
def decideCell (take:Address→Bool) (x:Joint T) := if take x.1.1 then x.2.2 else x.2.1

private theorem zip_columns {u v:List T} (len:u.length=v.length) :
    (u.zip v).map Prod.fst=u ∧ (u.zip v).map Prod.snd=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      obtain ⟨l,r⟩ := ih (by simpa using len)
      exact ⟨congrArg (x::·) l,congrArg (y::·) r⟩

private theorem aligned {p q:Piece G} (eq:(slots p).map List.length=(slots q).map List.length) (j:ℕ) :
    ((slots p).getD j []).length=((slots q).getD j []).length := by
  have a := WNPlane.getD_map List.length (slots p) j []
  have b := WNPlane.getD_map List.length (slots q) j []
  rw [eq] at a; exact a.symm.trans b

private theorem choose_stamp (take:Address→Bool) (addr:Address) (j k:ℕ) (w:List (T×T)) :
    (stamp addr j k w).map (decideCell take)=if take addr then w.map Prod.snd else w.map Prod.fst := by
  induction w generalizing k with
  | nil => cases take addr <;> rfl
  | cons x w ih => cases he:take addr <;> simp only [stamp,List.map_cons,decideCell,he,Bool.false_eq_true,
      ite_false,ite_true] <;> exact congrArg (_::·) (by simpa only [he,Bool.false_eq_true,ite_false,ite_true] using ih (k+1))

def Result (addr:Address) (left right:Tree G) :=
  ∃M:Tuple (Joint T),cmap leftCell M=paint addr left ∧ cmap rightCell M=paint addr right ∧
    ∀take:Address→Bool,G.Derives (payload left).root (cmap (decideCell take) M)

private theorem children {addr:Address} (i:ℕ) {c d:List (Tree G)}
    (s:List.Forall₂ Same c d)
    (lower:∀t∈c,∀u∈d,Same t u→∀j:ℕ,Result (j::addr) t u) :
    ∃z:List (Tuple (Joint T)),z.map (cmap leftCell)=paintList addr i c ∧ z.map (cmap rightCell)=paintList addr i d ∧
      ∀take:Address→Bool,List.Forall₂ G.Derives (c.map (fun t => (payload t).root)) (z.map (cmap (decideCell take))) := by
  induction s generalizing i with
  | nil => exact ⟨[],rfl,rfl,fun _ => .nil⟩
  | @cons t u c d same rest ih =>
    obtain ⟨m,left,right,gen⟩ := lower t (by simp) u (by simp) same i
    obtain ⟨ms,ls,rs,gens⟩ := ih (i+1) (fun x hx y hy eq j => lower x (by simp [hx]) y (by simp [hy]) eq j)
    exact ⟨m::ms,congrArg₂ List.cons left ls,congrArg₂ List.cons right rs,fun take => .cons (gen take) (gens take)⟩

theorem exchange (addr:Address) (left right:Tree G) (s:Same left right)
    (vl:Valid left) (vr:Valid right) : Result addr left right := by
  match left,right,s with
  | .node p c,.node q d,.node hr hp hs hl sc =>
    cases vl with | node _ _ headsL valsL validL =>
     cases vr with | node _ _ headsR valsR validR =>
      have lower (t) (inC:t∈c) (u) (inD:u∈d) (s:Same t u) (j:ℕ) : Result (j::addr) t u :=
        exchange (j::addr) t u s (validL t inC) (validR u inD)
      obtain ⟨z,l,r,hz⟩ := children (addr:=addr) 0 sc lower
      let W (j:ℕ) := ((slots p).getD j []).zip ((slots q).getD j [])
      let local_ (j:ℕ) := stamp addr j 0 (W j)
      have separate (j:ℕ) := zip_columns (aligned hl j)
      have L (j:ℕ) : (local_ j).map leftCell=stamp addr j 0 ((slots p).getD j []) := by
        change (stamp addr j 0 (W j)).map (Prod.map id Prod.fst)=_
        rw [stamp_map,(separate j).1]
      have R (j:ℕ) : (local_ j).map rightCell=stamp addr j 0 ((slots q).getD j []) := by
        change (stamp addr j 0 (W j)).map (Prod.map id Prod.snd)=_
        rw [stamp_map,(separate j).2]
      have mix (take:Address→Bool) (j:ℕ) : (local_ j).map (decideCell take)=if take addr then (slots q).getD j [] else (slots p).getD j [] := by
        rw [show local_ j=stamp addr j 0 (W j) from rfl,choose_stamp,(separate j).1,(separate j).2]
      refine ⟨assembleRows local_ z 0 (shape p.terms),?_,?_,?_⟩
      · rw [map_rows,l,funext L]; rfl
      · rw [map_rows,r,funext R,hs]; rfl
      · intro take
        change G.Derives p.root (cmap (decideCell take) _)
        rw [map_rows,funext (mix take)]
        have hz := hz take
        rw [headsL] at hz
        cases h:take addr with
        | false => simpa only [Bool.false_eq_true,ite_false,terminal_rows] using p.sound.2 _ hz
        | true => rw [hp] at hz; rw [hs,hr]; simpa only [ite_true,terminal_rows] using q.sound.2 _ hz
termination_by sizeOf left
decreasing_by
  have hi := List.sizeOf_lt_of_mem inC
  simp_wf
  omega

#print axioms exchange
end WellNestedWordProblem.Quotient.ChartPositions

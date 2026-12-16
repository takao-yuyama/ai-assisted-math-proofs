import WellNestedWordProblem.RelativeSurfaceMaps.MiddleGraphPorts

namespace WellNestedWordProblem.GraphPair.Whitehead.Displayed
variable {I E U:Type} {w:Multiword I E}
abbrev LocalType (w:Multiword I E):=Allowed (cyclicNext w) (cyclicDir w) Piece.Irreducible
variable (p:U→LocalType w)

abbrev port (u:U) (e:E) (b:Bool):=
  Socket (fun q:RosePiece w=>q.val.1) (cyclicNext w) (cyclicDir w) (p u).val (e,b)
abbrev EndsAt (e:E) (b:Bool):={u:U // port p u e b}
variable (crossing:∀e,EndsAt p e true≃EndsAt p e false)

noncomputable def other (u:U) (d:Direction E):U:=open Classical in
  match d.2 with
  | true=>if h:port p u d.1 true then ((crossing d.1) ⟨u,h⟩).val else u
  | false=>if h:port p u d.1 false then ((crossing d.1).symm ⟨u,h⟩).val else u

theorem other_pos (e:E) (u:EndsAt p e true):
    other p crossing u.val (e,true)=((crossing e) u).val:=by classical simp [other,u.property]

theorem other_neg (e:E) (u:EndsAt p e false):
    other p crossing u.val (e,false)=((crossing e).symm u).val:=by classical simp [other,u.property]

variable (fits:∀e (u:EndsAt p e true),BlockMatch (p u.val).val (e,true) (p ((crossing e) u).val).val)
include fits in
theorem backward (e:E) (u:EndsAt p e false):BlockMatch (p u.val).val (e,false) (p ((crossing e).symm u).val).val:=by
  simpa [opposite] using (fits e ((crossing e).symm u)).symm

noncomputable def readStar (u:U):IrredStars w:=by
  refine ⟨(p u,fun d=>p (other p crossing u d)),?_⟩
  rintro ⟨e,b⟩ has
  cases b
  · change BlockMatch (p u).val (e,false) (p (other p crossing u (e,false))).val
    rw [other_neg p crossing e ⟨u,has⟩];exact backward p crossing fits e ⟨u,has⟩
  · change BlockMatch (p u).val (e,true) (p (other p crossing u (e,true))).val
    rw [other_pos p crossing e ⟨u,has⟩];exact fits e ⟨u,has⟩

include crossing fits
variable [Fintype I] [Fintype E] [Finite U]
/-- The comparison uses the vertices and the actual directed edges of
a supplied finite middle graph, given by the two bijective socket
charts. Each local vertex piece is nonempty and irreducible. -/
theorem compare_diagram (M:FoldedMaximum w) (F:Type) (outgoing:F≃(Σu:U,{e:E // port p u e true}))
    (d:ℕ) (positive:0<d) (sheets:∀t:Tag w,Nat.card {u:U // t∈(p u).val.val.1}=d):
    ((Nat.card F:ℚ)-Nat.card U)/d≤((Nat.card ((system w).MiddleEdge M.count):ℚ)-Nat.card (Vertices M.count))/M.degree:=by
  let s:=readStar p crossing fits
  have flip (e:E) (u:EndsAt p e true): (system w).ordinary.pair (s u.val) e true=
      (system w).ordinary.pair (s ((crossing e) u).val) e false:=by
    change ((p u.val).val,(p (other p crossing u.val (e,true))).val)=
      ((p (other p crossing ((crossing e) u).val (e,false))).val,(p ((crossing e) u).val).val)
    rw [other_pos,other_neg,Equiv.symm_apply_apply]
  have bound:=compare_sockets M s d positive crossing flip sheets
  have count:Nat.card F=Nat.card (Σu:U,(system w).PositiveGerms (s u)):=Nat.card_congr outgoing
  simpa only [←count] using bound

#print axioms compare_diagram
end WellNestedWordProblem.GraphPair.Whitehead.Displayed

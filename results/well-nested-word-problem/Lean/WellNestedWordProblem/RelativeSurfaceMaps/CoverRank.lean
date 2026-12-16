import WNSurfaceGraphSchreierBasis
import Mathlib.SetTheory.Cardinal.NatCard
namespace WellNestedWordProblem.SurfaceGraph.Spanning
variable {V E:Type} {src dst:E→V} (T:Choice src dst)

abbrev offRoot:={v:V // v≠T.tree.root}
def edgeOf (v:offRoot T):{e:E // inTree T e}:=⟨T.bond v.val v.property,v.val,v.property,rfl⟩

theorem bond_bijective:Function.Bijective (edgeOf T):=by
  constructor
  · intro v w eq
    have eb:T.bond v.val v.property=T.bond w.val w.property:=congrArg Subtype.val eq
    have left:=T.joins v.val v.property
    have right:=T.joins w.val w.property
    rw [eb] at left
    apply Subtype.ext
    have cross (first:T.tree.parent v.val=w.val) (second:v.val=T.tree.parent w.val):False:=by
      have a:=T.tree.lower v.val v.property; have b:=T.tree.lower w.val w.property
      rw [first] at a; rw [←second] at b; omega
    rcases left with ⟨l,r⟩|⟨l,r⟩ <;> rcases right with ⟨l',r'⟩|⟨l',r'⟩
    · exact r.symm.trans r'
    · exact (cross (l.symm.trans l') (r.symm.trans r')).elim
    · exact (cross (r.symm.trans r') (l.symm.trans l')).elim
    · exact l.symm.trans l'
  · rintro ⟨_,v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩

theorem euler [Fintype V] [Fintype E]:
    Nat.card {e:E // ¬inTree T e}+Fintype.card V=Fintype.card E+1:=by
  classical
  have v:1+Nat.card (offRoot T)=Nat.card V:=by
    simpa only [Nat.card_sum, Nat.card_eq_fintype_card (α:={v:V // v=T.tree.root}),Fintype.card_subtype_eq] using Nat.card_congr (Equiv.sumCompl (fun v:V=>v=T.tree.root))
  have e:Nat.card {e:E // inTree T e}+Nat.card {e:E // ¬inTree T e}=Nat.card E:=by
    simpa only [Nat.card_sum] using Nat.card_congr (Equiv.sumCompl (inTree T))
  have matching:Nat.card (offRoot T)=Nat.card {e:E // inTree T e}:=Nat.card_congr (Equiv.ofBijective (edgeOf T) (bond_bijective T))
  rw [←Nat.card_eq_fintype_card (α:=V),←Nat.card_eq_fintype_card (α:=E)];omega

end WellNestedWordProblem.SurfaceGraph.Spanning
namespace WellNestedWordProblem.SurfaceGraph.Schreier
variable {X Q:Type} [Group Q] [Fintype Q] [Fintype X]
theorem cover_rank (π:FreeGroup X→*Q) (T:Tree π):
    (Nat.card (Name π T):ℤ)-1=(Fintype.card Q:ℤ)*((Fintype.card X:ℤ)-1):=by
  have size:=Spanning.euler T
  rw [Fintype.card_prod] at size
  have cast:(Nat.card (Name π T):ℤ)+Fintype.card Q=(Fintype.card Q:ℤ)*Fintype.card X+1:=by exact_mod_cast size
  linarith
#print axioms cover_rank
end WellNestedWordProblem.SurfaceGraph.Schreier

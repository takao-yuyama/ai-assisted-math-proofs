import WellNestedWordProblem.MalnormalSpecialQuotients.ConnectedCollarWalls
import WellNestedWordProblem.CubicalGeometry.CollarWallParity
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinDoubledWallSides

/-! Native Artin edges have two banks. Their joined wall classes
are distinct, so the class parity changes along the edge exactly
for those two classes. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Classical
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V} {a : L}
variable {δ M : ℕ}

def DevelopedEdge.bankEndpoint (d : DevelopedEdge X o a) (s : Bool) : sites X o :=
  if s then d.initial else d.terminal

def DevelopedEdge.nativeBank (d : DevelopedEdge X o a) (s : Bool) : ArtinNativeBank X o a :=
  (⟨QuotientGroup.mk d.initial.val,⟨d,rfl⟩⟩,s)

theorem DevelopedEdge.bank_representative_physical (d : DevelopedEdge X o a) (s : Bool) :
    (d.nativeBank s).representative.physicalWall=d.physicalWall := by
  exact congrArg (Sigma.mk a) (d.nativeBank s).representative_coset

theorem DevelopedEdge.native_bank_sites (d : DevelopedEdge X o a) (s : Bool) :
    (d.nativeBank s).sites=d.turnBank s :=
  turn_bank_eq_of_physical_wall _ _ (d.bank_representative_physical s) s

theorem DevelopedEdge.endpoint_on_own_bank (d : DevelopedEdge X o a) (s : Bool) :
    d.bankEndpoint s∈(d.nativeBank s).sites := by
  rw [d.native_bank_sites]
  cases s <;> rfl

theorem DevelopedEdge.metric_le_one (d : DevelopedEdge X o a) :
    (metric X o).d d.initial d.terminal≤1 := by
  change size E (d.initial.val⁻¹*d.terminal.val)≤1
  rw [d.advance,inv_mul_cancel_left]
  change size E (letter E (a,true))≤1
  simpa only [cons_eval,nil_eval,mul_one,List.length_cons,List.length_nil,Nat.zero_add] using
    size_le E [(a,true)]

abbrev ArtinBankWallType (D : ∀ a : L,Setoid (ArtinNativeBank X o a)) := Option (Σ a,Quotient (D a))

def classifyNativeBank (D : ∀ a : L,Setoid (ArtinNativeBank X o a))
    (b : PhysicalWall E×Bool) : ArtinBankWallType D :=
  if present : ∃ d : DevelopedEdge X o b.1.1,(QuotientGroup.mk d.initial.val : Index E b.1.1)=b.1.2 then
    some ⟨b.1.1,Quotient.mk (D b.1.1) (⟨b.1.2,present⟩,b.2)⟩ else none

theorem classify_native_bank_of_edge (D : ∀ a : L,Setoid (ArtinNativeBank X o a))
    (d : DevelopedEdge X o a) (s : Bool) :
    classifyNativeBank D (d.physicalWall,s)=some ⟨a,Quotient.mk (D a) (d.nativeBank s)⟩ := by
  have present : ∃ v : DevelopedEdge X o a,(QuotientGroup.mk v.initial.val : Index E a)=
      QuotientGroup.mk d.initial.val := ⟨d,rfl⟩
  unfold classifyNativeBank
  split
  · rfl
  · exact (‹¬ _› present).elim

def developedBankSign (b : PhysicalWall E×Bool) (x : sites X o) : Bool :=
  developedArtinSign b.1 x

theorem developed_bank_separators_finite (x y : sites X o) :
    (physicalSeparators (developedBankSign (X:=X) (o:=o)) x y).Finite := by
  have finite := (finitely_many_native_artin_separators (E:=E) x.val y.val).prod (Set.finite_univ (α:=Bool))
  exact finite.subset (fun _ h=>⟨h,Set.mem_univ _⟩)

theorem developed_banks_separate_edge (d : DevelopedEdge X o a) :
    physicalSeparators (developedBankSign (X:=X) (o:=o)) d.initial d.terminal=
      {(d.physicalWall,true),(d.physicalWall,false)} := by
  ext b
  obtain ⟨p,s⟩ := b
  have eq : developedArtinSign p d.initial≠developedArtinSign p d.terminal ↔ p=d.physicalWall := by
    change p∈physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.initial d.terminal ↔ _
    rw [developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge X o)]
    exact Set.mem_singleton_iff
  change (developedArtinSign p d.initial≠developedArtinSign p d.terminal) ↔ _
  rw [eq]
  cases s <;> simp

theorem developed_edge_bank_classes_distinct {T : Type}
    (S : BankTurnGeometry (metric X o) (ArtinNativeBank X o a) T I δ M)
    (banks : S.bank=ArtinNativeBank.sites)
    (hyp : Rips.FourPoint (metric X o) δ) (d : DevelopedEdge X o a) :
    S.wallClass (d.nativeBank true)≠S.wallClass (d.nativeBank false) := by
  intro equal
  have distinct : d.nativeBank true≠d.nativeBank false := by
    intro h
    exact Bool.noConfusion (congrArg Prod.snd h)
  have hx : d.initial∈S.bank (d.nativeBank true) := banks.symm ▸ d.endpoint_on_own_bank true
  have hy : d.terminal∈S.bank (d.nativeBank false) := banks.symm ▸ d.endpoint_on_own_bank false
  have far := S.distinct_banks_uniformly_apart hyp (geodesic X o)
    (S.wall_class_eq_iff.mp equal) distinct hx hy
  have near := d.metric_le_one
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_edge_bank_classes_distinct

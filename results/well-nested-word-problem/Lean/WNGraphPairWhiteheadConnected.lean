import WNGraphPairWhiteheadCutVertex
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type}

def SplitsBasis (w:Multiword I E) := ∃b:E→Bool,(∃e,b e=true) ∧ (∃e,b e=false) ∧
  ∀i,∃c:Bool,∀d∈w i,b d.1=c

def FullSupport (w:Multiword I E) := ∀e:E,∃i,∃d∈w i,d.1=e

theorem positive_mult [DecidableEq E] (a d:Direction E) (w:List (Direction E)) (mem:d∈w) (eq:d.1=a.1) :
    0<multiplicity a w := by
  induction w with
  | nil => simp at mem
  | cons h t ih =>
    rcases List.mem_cons.mp mem with rfl|yes
    · simp [multiplicity,eq]
    · have := ih yes; simp only [multiplicity]; omega

theorem Monochrome (s:Direction E→Bool) (opp:∀d,s (opposite d)=s d)
    (w:List (Direction E)) (edges:∀z∈ring w,s z.1=s z.2) : ∃c:Bool,∀d∈w,s d=c := by
  have aux (first p:Direction E) (l:List (Direction E)) (h:∀z∈chain first p l,s z.1=s z.2) :
      ∀d∈l,s d=s p := by
    induction l generalizing p with
    | nil => simp
    | cons v vs ih =>
      have hv:s v=s p := (h (opposite p,v) (by simp [chain])).symm.trans (opp p)
      intro z hz
      rcases List.mem_cons.mp hz with rfl|later
      · exact hv
      · exact (ih v (fun a ha=>h a (List.mem_cons_of_mem _ ha)) z later).trans hv
  cases w with
  | nil => exact ⟨false,by simp⟩
  | cons d ds =>
    refine ⟨s d,fun z hz=>?_⟩
    rcases List.mem_cons.mp hz with rfl|later
    · rfl
    · exact aux d d ds edges z later

theorem colors_opposite [DecidableEq E] [Fintype I] {w:Multiword I E} (min:Minimal w)
    (support:FullSupport w) (s:Direction E→Bool) (edges:∀i,∀z∈ring (w i),s z.1=s z.2) :
    ∀a,s (opposite a)=s a := by
  intro a
  by_contra ne
  let v (d:Direction E) := decide (s d=s a)
  have yes:v a=true := by simp [v]
  have no:v (opposite a)=false := by simp [v,ne]
  have trivial (i:I) : changes v (w i)=0 := by
    rw [←edge_mass]
    apply List.sum_eq_zero_iff.mpr
    intro n hn
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hn
    simp [crosses,v,edges i z hz]
  obtain ⟨i,d,inside,gen⟩:=support a.1
  have pos:=positive_mult a d _ inside gen
  have bound:=cut_bound min v a yes no
  simp_rw [trivial] at bound
  simp only [Finset.sum_const_zero,Nat.le_zero] at bound
  have upper:=Finset.single_le_sum (f:=fun j=>multiplicity a (w j)) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- A disconnected minimal Whitehead graph on full support gives a
nontrivial partition of the free basis on which all rows are separately
supported. This statement keeps the actual words. -/
theorem connected [DecidableEq E] [Fintype I] {w:Multiword I E} (min:Minimal w)
    (support:FullSupport w) (indecomp:¬SplitsBasis w) : ConnectedTurns w := by
  classical
  rintro c ⟨u,hu⟩ ⟨v,hv⟩
  by_contra gap
  have edges (i:I) (z:Turn E) (mem:z∈ring (w i)) : c z.1=c z.2 := by_contra fun ne=>gap ⟨i,z,mem,ne⟩
  have opp:=colors_opposite min support c edges
  let b (j:E) := c (j,true)
  have key (d:Direction E) : b d.1=c d := by
    rcases d with ⟨j,t⟩
    cases t
    · exact opp (j,false)
    · rfl
  apply indecomp
  refine ⟨b,⟨u.1,(key u).trans hu⟩,⟨v.1,(key v).trans hv⟩,fun i=>?_⟩
  obtain ⟨t,eq⟩:=Monochrome c opp (w i) (edges i)
  exact ⟨t,fun d hd=>(key d).trans (eq d hd)⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.connected

import WNGeometryCutVertexGroups

/-! A two-ended test orbit in a nested wall tree fixes a vertex if
every single wall eventually gives the same sign on its two tails.
The finite support of the limiting orientation follows from the
finitely many walls crossed in one step. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.NestedWallTree
attribute [local instance] Electric.Combing.toGroup
variable {G W:Type} [GroupLaw G] {S:System G W}

theorem fixed_of_same_tails (I:Invariant S) (d:G)
    (tails:∀w:W,∃b:Bool,∃N:Nat,∀n≥N,S.side w (d^n)=b ∧ S.side w (d⁻¹^n)=b) :
    ∃v:Vertex S,move I d v=v := by
  classical
  choose b N settle using tails
  have plus (w:W) (i:Nat) (t:Nat):S.side (pull I (d^i) w) (d^t)=(S.side w (d^(i+t)) ^^ S.side w (d^i)) := by
    rw [pull_side]; change (S.side w (d^i*d^t) ^^ S.side w (d^i))=_; rw [←pow_add]
  have moved (w:W) (i:Nat):b (pull I (d^i) w)=(b w ^^ S.side w (d^i)) := by
    let u:=pull I (d^i) w
    let t:=N u+N w
    have first: S.side u (d^t)=b u:=(settle u t (by dsimp [t]; omega)).1
    have last:S.side w (d^(i+t))=b w:=(settle w (i+t) (by dsimp [t]; omega)).1
    exact first.symm.trans ((plus w i t).trans (by rw [last]))
  have zero (w:W):S.side w 1=false := by change S.side w GroupLaw.one=false; rw [←I.origin,S.zero]
  obtain ⟨F,all⟩:=I.finiteAt d
  let R:=(F.map N).sum
  let pool:=F.flatMap (fun w=>(List.range (R+1)).map (fun i=>pull I (d^i)⁻¹ w))
  have finite:FiniteSupport b := by
    refine ⟨pool,?_⟩; intro w yes
    have found:∃n:Nat,S.side w (d^n)=true:=⟨N w,((settle w _ le_rfl).1).trans yes⟩
    let n:=Nat.find found
    have pos:n≠0:=by intro eq; have h:=Nat.find_spec found; change S.side w (d^n)=true at h; rw [eq,pow_zero,zero] at h; contradiction
    obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero pos
    have left:S.side w (d^i)=false := by
      have missed:=Nat.find_min found (show i < n by omega)
      simpa using missed
    have right:S.side w (d^(i+1))=true:=by have h:=Nat.find_spec found; change S.side w (d^n)=true at h; exact (congrArg (fun j:Nat=>S.side w (d^j)) hi).symm.trans h
    let u:=pull I (d^i) w
    have active:u∈F := by
      apply all; have e:=plus w i 1; simpa [u,right,left] using e
    have ub:b u=true:=by rw [moved,yes,left]; rfl
    have atStart:S.side u (d⁻¹^i)=false := by
      rw [show u=pull I (d^i) w from rfl,pull_side]
      change (S.side w (d^i*(d⁻¹^i)) ^^ S.side w (d^i))=false
      rw [inv_pow,mul_inv_cancel,zero,left]; rfl
    have short:i<N u:=by
      by_contra! late
      have hit:=(settle u i late).2; rw [atStart,ub] at hit; contradiction
    have bound:N u≤R:=List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem active)
    exact List.mem_flatMap.mpr ⟨u,active,List.mem_map.mpr
      ⟨i,List.mem_range.mpr (by omega),pull_restore I (d^i) w⟩⟩
  let v:Vertex S:=⟨b,fun u w=>⟨d^(N u+N w),(settle u _ (by omega)).1,(settle w _ (by omega)).1⟩,finite⟩
  refine ⟨v,Vertex.ext S (fun w=>?_)⟩
  change (b (pull I d w) ^^ S.side w d)=b w
  have one:=moved w 1
  rw [pow_one] at one; rw [one,xor_cancel]

#print axioms fixed_of_same_tails
end WellNestedWordProblem.Geometry.CyclicWallTree

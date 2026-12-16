import WNPathStageProduct
import WNPathForestPresentation

/-! Interpolation along arbitrary paths of a finite substitution graph.
The stage and all its parameter groups are chosen before the path. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.Factorization WellNestedWordProblem.PathEquations
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {I V E G T : Type} [Group G] [Finite I] [Finite V] [Finite E]

private def AtHeight [DecidableEq V] (src dst : E→V) (edge : E→Linear G I) (d : Stage G I) (h : ℕ) : Prop :=
  ∀ (v : ℕ→V) (f : ℕ→Linear G I) (l r : ℕ),
    (∀ i : ℕ, (l ≤ i) → (i < r) → f i ∈ Set.range edge ∧ Graph.Path src dst edge (v i) (v (i+1)) (f i)) →
    Fits (fun i j => j=i+1) (wordValue (Graph.tags v f)) h l r →
    d.Supports src dst edge (v l) (v r) (wordValue f l r)

private theorem next_height [DecidableEq V] (src dst : E→V) (edge : E→Linear G I)
    {d next : Stage G I} {h} (prev : AtHeight src dst edge d h)
    (step : Successor src dst edge d next) : AtHeight src dst edge next (h+1) := by
  intro v f l r letters tree
  let val := wordValue (Graph.tags v f)
  have inside (i j : ℕ) (li : l ≤ i) (jr : j ≤ r) (fit : Fits (fun a b => b=a+1) val h i j) :=
    prev v f i j (fun k ik kj => letters k (li.trans ik) (kj.trans_le jr)) fit
  rcases tree with old|⟨k,left,right⟩|⟨e,idem,run⟩
  · exact Stage.monotone step.oldRef step.oldPool (inside _ _ le_rfl le_rfl old)
  · have lk := (Fits.ordered val left).le
    have kr := (Fits.ordered val right).le
    rw [← (word_interval f).mul l k r lk kr]
    exact Stage.monotone step.binaryRef step.oldPool
      (Stage.binary_step src dst edge (inside _ _ le_rfl kr left) (inside _ _ lk le_rfl right))
  · let P (i j : ℕ) := Fits (fun a b => b=a+1) val h i j ∧ val i j=e
    have ordered (i j : ℕ) (ok : P i j) := Fits.ordered val ok.1
    have total := run.constant ordered (word_interval (Graph.tags v f)) idem (fun _ _ hp => hp.2)
    let a := wordValue f l r
    have fixed : Arrow.edge (v l) (v r) a.shape=e :=
      (Graph.tags_value v f (run.ordered ordered)).symm.trans total
    have eqs := Arrow.idempotent_edge (fixed ▸ idem)
    let s : Idem I := ⟨a.shape,eqs.2⟩
    obtain ⟨p,ne,members,product⟩ := run.pieces ordered (word_interval f)
    have bounded : ∀b∈p.map (fun z => wordValue f z.1 z.2),
        Linear.shape b=s.val ∧ d.Supports src dst edge (v l) (v l) b := by
      intro b hb
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      obtain ⟨lo,hi,ok⟩ := members z hz
      have child := (Graph.tags_value v f (ordered _ _ ok)).symm.trans (ok.2.trans fixed.symm)
      obtain ⟨first,last,shape⟩ := Arrow.edge.inj child
      refine ⟨shape,?_⟩
      simpa only [first,last,eqs.1] using inside _ _ lo hi ok.1
    have result := step.product (v l) s _ (by simpa using ne) bounded
    rw [product] at result
    simpa only [eqs.1] using result

theorem graph_interpolation (src dst : E→V) (edge : E→Linear G I)
    (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (Good : Block G→Prop) (sel : CanSelect Good) :
    ∃d : Stage G I, (∀b∈d.pool,Good b) ∧ ∀u v a, Graph.Path src dst edge u v a →
      d.Supports src dst edge u v a := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite I
  have inductionHeight (h : ℕ) : ∃d : Stage G I,(1 : Linear G I)∈d.refs ∧ (∀b∈d.pool,Good b) ∧ AtHeight src dst edge d h := by
    induction h with
    | zero =>
      let d : Stage G I := ⟨insert 1 (Set.range edge),(Set.finite_range edge).insert _,∅,Set.finite_empty⟩
      refine ⟨d,Set.mem_insert _ _,fun b hb => hb.elim,?_⟩
      intro v f l r valid base
      change r=l+1 at base
      subst r
      obtain ⟨mem,path⟩ := valid l le_rfl (Nat.lt_succ_self _)
      have s := Stage.base d src dst edge path (Set.mem_insert_of_mem _ mem)
      simpa [wordValue,WellNestedWordProblem.Factorization.letters] using s
    | succ h ih =>
      obtain ⟨d,one,good,prev⟩ := ih
      obtain ⟨next,valid,step⟩ := next_stage src dst edge tf m wp Good sel d good
      exact ⟨next,step.oldRef one,valid,next_height src dst edge prev step⟩
  obtain ⟨h,bound⟩ := edge_forest I V
  obtain ⟨d,one,good,cover⟩ := inductionHeight h
  refine ⟨d,good,?_⟩
  intro u v a path
  obtain ⟨vertex,f,n,start,finish,value,valid⟩ := Graph.presentation src dst edge path
  cases n with
  | zero =>
    have eq : a=1 := value.symm
    exact Stage.base d src dst edge path (eq ▸ one)
  | succ n =>
    have ok := cover vertex f 0 (n+1) (fun i _ hi => valid i hi)
      (bound vertex (fun i => (f i).shape) 0 (n+1) (Nat.zero_lt_succ _))
    simpa only [start,finish,value] using ok

#print axioms graph_interpolation
end WellNestedWordProblem.PathCoefficients.Families

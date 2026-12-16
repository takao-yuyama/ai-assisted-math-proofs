import SurfaceMCFGInterior

/-! Fundamental cycles relative to a spanning tree yield independent parity
tests on the finite set of wholly included faces. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley WellNestedWordProblem.SurfaceMCFG.Cells
open WellNestedWordProblem.SurfaceMCFG.Families (rank_bound)

theorem fundamental {g : Nat} {root : Vertex g} {vs : List (Vertex g)} {ts : List (Edge g)} (pos : 0<g) (tree : (primal g).Tree root vs ts) (e : Edge g)
    (ends : (primal g).Internal vs e) :
    ∃c : Chain g,∀u,u∉ts→evaluation c (delta u)=delta u e := by
  let x := (primal g).atEnd e true
  let y := (primal g).atEnd e false
  have path : (primal g).Reach (·∈ts) y x := .trans (.symm (tree.reaches ends.2)) (tree.reaches ends.1)
  obtain ⟨tail,last,inside⟩ := realize path
  let a := arcLetter (e,true)
  have step : pointArc x a=(e,true) := point_back _ _ rfl
  have eq : advance x a=y := (arc_end x a).symm.trans (congrArg arcEnd step)
  have closed : Null (a::tail) := (is_loop x _).mp (by
    change follow x ([a]++tail)=x; rw [follow_append]; change follow (advance x a) tail=x; rwa [eq])
  obtain ⟨c,_,same⟩ := fills_null closed x pos
  refine ⟨c,fun u hu => ?_⟩
  rw [←same]; change arcEval (delta u) (pointArc x a)+sumZ (walk (advance x a) tail) (arcEval (delta u))=_
  rw [step,eq]
  have zero (a : Arc g) (ha : a∈walk y tail) : arcEval (delta u) a=0 := by
    have neq : u≠a.1 := fun z => hu (z ▸ inside a ha)
    simp [arcEval,delta,neq]
  rw [sumZ_eq _ zero,sumZ_const,Int.mul_zero,Int.add_zero]; rfl

theorem inner_rank {g : Nat} {root : Vertex g} {vs : List (Vertex g)} {ts : List (Edge g)} (pos : 0<g) (k : List (Vertex g)) (exposed : (primal g).Exposed k)
    (tree : (primal g).Tree root vs ts) (vertices : ∀x,x∈vs ↔ x∈k) (trees : ts⊆(primal g).inside k) :
    (minus ((primal g).inside k) ts).length≤(wholeFaces k).length := by
  classical
  let es := (primal g).inside k
  let outsideTree := minus es ts
  have en := (primal g).inside_nodup k
  have cn : outsideTree.Nodup := minus_nodup en ts
  have chosen (e : Edge g) : ∃c : Chain g,e∈outsideTree→∀u,u∉ts→evaluation c (delta u)=delta u e := by
    by_cases ok : e∈outsideTree
    · have mem := ((primal g).mem_inside ..).mp (((mem_minus _ _ _).mp ok).1)
      obtain ⟨c,h⟩ := fundamental pos tree e ⟨(vertices _).mpr mem.1,(vertices _).mpr mem.2⟩
      exact ⟨c,fun _ => h⟩
    · exact ⟨[],fun h => False.elim (ok h)⟩
  let c := fun e => (chosen e).choose
  have coordinate (e) (he : e∈outsideTree) (u) (ut : u∉ts) :
      heightAt (c e) (coface u true)-heightAt (c e) (coface u false)=delta u e :=
    (chain_coordinate (c e) u).symm.trans ((chosen e).choose_spec he u ut)
  have support (e) (he : e∈outsideTree) (v : Vertex g) (out : v∉wholeFaces k) : heightAt (c e) v=0 := by
    apply height_outside pos k exposed _ _ v out
    intro u outside
    have uOut : u∉es := fun hu => outside (((primal g).mem_inside ..).mp hu)
    have not_e : u≠e := fun z => uOut (z ▸ ((mem_minus ..).mp he).1)
    rw [(chosen e).choose_spec he u (fun m => uOut (trees m))]
    simp [delta,not_e]
  let weight := fun (b : Edge g→Bool) (v : Vertex g) => sumZ outsideTree (fun e => if b e then heightAt (c e) v else 0)
  let bit := fun (b : Edge g→Bool) (v : Vertex g) => decide (weight b v%2=1)
  have eval (b : Edge g→Bool) (u : Edge g) (inside : u∈outsideTree) :
      weight b (coface u true)-weight b (coface u false)=(if b u then 1 else 0) := by
    unfold weight
    rw [←sumZ_sub]
    have terms (e) (he : e∈outsideTree) :
        (if b e then heightAt (c e) (coface u true) else 0)-(if b e then heightAt (c e) (coface u false) else 0)=
        delta u e*(if b e then 1 else 0) := by
      cases code : b e <;> simp [coordinate e he u ((mem_minus ..).mp inside).2]
    rw [sumZ_eq _ terms,sumZ_single outsideTree cn (fun e => if b e then 1 else 0) u]
    simp [inside]
  have van (b : Edge g→Bool) (v : Vertex g) (outer : v∉wholeFaces k) : weight b v=0 := by
    unfold weight
    rw [sumZ_eq _ (h := fun _ => 0) (fun e he => by simp [support e he v outer]),sumZ_const,Int.mul_zero]
  apply rank_bound outsideTree cn (wholeFaces k) bit
  intro a sa b sb same
  have all (v : Vertex g) : weight a v%2=weight b v%2 := by
    by_cases good : v∈wholeFaces k
    · have eq := same v good
      change decide (weight a v%2=1)=decide (weight b v%2=1) at eq
      by_cases aa : weight a v%2=1 <;> by_cases bb : weight b v%2=1 <;> simp [aa,bb] at eq <;> omega
    · rw [van a v good,van b v good]
  funext e
  by_cases member : e∈outsideTree
  · have left := all (coface e true); have right := all (coface e false)
    have i := eval a e member; have j := eval b e member
    cases aa : a e <;> cases bb : b e <;> simp [aa,bb] at i j ⊢ <;> omega
  · rw [sa _ member,sb _ member]

/-- A finite connected filled primal set has at least E−V+1 wholly
included faces. Their incident edge set is contained in the induced edges. -/
theorem euler_inner {g : Nat} (pos : 0<g) (k : List (Vertex g)) (kn : k.Nodup)
    (conn : (primal g).Connected k) (exposed : (primal g).Exposed k) (root : Vertex g) (hr : root∈k) :
    ((primal g).inside k).length+1≤k.length+(wholeFaces k).length := by
  let P := primal g
  let es := P.inside k
  have all (e : Edge g) : e∈es ↔ P.Internal k e := P.mem_inside k e
  have paths (v : Vertex g) (hv : v∈k) : P.Reach (·∈es) root v := (conn root hr _ hv).mono (fun e => (all e).mpr)
  obtain ⟨vs,ts,tree,same,sub⟩ := Mesh.spanning hr (fun e => (all e).mp) paths
  have bound := inner_rank pos k exposed tree same sub
  have t := tree.sizes
  have eq := ((List.perm_ext_iff_of_nodup t.1 kn).mpr same).length_eq
  have count := minus_length (P.inside_nodup k) t.2.1 sub
  change (minus es ts).length+ts.length=es.length at count
  change es.length+1≤_
  change (minus es ts).length≤_ at bound
  omega

end WellNestedWordProblem.SurfaceMCFG.Patches

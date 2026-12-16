import SurfaceMCFGPatches

/-! A finite connected edge set has a spanning tree. On its edges every
integer cochain is the gradient of a potential. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches.Mesh
variable {P : Mesh V E}

inductive Reach (P : Mesh V E) (use : E→Prop) : V→V→Prop where
  | refl (v) : Reach P use v v
  | edge (e) : use e→Reach P use (P.atEnd e true) (P.atEnd e false)
  | symm : Reach P use v w→Reach P use w v
  | trans : Reach P use v w→Reach P use w z→Reach P use v z

theorem Reach.step (b : Bool) {A : E→Prop} (e : E) (he : A e) : Reach P A (P.atEnd e b) (P.atEnd e (!b)) := by
  cases b with | false => exact .symm (.edge _ he) | true => exact .edge _ he

theorem Reach.mono {A B : E→Prop} (all : ∀e,A e→B e) (r : Reach P A v w) : Reach P B v w := by
  induction r with
  | refl => exact .refl _
  | edge e h => exact .edge e (all e h)
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j

theorem Reach.invariant {A : E→Prop} (f : V→T) (closed : ∀e,A e→f (P.atEnd e true)=f (P.atEnd e false))
    (r : Reach P A v w) : f v=f w := by
  induction r with
  | refl => rfl
  | edge e h => exact closed e h
  | symm _ ih => exact ih.symm
  | trans _ _ ih j => exact ih.trans j

inductive Tree (P : Mesh V E) (root : V) : List V→List E→Prop where
  | base : Tree P root [root] []
  | add {vs es} (t : Tree P root vs es) (e : E) (b : Bool) :
      P.atEnd e b∈vs → P.atEnd e (!b)∉vs → Tree P root (P.atEnd e (!b)::vs) (e::es)

theorem Tree.ends (h : Tree P root vs es) {e : E} (mem : e∈es) (b : Bool) : P.atEnd e b∈vs := by
  induction h with
  | base => cases mem
  | add t a dir first _ ih =>
    rcases List.mem_cons.mp mem with rfl | lower
    · cases dir <;> cases b <;> simp_all
    · exact List.mem_cons_of_mem _ (ih lower)

theorem Tree.sizes (h : Tree P root vs es) : vs.Nodup ∧ es.Nodup ∧ vs.length=es.length+1 ∧ root∈vs := by
  induction h with
  | base => simp
  | add t e b old new ih =>
    have fresh : e∉_ := fun he => new (t.ends he (!b))
    exact ⟨List.nodup_cons.mpr ⟨new,ih.1⟩,List.nodup_cons.mpr ⟨fresh,ih.2.1⟩,by simp [ih.2.2.1],by simp [ih.2.2.2]⟩

theorem Tree.reaches (h : Tree P root vs es) {v : V} (mem : v∈vs) : Reach P (·∈es) root v := by
  induction h generalizing v with
  | base => obtain rfl := List.mem_singleton.mp mem; exact .refl _
  | @add vs es t e b old _ ih =>
    have lift {x} (r : Reach P (·∈es) root x) : Reach P (·∈e::es) root x := r.mono (fun _ m => List.mem_cons_of_mem e m)
    rcases List.mem_cons.mp mem with rfl | lower
    · exact .trans (lift (ih old)) (.step b e (by simp))
    · exact lift (ih lower)

/-- Prescribing arbitrary edge differences on a tree is consistent. -/
theorem Tree.potential (h : Tree P root vs es) (w : E→Int) :
    ∃f : V→Int,∀e∈es,w e=f (P.atEnd e true)-f (P.atEnd e false) := by
  classical
  induction h with
  | base => exact ⟨fun _ => 0,by simp⟩
  | @add vs es t e b old fresh ih =>
    obtain ⟨base,ok⟩ := ih
    let z := P.atEnd e (!b)
    let parent := P.atEnd e b
    let value := if b then base parent-w e else base parent+w e
    let f := fun x => if x=z then value else base x
    have untouched (x) (mem : x∈vs) : f x=base x := by
      have ne : x≠z := fun eq => fresh (show z∈vs from eq ▸ mem)
      simp [f,ne]
    refine ⟨f,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | inside
    · have pa := untouched parent old
      have ch : f z=value := by simp [f]
      cases b <;> simp only [parent,z,Bool.not_true,Bool.not_false] at pa ch <;>
        simp only [value,parent,Bool.false_eq_true,ite_false,ite_true] at ch <;> omega
    · rw [untouched _ (t.ends inside true),untouched _ (t.ends inside false)]
      exact ok _ inside

def Connected (P : Mesh V E) (k : List V) := ∀x∈k,∀y∈k,Reach P (P.Internal k) x y

theorem spanning {K : List V} {A : List E} {root : V} (rootIn : root∈K)
    (all : ∀e∈A,P.Internal K e) (reach : ∀v∈K,Reach P (·∈A) root v) :
    ∃vs es,Tree P root vs es ∧ (∀v,v∈vs↔v∈K) ∧ es⊆A := by
  classical
  let rec extend (vs : List V) (es : List E) (t : Tree P root vs es) (vsK : vs⊆K) (esA : es⊆A) :
      ∃ws fs,Tree P root ws fs ∧ (∀v,v∈ws↔v∈K) ∧ fs⊆A := by
    by_cases finished : ∀v∈K,v∈vs
    · exact ⟨vs,es,t,fun v => ⟨fun h => vsK h,finished v⟩,esA⟩
    · have cross : ∃e∈A,∃b : Bool,P.atEnd e b∈vs ∧ P.atEnd e (!b)∉vs := by
        apply Classical.byContradiction
        intro none
        apply finished
        intro v hv
        let mem := fun x => decide (x∈vs)
        have inv (e : E) (he : e∈A) : mem (P.atEnd e true)=mem (P.atEnd e false) := by
          by_cases a : P.atEnd e true∈vs <;> by_cases b : P.atEnd e false∈vs <;> simp [mem,a,b]
          · exact none ⟨e,he,true,a,b⟩
          · exact none ⟨e,he,false,b,a⟩
        have eq := (reach v hv).invariant mem inv
        simpa [mem,t.sizes.2.2.2] using eq.symm
      obtain ⟨e,he,b,old,new⟩ := cross
      have hi := all e he
      have keep : P.atEnd e (!b)∈K := by cases b with | false => exact hi.1 | true => exact hi.2
      let little := t.add e b old new
      have sub : P.atEnd e (!b)::vs ⊆ K := fun _ z => (List.mem_cons.mp z).elim (fun eq => eq ▸ keep) (fun a => vsK a)
      have smaller : K.length-(P.atEnd e (!b)::vs).length<K.length-vs.length := by
        have size := little.sizes.1.length_le_of_subset sub
        simp only [List.length_cons] at size ⊢; omega
      exact extend _ _ little sub (fun _ z => (List.mem_cons.mp z).elim (fun eq => eq ▸ he) (fun h => esA h))
  termination_by K.length-vs.length
  exact extend [root] [] .base (by simpa) (by simp)

end WellNestedWordProblem.SurfaceMCFG.Patches.Mesh

import WNGeometryAmalgamRelation
import MullerSchuppTriangulation

/-! Finite sets of allowed group values for binary derivation trees.
Grafting along values preserves a fixed set of possible internal values. -/
namespace WellNestedWordProblem.Geometry.AmalgamGrammar
open MullerSchupp.FiniteCFGAssembly
variable {G T U : Type} [Group G]

def value (ev:T→G) (w:List T) := (w.map ev).prod
@[simp] theorem value_nil (ev:T→G) : value ev []=1 := rfl
@[simp] theorem value_cons (ev:T→G) (a:T) (w:List T) : value ev (a::w)=ev a*value ev w := rfl
@[simp] theorem value_single (ev:T→G) (a:T) : value ev [a]=ev a := by simp
@[simp] theorem value_append (ev:T→G) (u v:List T) : value ev (u++v)=value ev u*value ev v := by simp [value]

inductive Tiled (ev:T→G) (pool:List G) : List T→Prop where
  | empty (h : 1∈pool) : Tiled ev pool []
  | letter (a:T) (h:ev a∈pool) : Tiled ev pool [a]
  | join {u v} (h:value ev (u++v)∈pool) : Tiled ev pool u → Tiled ev pool v → Tiled ev pool (u++v)

theorem Tiled.vertex {ev:T→G} {pool:List G} {w} (t:Tiled ev pool w) : value ev w∈pool := by
  cases t with
  | empty h => exact h
  | letter a h => simpa using h
  | join h _ _ => exact h

theorem Tiled.mono {ev:T→G} {S B:List G} {w} (d:Tiled ev S w) (incl:∀x∈S,x∈B) : Tiled ev B w := by
  induction d with
  | empty h => exact .empty (incl _ h)
  | letter a h => exact .letter a (incl _ h)
  | join h _ _ x y => exact .join (incl _ h) x y

def Fills (ev:T→G) (fv:U→G) (S:List G) (a:T) (w:List U) := Tiled fv S w ∧ value fv w=ev a

theorem subst_value (ev:T→G) (fv:U→G) (pool:List G) {s w} (d:Subst (Fills ev fv pool) s w) :
    value fv w=value ev s := by
  induction d with
  | nil => rfl
  | cons h _ ih => simp [h.2,ih]

theorem Tiled.graft {ev:T→G} {fv:U→G} {S:List G} {s w}
    (tree:Tiled ev S s) (sub:Subst (Fills ev fv S) s w) : Tiled fv S w := by
  induction tree generalizing w with
  | empty h => cases sub; exact .empty h
  | letter a h => exact sub.singleton.1
  | join h _ _ ih jh =>
    have v := subst_value ev fv S sub
    obtain ⟨u,z,x,y,rfl⟩ := sub.split
    exact .join (v ▸ h) (ih x) (jh y)

/-- A context-free single-fiber language has a finite list of group
elements sufficient at every node in a binary parse of each of its words. -/
theorem of_isContextFree (ev:T→G) (target:G) (cf:MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => value ev w=target)) :
    ∃S:List G,∀w,value ev w=target → Tiled ev S w := by
  classical
  obtain ⟨n,r,root,lang⟩ := cf
  let rep (a:Fin n) := value ev (MullerSchupp.Triangulation.representative r a)
  let bs := (List.finRange n).map rep
  let pool := bs++bs.flatMap (fun x => bs.map (x*·))
  have into (g) (hg:g∈bs) : g∈pool := List.mem_append_left _ hg
  have prodInto (g h) (hg:g∈bs) (hh:h∈bs) : g*h∈pool :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,List.mem_map_of_mem hh⟩)
  have node {a w} (used:MullerSchupp.Triangulation.Useful r root a) (d:Tree r a w) : value ev w∈bs := by
    obtain ⟨l,q,ctx⟩ := used
    have productive : ∃v,Tree r a v := ⟨w,d⟩
    have derived : Tree r a (MullerSchupp.Triangulation.representative r a) := by
      simpa [MullerSchupp.Triangulation.representative,productive] using Classical.choose_spec productive
    have same := ((lang _).mp (ctx _ d)).trans ((lang _).mp (ctx _ derived)).symm
    simp only [value_append,mul_right_cancel_iff,mul_left_cancel_iff] at same
    exact List.mem_map.mpr ⟨a,List.mem_finRange _,same.symm⟩
  have parse {a w} (d:Tree r a w) (used:MullerSchupp.Triangulation.Useful r root a) : Tiled ev pool w := by
    induction d with
    | empty rule => exact .empty (into _ (node used (.empty rule)))
    | letter rule => exact .letter _ (into _ (by simpa using node used (.letter rule)))
    | unit rule sub ih =>
      obtain ⟨l,q,ctx⟩ := used
      exact ih ⟨l,q,fun _ t => ctx _ (.unit rule t)⟩
    | @pair a b c u v rule x y ix iy =>
      obtain ⟨l,q,ctx⟩ := used
      exact .join (into _ (node ⟨l,q,ctx⟩ (.pair rule x y)))
        (ix ⟨l,v++q,fun s t => by simpa [List.append_assoc] using ctx _ (.pair rule t y)⟩)
        (iy ⟨l++u,q,fun s t => by simpa [List.append_assoc] using ctx _ (.pair rule x t)⟩)
    | @triple a b c e u v w rule x y z ix iy iz =>
      obtain ⟨l,q,ctx⟩ := used
      have ub : MullerSchupp.Triangulation.Useful r root b := ⟨l,v++w++q,fun _ t => by simpa [List.append_assoc] using ctx _ (.triple rule t y z)⟩
      have uc : MullerSchupp.Triangulation.Useful r root c := ⟨l++u,w++q,fun _ t => by simpa [List.append_assoc] using ctx _ (.triple rule x t z)⟩
      have ue : MullerSchupp.Triangulation.Useful r root e := ⟨l++u++v,q,fun _ t => by simpa [List.append_assoc] using ctx _ (.triple rule x y t)⟩
      have mid : value ev (u++v)∈pool := by rw [value_append]; exact prodInto _ _ (node ub x) (node uc y)
      exact .join (into _ (node ⟨l,q,ctx⟩ (.triple rule x y z))) (.join mid (ix ub) (iy uc)) (iz ue)
  exact ⟨pool,fun w e => parse ((lang _).mpr e) ⟨[],[],fun s d => by simpa using d⟩⟩

private def boundedRules (ev:T→G) {n:Nat} (tag:Fin n→G) : Rules T (Fin n) := fun a rhs =>
  match rhs with
  | .empty => tag a=1
  | .letter t => tag a=ev t
  | .pair b c => tag a=tag b*tag c
  | _ => False

/-- Finite node values give an actual finite context-free grammar. -/
theorem to_cfl (ev:T→G) (target:G) (S:List G)
    (complete:∀w,value ev w=target → Tiled ev S w) :
    MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => value ev w=target) := by
  classical
  let pool := target::S
  let tag := pool.get
  let root : Fin pool.length := ⟨0,by simp [pool]⟩
  have rt : tag root=target := rfl
  have sound {a w} (d:Tree (boundedRules ev tag) a w) : tag a=value ev w := by
    induction d with
    | empty h => exact h
    | letter h => simpa [boundedRules] using h
    | unit h _ _ => exact False.elim h
    | pair h _ _ x y => change _ = _ * _ at h; rw [h,x,y,value_append]
    | triple h _ _ _ _ _ _ => exact False.elim h
  have select (g) (mem:g∈S) : ∃i,tag i=g := List.mem_iff_get.mp (List.mem_cons_of_mem target mem)
  have build {w} (d:Tiled ev S w) (a) (eq:tag a=value ev w) : Tree (boundedRules ev tag) a w := by
    induction d generalizing a with
    | empty _ => exact .empty eq
    | letter _ _ => exact .letter (by simpa [boundedRules] using eq)
    | join h l r il ir =>
      obtain ⟨b,be⟩ := select _ l.vertex
      obtain ⟨c,ce⟩ := select _ r.vertex
      exact .pair (by change tag a=_; rw [eq,value_append,be,ce]) (il _ be) (ir _ ce)
  exact ⟨pool.length,boundedRules ev tag,root,fun w => ⟨fun d => (sound d).symm.trans rt,
    fun eq => build (complete w eq) root (rt.trans eq.symm)⟩⟩

#print axioms of_isContextFree
#print axioms to_cfl
end WellNestedWordProblem.Geometry.AmalgamGrammar

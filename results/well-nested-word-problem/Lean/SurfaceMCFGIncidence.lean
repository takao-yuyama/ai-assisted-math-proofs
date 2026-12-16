import SurfaceMCFGChains

/-! Each directed edge of the surface Cayley graph lies on exactly one translated
copy of the standard oriented relator. Consequently its signed incidence is
the difference of the coefficients of its two incident faces. -/

namespace WellNestedWordProblem.SurfaceMCFG.Cells
open WellNestedWordProblem.SurfaceMCFG.Cayley

def index : Letter g→Nat | .a i _ | .b i _ => i.val

theorem mem_handle (s : Letter g) (i : Fin g) : s∈handle i ↔ index s=i.val := by
  cases s with
  | a k b | b k b => cases b <;> simp [handle,index,Fin.ext_iff]

theorem mem_prefix (s : Letter g) (n : Nat) (h : n≤g) : s∈relPrefix g n h ↔ index s<n := by
  induction n with
  | zero => simp [relPrefix]
  | succ n ih => rw [relPrefix,List.mem_append,ih (by omega),mem_handle]; change (index s<n ∨ index s=n) ↔ index s<n+1; omega

theorem prefix_nodup (g n : Nat) (h : n≤g) : (relPrefix g n h).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [relPrefix,List.nodup_append]
    refine ⟨ih (by omega),by simp [handle],?_⟩
    intro a ha b hb eq
    subst b
    have lim := (mem_prefix a n (by omega)).mp ha
    have e := (mem_handle a _).mp hb
    change index a=n at e
    omega

theorem rel_full (s : Letter g) : s∈relator g := by
  apply (mem_prefix s _ _).mpr
  cases s with | a i _ | b i _ => exact i.isLt

noncomputable def before (s : Letter g) : Word g := (List.mem_iff_append.mp (rel_full s)).choose
theorem before_split (s : Letter g) : ∃post,relator g=before s++s::post :=
  (List.mem_iff_append.mp (rel_full s)).choose_spec

noncomputable def sideWord (s : Letter g) : Word g := open Classical in
  if forward s then before s else before s++[s]

noncomputable def coface (e : Edge g) (b : Bool) : Vertex g :=
  follow e.1 (back (sideWord (generator e.2 b)))

theorem walk_letters (f : Vertex g) (w : Word g) : (walk f w).map arcLetter=w := by
  induction w generalizing f with | nil => rfl | cons a w ih => simp [walk,ih]

private theorem map_nodup_iff (l : List A) (f : A→B) (nd : (l.map f).Nodup) {a b : A}
    (ha : a∈l) (hb : b∈l) (eq : f a=f b) : a=b := by
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hb
  have eq' : (l.map f)[i]'(by simpa using hi)=(l.map f)[j]'(by simpa using hj) := by
    simpa [ei,ej] using eq
  have ij := nd.getElem_inj.mp eq'
  subst j; exact ei.symm.trans ej

theorem arcs_nodup (f : Vertex g) : (walk f (relator g)).Nodup := by
  have nd : ((walk f (relator g)).map arcLetter).Nodup := by rw [walk_letters]; exact prefix_nodup .. 
  exact (List.pairwise_map.mp nd).imp (fun neq e => neq (congrArg arcLetter e))

private theorem concrete_arc (f : Vertex g) (s : Letter g) :
    pointArc (follow f (before s)) s∈walk f (relator g) := by
  obtain ⟨post,form⟩ := before_split s
  rw [form,walk_append]; exact List.mem_append_right _ (by simp [walk])

private theorem canonical_arc (f : Vertex g) (s : Letter g) :
    pointArc (follow f (before s)) s=((follow f (sideWord s),axis s),forward s) := by
  cases e : forward s <;> simp [pointArc,sideWord,e,follow_append,advance]

theorem oriented_incidence (f : Vertex g) (e : Edge g) (b : Bool) :
    (e,b)∈walk f (relator g) ↔ f=coface e b := by
  let s := generator e.2 b
  let a := pointArc (follow f (before s)) s
  have source : a∈walk f (relator g) := concrete_arc f s
  have ac : a=((follow f (sideWord s),e.2),b) := by simp [a,canonical_arc,s]
  have nd : ((walk f (relator g)).map arcLetter).Nodup := by rw [walk_letters]; exact prefix_nodup ..
  constructor
  · intro h
    have eq : a=(e,b) := map_nodup_iff _ arcLetter nd source h (arc_letter ..)
    rw [ac] at eq
    have first := congrArg (fun z : Arc g => z.1.1) eq
    change follow f (sideWord s)=e.1 at first
    change f=follow e.1 (back (sideWord s))
    rw [←first,follow_back]
  · intro h
    change f=follow e.1 (back (sideWord s)) at h
    rw [h,back_follow] at ac
    simpa [ac] using source

private theorem delta_arc (e : Edge g) (a : Arc g) :
    arcEval (delta e) a=delta (e,true) a-delta (e,false) a := by
  obtain ⟨f,b⟩ := a
  by_cases eq : e=f <;> cases b <;> simp [arcEval,delta,eq]

theorem delta_total (l : List A) (nd : l.Nodup) (a : A) :
    sumZ l (delta a)=(open Classical in if a∈l then (1:Int) else 0) := by
  simpa using sumZ_single l nd (fun _ => 1) a

theorem face_coordinate (f : Vertex g) (e : Edge g) :
    faceEval (delta e) f=delta f (coface e true)-delta f (coface e false) := by
  unfold faceEval pathEval
  rw [sumZ_eq _ (fun a _ => delta_arc e a),sumZ_sub,delta_total _ (arcs_nodup f),delta_total _ (arcs_nodup f)]
  have x := oriented_incidence f e true
  have y := oriented_incidence f e false
  by_cases hp : f=coface e true <;> by_cases hm : f=coface e false <;> simp_all [delta]

noncomputable def heightAt (c : Chain g) (f : Vertex g) : Int := sumZ c (fun a => a.2*delta a.1 f)

theorem chain_coordinate (c : Chain g) (e : Edge g) :
    evaluation c (delta e)=heightAt c (coface e true)-heightAt c (coface e false) := by
  unfold evaluation heightAt
  rw [←sumZ_sub]
  apply sumZ_eq
  intro a _
  rw [face_coordinate,Int.mul_sub]

end WellNestedWordProblem.SurfaceMCFG.Cells

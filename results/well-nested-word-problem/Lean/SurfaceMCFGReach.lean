import SurfaceMCFGTree
import SurfaceMCFGPrimal

namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Cells (unique mem_unique unique_nodup)
namespace Mesh
variable (P : Mesh V E)

noncomputable def ends (es : List E) : List V := unique (es.flatMap (fun e => [P.atEnd e true,P.atEnd e false]))
theorem mem_ends (es : List E) (x : V) : x∈P.ends es ↔ ∃e∈es,∃b,x=P.atEnd e b := by
  rw [ends,mem_unique]
  constructor
  · intro h; obtain ⟨e,he,z⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp z with a | b
    · exact ⟨_,he,true,a⟩
    · exact ⟨_,he,false,List.mem_singleton.mp b⟩
  · rintro ⟨e,he,b,rfl⟩; apply List.mem_flatMap.mpr; refine ⟨e,he,?_⟩; cases b <;> simp
theorem ends_all (es : List E) (e : E) (he : e∈es) : P.Internal (P.ends es) e :=
  ⟨(P.mem_ends ..).mpr ⟨e,he,true,rfl⟩,(P.mem_ends ..).mpr ⟨e,he,false,rfl⟩⟩

end Mesh
abbrev Way {g : Nat} (A : Edge g→Prop) (x y : Vertex g) :=
  ∃w : Word g,follow x w=y ∧ ∀a∈walk x w,A a.1

theorem way_cons {A : Edge g→Prop} (w : Way A x y) (v : Way A y z) : Way A x z := by
  obtain ⟨p,rfl,h⟩ := w; obtain ⟨s,rfl,f⟩ := v
  exact ⟨p++s,follow_append ..,fun a ha => (List.mem_append.mp ((walk_append p s x) ▸ ha)).elim (h a) (f a)⟩

theorem one_way {A : Edge g→Prop} (e : Edge g) (b : Bool) (he : A e) :
    Way A ((primal g).atEnd e b) ((primal g).atEnd e (!b)) := by
  let a := (e,b)
  have p := point_back _ a rfl
  have end_ := (arc_end ..).symm.trans (congrArg arcEnd p)
  have flip : arcEnd a=(primal g).atEnd e (!b) := by cases b <;> rfl
  refine ⟨[arcLetter a],end_.trans flip,?_⟩
  intro t ht
  change t∈[pointArc (arcStart a) (arcLetter a)] at ht
  rw [p] at ht; exact List.mem_singleton.mp ht ▸ he

theorem realize {A : Edge g→Prop} {x y : Vertex g} (r : (primal g).Reach A x y) : Way A x y := by
  have both {a b : Vertex g} (z : (primal g).Reach A a b) : Way A a b ∧ Way A b a := by
    induction z with
    | refl v => exact ⟨⟨[],follow_nil v,by intro a h; cases h⟩,⟨[],follow_nil v,by intro a h; cases h⟩⟩
    | edge e he => exact ⟨one_way e true he,one_way e false he⟩
    | symm _ ih => exact ih.symm
    | trans _ _ ih j => exact ⟨way_cons ih.1 j.1,way_cons j.2 ih.2⟩
  exact (both r).1

theorem reach_arc {A : Edge g→Prop} (a : Arc g) (ha : A a.1) :
    (primal g).Reach A (arcStart a) (arcEnd a) := by
  obtain ⟨e,b⟩ := a; cases b with | true => exact .edge _ ha | false => exact .symm (.edge _ ha)

theorem walk_vertex {A : Edge g→Prop} (x : Vertex g) (w : Word g)
    (ok : ∀a∈walk x w,A a.1) : (primal g).Reach A x (follow x w) := by
  induction w generalizing x with
  | nil => rw [follow_nil]; exact .refl x
  | cons h w ih =>
    have s := reach_arc (pointArc x h) (ok _ (by simp [walk]))
    rw [arc_start,arc_end] at s
    rw [show follow x (h::w)=follow (advance x h) w from follow_append x [h] w]
    exact .trans s (ih _ (fun a ha => ok a (List.mem_cons_of_mem _ ha)))

theorem visits {A : Edge g→Prop} (v : Vertex g) (w : Word g) (ok : ∀a∈walk v w,A a.1)
    (a : Arc g) (ha : a∈walk v w) (b : Bool) : (primal g).Reach A v ((primal g).atEnd a.1 b) := by
  induction w generalizing v with
  | nil => cases ha
  | cons h w ih =>
    have step := reach_arc (pointArc v h) (ok _ (by simp [walk]))
    rw [arc_start,arc_end] at step
    rcases List.mem_cons.mp ha with eq | later
    · subst a
      have ends_ (c : Arc g) (mem : A c.1) : (primal g).Reach A (arcStart c) ((primal g).atEnd c.1 b) := by
        obtain ⟨e,f⟩ := c
        cases f <;> cases b <;> first | exact .refl _ | exact .edge e mem | exact .symm (.edge e mem)
      simpa only [arc_start] using ends_ (pointArc v h) (ok _ (by simp [walk]))
    · exact .trans step (ih _ (fun c hc => ok _ (List.mem_cons_of_mem _ hc)) later)

theorem primal_connected (x y : Vertex g) : (primal g).Reach (fun _ => True) x y := by
  induction x using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w =>
      let path := back v++w
      have eq : follow (vertex v) path=vertex w := by
        change vertex (v++(back v++w))=vertex w
        rw [←List.append_assoc]; exact Quotient.sound ((front_back v).mul (.refl w))
      change (primal g).Reach _ (vertex v) (vertex w)
      rw [←eq]; exact walk_vertex (vertex v) path (fun _ _ => True.intro)

theorem map_primal_end (e : Edge g) (b : Bool) :
    (primal g).atEnd (primalEdge e) b=(polarity g).map (Cells.coface e (if b then preserve e.2 else !preserve e.2)) := by
  cases b with | false => exact primal_ends e | true => rfl

theorem dual_connected (x y : Vertex g) : (dual g).Reach (fun _ => True) x y := by
  let f := (polarity g).map
  have convert {a b : Vertex g} (z : (primal g).Reach (fun _ => True) a b) : (dual g).Reach (fun _ => True) (f a) (f b) := by
    induction z with
    | refl => exact .refl _
    | edge e _ =>
      let q := dualEdge e
      have eq : primalEdge q=e := primal_dual _
      rw [←eq,map_primal_end,map_primal_end]
      change (dual g).Reach _ ((polarity g).map ((polarity g).map _)) ((polarity g).map ((polarity g).map _))
      rw [polarity_invol,polarity_invol]
      exact .step (preserve q.2) q True.intro
    | symm _ ih => exact .symm ih
    | trans _ _ ih j => exact .trans ih j
  simpa only [f,polarity_invol] using convert (primal_connected (f x) (f y))

theorem outside (pos : 0<g) (s : List (Vertex g)) : ∃v,v∉s := by
  let a : Letter g := .a ⟨0,pos⟩ true
  let m := 1+WellNestedWordProblem.ThreeTree.nsum s (fun v => (X v).natAbs)
  let p := vertex (List.replicate m a)
  have coord (n : Nat) : X (vertex (List.replicate n a))=(n:Int) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ']
      change X (follow (vertex (List.replicate n a)) [a])=_
      rw [x_follow,ih]
      simp [a,trace,step,signed,q0,Trace.mul,Trace.zero]
  refine ⟨p,fun inside => ?_⟩
  have small := WellNestedWordProblem.ThreeTree.Grammar.nsum_member s (fun v => (X v).natAbs) inside
  have e : X p=(m:Int) := coord m
  rw [e,Int.natAbs_natCast] at small
  unfold m at small; omega

theorem face_stars (d : List (Vertex g)) {f : Vertex g} (hf : f∈d) (a : Arc g) (mem : a∈walk f (relator g)) :
    a.1∈(dual g).star d := by
  obtain ⟨e,b⟩ := a
  have witness := (Cells.oriented_incidence f e b).mp mem ▸ hf
  apply ((dual g).mem_star _ _).mpr
  cases b with | true => exact Or.inl witness | false => exact Or.inr witness

theorem face_extent {d : List (Vertex g)} (conn : (dual g).Connected d) (root : Vertex g) (hr : root∈d) :
    ∀v∈(primal g).ends ((dual g).star d),(primal g).Reach (·∈(dual g).star d) root v := by
  let A := (dual g).star d
  have one {f : Vertex g} (hf : f∈d) (e : Edge g) (b q : Bool) (inc : f=Cells.coface e b) :
      (primal g).Reach (·∈A) f ((primal g).atEnd e q) :=
    visits f (relator g) (face_stars d hf) (e,b) ((Cells.oriented_incidence ..).mpr inc) q
  have lift {x y : Vertex g} (r : (dual g).Reach ((dual g).Internal d) x y) : (primal g).Reach (·∈A) x y := by
    induction r with
    | refl => exact .refl _
    | edge e he => exact .trans (one he.1 e true true rfl) (.symm (one he.2 e false true rfl))
    | symm _ ih => exact .symm ih
    | trans _ _ ih j => exact .trans ih j
  intro v hv
  obtain ⟨e,he,q,rfl⟩ := ((primal g).mem_ends ..).mp hv
  have both (b : Bool) (hf : Cells.coface e b∈d) := (lift (conn root hr _ hf)).trans (one hf e b q rfl)
  exact (((dual g).mem_star d e).mp he).elim (both true) (both false)

end WellNestedWordProblem.SurfaceMCFG.Patches

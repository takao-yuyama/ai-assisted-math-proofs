import SurfaceMCFGCoarea
import SurfaceMCFGEuler

/-! Exact equality of the rational upper cuts for word area/length and for
finite sets of faces divided by their dual edge boundary. -/

namespace WellNestedWordProblem.SurfaceMCFG.Cells
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Binary (Point Upper Dom)
open WellNestedWordProblem.WellNestedInsertion (RawLanguage)

private theorem delta_symm (x y : A) : delta x y=delta y x := by
  by_cases h : x=y <;> simp [delta,h,Ne.symm]

private theorem arc_expansion (es : List (Edge g)) (nd : es.Nodup) (a : Arc g) (inside : a.1∈es) (f : Edge g→Int) :
    sumZ es (fun e => arcEval (delta e) a*f e)=arcEval f a := by
  obtain ⟨v,b⟩ := a
  have pos := sumZ_single es nd f v
  simp only [show v∈es from inside,ite_true] at pos
  cases b with
  | true =>
    calc _=sumZ es (fun e => delta v e*f e) := sumZ_eq _ (fun e _ => congrArg (·*f e) (delta_symm e v))
         _=_ := pos
  | false =>
    calc _=sumZ es (fun e => (-1)*(delta v e*f e)) := sumZ_eq _ (fun e _ => by simp [arcEval,delta_symm v e]; grind)
         _=_ := by rw [sumZ_mul,pos]; simp [arcEval]

private theorem face_expansion (es : List (Edge g)) (nd : es.Nodup) (v : Vertex g)
    (all : ∀a∈walk v (relator g),a.1∈es) (f : Edge g→Int) :
    faceEval f v=sumZ es (fun e => faceEval (delta e) v*f e) := by
  calc _=sumZ (walk v (relator g)) (fun a => sumZ es (fun e => arcEval (delta e) a*f e)) :=
           sumZ_eq _ (fun a mem => (arc_expansion es nd a (all a mem) f).symm)
       _=sumZ es (fun e => sumZ (walk v (relator g)) (fun a => arcEval (delta e) a*f e)) := sumZ_swap .. 
       _=_ := sumZ_eq _ (fun e _ => sumZ_mul_right ..)

private theorem total_mark (d : List (Vertex g)) (nd : d.Nodup) (v : Vertex g) :
    sumZ d (fun f => delta f v)=mark d v := by
  rw [sumZ_eq _ (fun f _ => delta_symm f v),delta_total _ nd]
  rfl

theorem sum_faces (d : List (Vertex g)) (dn : d.Nodup) (es : List (Edge g)) (en : es.Nodup)
    (covers : Covers d es) (f : Edge g→Int) : sumZ d (faceEval f)=sumZ es (fun e => boundary d e*f e) := by
  rw [sumZ_eq _ (fun v hv => face_expansion es en v (covers v hv) f),sumZ_swap]
  apply sumZ_eq
  intro e _
  rw [sumZ_mul_right]
  congr 1
  rw [sumZ_eq _ (fun v _ => face_coordinate v e),sumZ_sub,total_mark d dn,total_mark d dn]
  rfl

def copies (e : Edge g) (z : Int) : List (Arc g) :=
  if 0≤z then List.replicate z.natAbs (e,true) else List.replicate z.natAbs (e,false)

theorem copies_len (e : Edge g) (z : Int) : (copies e z).length=z.natAbs := by
  unfold copies; split <;> simp

private theorem sumZ_replicate (n : Nat) (x : A) (f : A→Int) : sumZ (List.replicate n x) f=(n:Int)*f x := by
  induction n with | zero => simp | succ n ih => rw [List.replicate_succ,sumZ_cons,ih,Int.natCast_succ]; grind

theorem copies_eval (e : Edge g) (z : Int) (f : Edge g→Int) : sumZ (copies e z) (arcEval f)=z*f e := by
  by_cases h : 0≤z
  · simp [copies,h,sumZ_replicate,arcEval,Int.natAbs_of_nonneg h]
  · have neg := Int.natAbs_of_nonneg (show 0≤ -z by omega)
    rw [Int.natAbs_neg] at neg
    simp [copies,h,sumZ_replicate,arcEval,neg]; grind

noncomputable def directed (d : List (Vertex g)) (es : List (Edge g)) :=
  es.flatMap (fun e => copies e (boundary d e))

theorem directed_length (d : List (Vertex g)) (es : List (Edge g)) : ((directed d es).length:Int)=perimeter d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (((copies e (boundary d e)++directed d es).length):Int)=((boundary d e).natAbs:Int)+perimeter d es
    simp [copies_len,ih]

theorem directed_eval {d : List (Vertex g)} (dn : d.Nodup) {es : List (Edge g)} (en : es.Nodup)
    (covers : Covers d es) (f : Edge g→Int) : sumZ (directed d es) (arcEval f)=sumZ d (faceEval f) := by
  rw [sum_faces d dn es en covers f,directed,sumZ_flatMap]
  exact sumZ_eq _ (fun e _ => copies_eval ..)

def gradient (f : Vertex g→Int) (e : Edge g) := f e.1-f (advance e.1 (generator e.2 true))

theorem gradient_step (f : Vertex g→Int) (a : Arc g) : arcEval (gradient f) a=f (arcStart a)-f (arcEnd a) := by
  obtain ⟨⟨v,i⟩,b⟩ := a; cases b <;> simp [gradient,arcEval,arcStart,arcEnd] <;> omega

theorem gradient_path (f : Vertex g→Int) (w : Word g) (v : Vertex g) :
    pathEval (gradient f) v w=f v-f (follow v w) := by
  induction w generalizing v with
  | nil => simp [pathEval,walk]
  | cons a l ih =>
    change arcEval (gradient f) (pointArc v a)+pathEval (gradient f) (advance v a) l=_
    rw [gradient_step,arc_start,arc_end,ih,show follow v (a::l)=follow (advance v a) l from follow_append v [a] l]
    omega

theorem directed_balanced {d : List (Vertex g)} (dn : d.Nodup) {es : List (Edge g)} (en : es.Nodup)
    (covers : Covers d es) : Balanced (directed d es) := by
  intro v
  let h := fun z => delta z v
  have diff (a : Arc g) (_ : a∈directed d es) : flux v a=arcEval (gradient h) a := (gradient_step h a).symm
  rw [sumZ_eq _ diff,directed_eval dn en covers]
  have zero (x : Vertex g) (_ : x∈d) : faceEval (gradient h) x=0 := by
    rw [faceEval,gradient_path,(is_loop x (relator g)).mpr (.face),Int.sub_self]
  rw [sumZ_eq _ zero,sumZ_const,Int.mul_zero]

theorem face_upper_of_word {g : Nat} (pos : 0<g) (r : Point) (words : Upper (spectrumSet g) r) : FaceUpper g r := by
  intro d dn es en covers
  let h := fun a : Arc g => signedValue a*(r.len:Int)-2*r.cost
  have loops (v : Vertex g) (arcs : List (Arc g)) (route : Route v arcs v) : sumZ arcs h≤0 := by
    obtain ⟨w,eq,back⟩ := route.read
    have null := (is_loop v w).mp back
    have compare := words ⟨w.length,area w⟩ ⟨w,null,rfl,rfl⟩
    have integ : sumZ arcs signedValue=2*area w := eq ▸ closed_integral w v pos null
    have len : arcs.length=w.length := eq ▸ walk_length w v
    unfold h
    rw [sumZ_sub,sumZ_mul_right,sumZ_const,integ,len]
    change area w*(r.len:Int)≤r.cost*(w.length:Int) at compare
    grind
  have h0 := euler_inequality h loops (directed d es) (directed_balanced dn en covers)
  have e : sumZ (directed d es) signedValue=sumZ d (faceEval cochain) := directed_eval dn en covers cochain
  have one (v : Vertex g) (_ : v∈d) : faceEval cochain v=2 := face_integral v pos
  rw [sumZ_eq _ one,sumZ_const] at e
  unfold h at h0
  rw [sumZ_sub,sumZ_mul_right,sumZ_const,directed_length,e] at h0
  grind

/-- A theorem about finite sets in the dual Cayley graph, with each primal edge
counted once. This is the finite-set edge-isoperimetric constant input. -/
def DualCut (g : Nat) : Prop := ∀r : Point,0<r.len→0≤r.cost→
  (FaceUpper g r ↔ (r.len:Int)*(r.len:Int)≤radicand g*r.cost*r.cost)

theorem word_cut_of_dual {g : Nat} (pos : 0<g) (geometry : DualCut g) : TilingCut g := by
  intro r rl
  constructor
  · intro words
    let t : Letter g := .a ⟨0,pos⟩ true
    have test := words ⟨2,0⟩ ⟨[t,inverse t],.cancel t,rfl,inverse_area g pos t⟩
    have rp : 0≤r.cost := by simp [Dom] at test; omega
    exact ⟨rp,(geometry r rl rp).mp (face_upper_of_word pos r words)⟩
  · rintro ⟨rp,cut⟩
    exact word_upper_of_face pos r rp ((geometry r rl rp).mpr cut)

/-- The finite-set dual graph constant alone excludes any sufficiently narrow
MCFG on this surface presentation. -/
theorem no_grammar_of_dual_cut {rs : Rules N g} (H : Hypotheses rs root K)
    (complete : ∀w,Null w→RawLanguage rs root w) (large : 2≤g) (geometry : DualCut g) : False :=
  no_grammar_of_tiling_cut H complete large (word_cut_of_dual (by omega) geometry)

end WellNestedWordProblem.SurfaceMCFG.Cells

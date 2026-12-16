import SurfaceMCFGReach

/-! Each finite independent family of surface faces contributes an independent
binary edge constraint. An integral forest-supported face boundary vanishes,
because a prescribed cochain on the forest is a gradient. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Cells
open WellNestedWordProblem.SurfaceMCFG.Families (Supported rank_bound)

noncomputable def minus (a b : List A) := open Classical in a.filter (fun x => decide (x∉b))

theorem mem_minus (a b : List A) (x : A) : x∈minus a b ↔ x∈a ∧ x∉b := by
  classical
  simp [minus]
theorem minus_nodup {a : List A} (h : a.Nodup) (b) : (minus a b).Nodup := List.Pairwise.filter _ h

theorem minus_length {a b : List A} (an : a.Nodup) (bn : b.Nodup) (sub : b⊆a) :
    (minus a b).length+b.length=a.length := by
  classical
  have nd : (minus a b++b).Nodup := List.nodup_append.mpr ⟨minus_nodup an _,bn,fun x hx y hy eq => (mem_minus _ _ _ |>.mp hx).2 (eq ▸ hy)⟩
  have perm := (List.perm_ext_iff_of_nodup nd an).mpr (fun x => by
    rw [List.mem_append,mem_minus]; by_cases h : x∈b <;> simp [h,show x∈b→x∈a from fun hb => sub hb])
  simpa using perm.length_eq

theorem boundary_vanish {d : List (Vertex g)} (dn : d.Nodup) {es : List (Edge g)} (en : es.Nodup)
    (cover : Covers d es) (tree : (primal g).Tree base vs ts) (given : ∀e,e∉ts→boundary d e=0)
    (sub : ts⊆es) (e : Edge g) : boundary d e=0 := by
  classical
  by_cases has : e∈ts
  · obtain ⟨f,eq⟩ := tree.potential (delta e)
    have each (a : Edge g) (_ : a∈es) : delta e a*boundary d a=boundary d a*gradient f a := by
      by_cases t : a∈ts
      · rw [eq _ t]; exact Int.mul_comm ..
      · rw [given _ t]; simp
    have flat (v : Vertex g) (_ : v∈d) : faceEval (gradient f) v=0 := by
      rw [faceEval,gradient_path,(is_loop v _).mpr Presentation.face,Int.sub_self]
    have all := sum_faces d dn es en cover (gradient f)
    rw [sumZ_eq _ flat,sumZ_const,Int.mul_zero,←sumZ_eq es each,sumZ_single es en] at all
    simpa [sub has] using all.symm
  · exact given _ has

theorem face_rank {g : Nat} (pos : 0<g) (d : List (Vertex g)) (dn : d.Nodup)
    (es : List (Edge g)) (en : es.Nodup) (cover : ∀e,(dual g).Touch d e→e∈es)
    {base vs ts} (tree : (primal g).Tree base vs ts) (sub : ts⊆es) :
    d.length≤(minus es ts).length := by
  classical
  let encode := fun (f : Vertex g→Bool) (e : Edge g) => f (coface e true) != f (coface e false)
  apply rank_bound d dn (minus es ts) encode
  intro f fs h hs same
  let z := fun v => f v != h v
  let D := d.filter z
  have markZ (v : Vertex g) : mark D v=(if z v then 1 else 0) := by
    by_cases inside : v∈d
    · cases val : z v <;> simp [mark,D,inside,val]
    · simp [mark,D,inside,z,fs _ inside,hs _ inside]
  have zero (e : Edge g) (out : e∉ts) : boundary D e=0 := by
    have bias : encode f e=encode h e := by
      by_cases inE : e∈es
      · exact same _ ((mem_minus ..).mpr ⟨inE,out⟩)
      · have a : coface e true∉d := fun p => inE (cover _ (Or.inl p))
        have b : coface e false∉d := fun p => inE (cover _ (Or.inr p))
        simp [encode,fs _ a,fs _ b,hs _ a,hs _ b]
    simp only [boundary,markZ,z]
    unfold encode at bias
    have rule : ∀a b c d : Bool,(a != b)=(c != d)→(if a != c then (1:Int) else 0)-(if b != d then 1 else 0)=0 := by decide
    exact rule _ _ _ _ bias
  have cov : Covers D es := by
    intro u hu a ha
    exact cover _ (((dual g).mem_star d _).mp (face_stars d (List.mem_filter.mp hu).1 a ha))
  have van := boundary_vanish (List.Pairwise.filter _ dn) en cov tree zero sub
  obtain ⟨v,out⟩ := outside pos d
  have diff (e : Edge g) (_ : True) : z ((dual g).atEnd e true)=z ((dual g).atEnd e false) := by
    have c := van e
    change mark D (coface e true)-mark D (coface e false)=0 at c
    rw [markZ,markZ] at c
    have rule : ∀a b : Bool,(if a then (1:Int) else 0)-(if b then 1 else 0)=0→a=b := by decide
    exact rule _ _ c
  funext x
  have color := (dual_connected x v).invariant z diff
  have zz : z x=false := by simpa [z,fs v out,hs v out] using color
  simpa [z] using zz

theorem root_in_extent {d : List (Vertex g)} (pos : 0<g) (f : Vertex g) (hf : f∈d) :
    f∈(primal g).ends ((dual g).star d) := by
  have lt := degree g
  cases eq : relator g with
  | nil => rw [eq] at lt; simp at lt; omega
  | cons s w =>
    have atFace : pointArc f s∈walk f (relator g) := by simp [eq,walk]
    let a := pointArc f s
    exact ((primal g).mem_ends ..).mpr ⟨a.1,face_stars d hf _ atFace,a.2,(arc_start f s).symm⟩

/-- Connected finite face sets satisfy the Euler inequality on their
entire incident primal edge set. No disk or manifold hypothesis is used. -/
theorem euler_outer {g : Nat} (pos : 0<g) (d : List (Vertex g)) (dn : d.Nodup)
    (conn : (dual g).Connected d) (root : Vertex g) (hr : root∈d) :
    ((primal g).ends ((dual g).star d)).length+d.length≤((dual g).star d).length+1 := by
  let es := (dual g).star d
  let k := (primal g).ends es
  have knd : k.Nodup := unique_nodup _
  have en : es.Nodup := (dual g).star_nodup d
  obtain ⟨vs,ts,tree,ex,sub⟩ := Mesh.spanning (root_in_extent pos root hr) ((primal g).ends_all es) (face_extent conn root hr)
  have size := face_rank pos d dn es en (fun e => ((dual g).mem_star d e).mpr) tree sub
  have tk := tree.sizes
  have rem := minus_length en tk.2.1 sub
  have ks := ((List.perm_ext_iff_of_nodup tk.1 knd).mpr ex).length_eq
  change k.length+d.length≤es.length+1
  omega

end WellNestedWordProblem.SurfaceMCFG.Patches

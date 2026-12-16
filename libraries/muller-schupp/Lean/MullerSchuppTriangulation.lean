import CenterGeodesic
import CheckedPathLanguages

/-! Bounded diagonal triangulations of Cayley polygons from an actual finite
context-free grammar. Ternary rules are split by one extra diagonal.
See Diekert–Weiß, arXiv:1202.3276v5, Proposition 6.1. -/
namespace MullerSchupp.Triangulation

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read read_append)
open MullerSchupp.CenterGeometry MullerSchupp.FiniteCFGAssembly
variable {G T N : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

private theorem sum_mem {n : Nat} {ns : List Nat} (h : n ∈ ns) : n≤ns.sum := by
  induction ns with
  | nil => simp at h
  | cons a ns ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · simp
    · have step := ih tail; simp only [List.sum_cons]; omega

def Hole (r : Rules T N) (root a : N) (left right : List T) :=
  ∀ w, Tree r a w → Tree r root (left++w++right)

def Useful (r : Rules T N) (root a : N) := ∃ l q, Hole r root a l q

theorem unique_value {ev : T → G} {r : Rules T N} {root a : N} {x y : List T}
    (sound : ∀ w, Tree r root w → read ev w=𝟙) (use : Useful r root a)
    (dx : Tree r a x) (dy : Tree r a y) : read ev x=read ev y := by
  obtain ⟨l,q,hole⟩ := use
  have eq := (sound _ (hole x dx)).trans (sound _ (hole y dy)).symm
  have cancel := congrArg (fun b => ι (read ev l) ⋆ (b ⋆ ι (read ev q))) eq
  simpa [GroupLaw.assoc,MullerSchupp.PathGrowth.inv_left] using cancel

noncomputable def representative (r : Rules T N) (a : N) : List T := by
  classical
  exact if p : ∃ w, Tree r a w then Classical.choose p else []

theorem grammar_bound (ev : T → G) (m : Marking ev) (r : Rules T N) (root : N)
    (ns : List N) (all : ∀ n, n ∈ ns) (sound : ∀ w, Tree r root w → read ev w=𝟙) :
    ∃ D, ∀ {a w}, Useful r root a → Tree r a w → m.norm.len (read ev w) ≤ D := by
  classical
  let lengths (a : N) := (representative r a).length
  refine ⟨(ns.map lengths).sum,?_⟩
  intro a w use d
  have productive : ∃ w, Tree r a w := ⟨w,d⟩
  have rep : Tree r a (representative r a) := by
    simpa [representative,productive] using Classical.choose_spec productive
  rw [unique_value sound use d rep]
  exact Nat.le_trans (m.read_le _) (sum_mem (List.mem_map.mpr ⟨a,all a,rfl⟩))

/-- Every constituent chord, including those incident to degenerate subwords,
has displacement at most K in the original shortest-word metric. -/
inductive Tiles (ev : T → G) (m : Marking ev) (K : Nat) : List T → Prop where
  | edge (w : List T) : w.length≤1 → m.norm.len (read ev w)≤K → Tiles ev m K w
  | join {u v} : m.norm.len (read ev (u++v))≤K → Tiles ev m K u → Tiles ev m K v → Tiles ev m K (u++v)

theorem Tiles.chord {ev : T → G} {m : Marking ev} {K w} (t : Tiles ev m K w) :
    m.norm.len (read ev w)≤K := by cases t <;> assumption

theorem cfg_triangulates {ev : T → G} (m : Marking ev)
    (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙)) :
    ∃ K, ∀ w, read ev w=𝟙 → Tiles ev m K w := by
  obtain ⟨n,r,s,exact⟩ := cfl
  obtain ⟨D,bound⟩ := grammar_bound ev m r s (List.finRange n) (fun _ => List.mem_finRange _) (fun w => (exact w).mp)
  refine ⟨2*D,?_⟩
  have tiled {a w} (d : Tree r a w) : Useful r s a → Tiles ev m (2*D) w := by
    induction d with
    | empty rule => intro h; exact .edge _ (by simp) (by have := bound h (.empty rule); omega)
    | letter rule => intro h; exact .edge _ (by simp) (by have := bound h (.letter rule); omega)
    | unit rule sub ih =>
      rintro ⟨p,q,ctx⟩
      exact ih ⟨p,q,fun _ tree => ctx _ (.unit rule tree)⟩
    | @pair a b c u v rule x y ix iy =>
      intro used; obtain ⟨p,q,ctx⟩ := used
      have ub : Useful r s b := ⟨p,v++q,fun w d => by simpa only [List.append_assoc] using ctx _ (.pair rule d y)⟩
      have uc : Useful r s c := ⟨p++u,q,fun w d => by simpa only [List.append_assoc] using ctx _ (.pair rule x d)⟩
      exact .join (by have := bound ⟨p,q,ctx⟩ (.pair rule x y); omega) (ix ub) (iy uc)
    | @triple a b c e u v w rule x y z ix iy iz =>
      rintro ⟨p,q,ctx⟩
      have ub : Useful r s b := ⟨p,v++w++q,fun t d => by simpa only [List.append_assoc] using ctx _ (.triple rule d y z)⟩
      have uc : Useful r s c := ⟨p++u,w++q,fun t d => by simpa only [List.append_assoc] using ctx _ (.triple rule x d z)⟩
      have ue : Useful r s e := ⟨p++u++v,q,fun t d => by simpa only [List.append_assoc] using ctx _ (.triple rule x y d)⟩
      have short : m.norm.len (read ev (u++v))≤2*D := by
        rw [read_append]; have left := bound ub x; have right := bound uc y
        have total := m.norm.mult (read ev u) (read ev v); omega
      exact .join (by have := bound ⟨p,q,ctx⟩ (.triple rule x y z); omega) (.join short (ix ub) (iy uc)) (iz ue)
  intro w eq; exact tiled ((exact _).mpr eq) ⟨[],[],fun word tree => by simpa using tree⟩

def point (ev : T → G) (w : List T) (i : Nat) := read ev (w.take i)

inductive Intervals (short : Nat → Nat → Prop) : Nat → Nat → Prop where
  | edge {a b} : a≤b → b≤a+1 → short a b → Intervals short a b
  | join {a k b} : a≤k → k≤b → short a b → Intervals short a k → Intervals short k b → Intervals short a b

theorem Intervals.chord {short : Nat → Nat → Prop} {i j} (tree : Intervals short i j) : short i j := by
  cases tree <;> assumption

theorem prefix_value (ev : T → G) {p s w : List T} (full : p++s=w) : point ev w p.length=read ev p := by
  simp [point,← full]

theorem interval_metric {ev : T → G} (m : Marking ev) {pre w post whole : List T}
    (full : pre++w++post=whole) : dist m.norm (point ev whole pre.length) (point ev whole (pre++w).length)=m.norm.len (read ev w) := by
  rw [prefix_value ev full,prefix_value ev (p := pre) (s := w++post) (by simpa [List.append_assoc] using full),read_append,dist_offset]

theorem Tiles.intervals {ev : T → G} {m : Marking ev} {K : Nat} {w} (tiles : Tiles ev m K w) (whole : List T)
    (p s : List T) (full : p++w++s=whole) :
    Intervals (fun a b => dist m.norm (point ev whole a) (point ev whole b)≤K) p.length (p++w).length := by
  induction tiles generalizing p s with
  | edge w size chord =>
    exact .edge (by simp) (by simp only [List.length_append]; omega) (by rw [interval_metric m full]; exact chord)
  | @join u v short l r il ir =>
    have left := il p (v++s) (by simpa only [List.append_assoc] using full)
    have right := ir (p++u) s (by simpa only [List.append_assoc] using full)
    have cat : p++(u++v)=p++u++v := (List.append_assoc ..).symm
    exact .join (by simp) (by simp only [List.length_append]; omega) (by rw [interval_metric m full]; exact short) left (by rwa [cat])

theorem Intervals.tripod {short : Nat → Nat → Prop} (refl : ∀ i, short i i)
    {a b i j} (tree : Intervals short a b) (ai : a≤i) (ij : i≤j) (jb : j≤b) :
    ∃ x y z, a≤x ∧ x≤i ∧ i≤y ∧ y≤j ∧ j≤z ∧ z≤b ∧ short x y ∧ short y z ∧ short x z := by
  induction tree with
  | @edge a b ab size edge =>
    by_cases eq : i=j
    · exact ⟨i,i,i,ai,by omega,by omega,by omega,by omega,by omega,refl _,refl _,refl _⟩
    · have e₁ : i=a := by omega
      have e₂ : j=b := by omega
      subst i; subst j
      exact ⟨a,a,b,by omega,by omega,by omega,by omega,by omega,by omega,refl _,edge,edge⟩
  | @join a k b ak kb bound l r il ir =>
    by_cases before : j<k
    · obtain ⟨x,y,z,ax,xi,iy,yj,jz,zk,xy,yz,xz⟩ := il ai (by omega)
      exact ⟨x,y,z,ax,xi,iy,yj,jz,by omega,xy,yz,xz⟩
    · by_cases after : k<i
      · obtain ⟨x,y,z,kx,xi,iy,yj,jz,zb,xy,yz,xz⟩ := ir (by omega) jb
        exact ⟨x,y,z,by omega,xi,iy,yj,jz,zb,xy,yz,xz⟩
      · exact ⟨a,k,b,by omega,ai,by omega,by omega,jb,by omega,l.chord,r.chord,bound⟩

/-- In any division of a closed Cayley path into three arcs, one vertex on
each arc forms a triangle whose three sides are uniformly short. -/
theorem cfl_tripods {ev : T → G} (m : Marking ev) (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙)) :
    ∃ K, ∀ w, read ev w=𝟙 → ∀ i j, i≤j → j≤w.length →
      ∃ x y z, x≤i ∧ i≤y ∧ y≤j ∧ j≤z ∧ z≤w.length ∧
        dist m.norm (point ev w x) (point ev w y)≤K ∧ dist m.norm (point ev w y) (point ev w z)≤K ∧
        dist m.norm (point ev w x) (point ev w z)≤K := by
  obtain ⟨K,tiles⟩ := cfg_triangulates m cfl
  refine ⟨K,?_⟩; intro w eq i j ij jb
  have tri := (tiles w eq).intervals w [] [] (by simp)
  simp only [List.length_nil,List.nil_append] at tri
  obtain ⟨x,y,z,_,xi,iy,yj,jz,zw,xy,yz,xz⟩ := tri.tripod (by simp) (Nat.zero_le i) ij jb
  exact ⟨x,y,z,xi,iy,yj,jz,zw,xy,yz,xz⟩

end MullerSchupp.Triangulation

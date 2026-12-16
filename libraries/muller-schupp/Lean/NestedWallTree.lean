import GroupTree

/-! A discrete nested system of walls has a tree of consistent orientations.
The base orientation is used to present the tree by parents. Its intrinsic
edges flip one wall, which will make the group action independent of the root. -/
namespace MullerSchupp.NestedWallTree

variable {X W : Type}

def Subside (side : W → X → Bool) (u v : W) := ∀ x, side u x=true → side v x=true

structure System (X W : Type) where
  origin : X
  side : W → X → Bool
  zero : ∀ w, side w origin=false
  ext : ∀ {u v}, (∀ x, side u x=side v x) → u=v
  nested : ∀ u v, (∃ x, side u x=true ∧ side v x=true) → Subside side u v ∨ Subside side v u

variable (S : System X W)

def FiniteSupport (p : W → Bool) := ∃ us : List W, ∀ w, p w=true → w ∈ us

def Consistent (p : W → Bool) := ∀ u v, ∃ x, S.side u x=p u ∧ S.side v x=p v

structure Vertex (S : System X W) where
  ori : W → Bool
  consistent : Consistent S ori
  finite : FiniteSupport ori

@[ext] theorem Vertex.ext {p q : Vertex S} (same : ∀ w, p.ori w=q.ori w) : p=q := by
  cases p; cases q; congr; exact funext same

def origin : Vertex S := ⟨fun _ => false,fun u v => ⟨S.origin,S.zero u,S.zero v⟩,⟨[],by simp⟩⟩

private theorem exists_nodup_list (p : W → Bool) (xs : List W) :
    ∃ ys : List W, ys.Nodup ∧ ∀ w, w ∈ ys ↔ w ∈ xs ∧ p w=true := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,distinct,spec⟩ := ih
    by_cases includeHead : p a=true ∧ a ∉ ys
    · refine ⟨a::ys,List.nodup_cons.mpr ⟨includeHead.2,distinct⟩,?_⟩
      intro w; by_cases eq : w=a
      · subst w; simp [includeHead.1]
      · simp [eq,spec]
    · refine ⟨ys,distinct,?_⟩
      intro w
      by_cases eq : w=a
      · subst w
        by_cases yes : p a=true
        · have mem : a ∈ ys := Classical.byContradiction (fun no => includeHead ⟨yes,no⟩)
          simp [mem,yes]
        · simp [spec,yes]
      · simp [eq,spec]

theorem Vertex.enumeration (v : Vertex S) : ∃ xs : List W, xs.Nodup ∧ ∀ a, a ∈ xs ↔ v.ori a=true := by
  obtain ⟨ys,all⟩ := v.finite
  obtain ⟨xs,dup,spec⟩ := exists_nodup_list v.ori ys
  exact ⟨xs,dup,fun a => (spec a).trans ⟨And.right,fun h => ⟨all a h,h⟩⟩⟩

noncomputable def support (v : Vertex S) := Classical.choose (v.enumeration S)

theorem support_spec (v : Vertex S) : (support S v).Nodup ∧ ∀ a, a ∈ support S v ↔ v.ori a=true :=
  Classical.choose_spec (v.enumeration S)

noncomputable def depth (v : Vertex S) := (support S v).length

theorem depth_exact {v : Vertex S} (xs : List W) (distinct : xs.Nodup) (spec : ∀w,w∈xs ↔ v.ori w=true) :
    depth S v=xs.length := by
  have own := support_spec S v
  exact Nat.le_antisymm (own.1.length_le_of_subset (fun {x} hx => (spec x).mpr ((own.2 _).mp hx)))
    (distinct.length_le_of_subset (fun {x} hx => (own.2 _).mpr ((spec x).mp hx)))

theorem zero_iff (v : Vertex S) : depth S v=0 ↔ v=origin S := by
  constructor
  · intro zero; apply Vertex.ext; intro w
    have none : support S v=[] := List.eq_nil_of_length_eq_zero zero
    have spec := (support_spec S v).2 w
    rw [none] at spec
    cases eq : v.ori w with
    | false => rfl
    | true => exact False.elim (List.not_mem_nil ((spec).mpr eq))
  · rintro rfl; exact depth_exact S [] (by simp) (by simp [origin])

theorem positive {p : Vertex S} (nonroot : p≠origin S) : ∃ w, p.ori w=true := by
  classical
  by_cases some : ∃ w, p.ori w=true
  · exact some
  · apply False.elim; apply nonroot; apply Vertex.ext; intro w
    cases eq : p.ori w with
    | false => rfl
    | true => exact False.elim (some ⟨w,eq⟩)

theorem compare {p : Vertex S} {u v : W} (hu : p.ori u=true) (hv : p.ori v=true) :
    Subside S.side u v ∨ Subside S.side v u := by
  obtain ⟨x,e,f⟩ := p.consistent u v
  exact S.nested u v ⟨x,e.trans hu,f.trans hv⟩

theorem antisym {u v : W} (le : Subside S.side u v) (ge : Subside S.side v u) : u=v := by
  apply S.ext; intro x
  cases a : S.side u x <;> cases b : S.side v x <;> simp_all [Subside]

theorem least_positive {p : Vertex S} (nonroot : p≠origin S) :
    ∃ w, p.ori w=true ∧ ∀ u, p.ori u=true → Subside S.side w u := by
  obtain ⟨start,yes⟩ := positive S nonroot
  have minList (xs : List W) : ∃ w, p.ori w=true ∧ ∀ u ∈ xs, p.ori u=true → Subside S.side w u := by
    induction xs with
    | nil => exact ⟨start,yes,by simp⟩
    | cons a xs ih =>
      obtain ⟨w,hw,min⟩ := ih
      by_cases ha : p.ori a=true
      · rcases compare S ha hw with aw | wa
        · refine ⟨a,ha,?_⟩; intro u hu hpos
          rcases List.mem_cons.mp hu with rfl | tail
          · exact fun x h => h
          · exact fun x h => min u tail hpos x (aw x h)
        · refine ⟨w,hw,?_⟩; intro u hu hpos
          rcases List.mem_cons.mp hu with rfl | tail
          · exact wa
          · exact min _ tail hpos
      · refine ⟨w,hw,?_⟩; intro u hu hpos
        rcases List.mem_cons.mp hu with rfl | tail
        · contradiction
        · exact min _ tail hpos
  obtain ⟨w,hw,min⟩ := minList (support S p)
  exact ⟨w,hw,fun u hu => min u (((support_spec S p).2 _).mpr hu) hu⟩

def Drops (p q : Vertex S) (w : W) := p.ori w=true ∧ q.ori w=false ∧ ∀ v, v≠w → p.ori v=q.ori v

def Down (p q : Vertex S) := ∃ w, Drops S p q w

theorem descend (p : Vertex S) (nonroot : p≠origin S) : ∃ q, Down S p q := by
  classical
  obtain ⟨w,hw,min⟩ := least_positive S nonroot
  let f (u : W) := if u=w then false else p.ori u
  have withWall (u : W) (away : u≠w) : ∃ x, S.side w x=false ∧ S.side u x=p.ori u := by
    cases hu : p.ori u with
    | false => exact ⟨S.origin,S.zero _,S.zero _⟩
    | true =>
      by_cases good : ∃ x, S.side w x=false ∧ S.side u x=true
      · exact good
      · have le : Subside S.side u w := by
          intro x yes; cases e : S.side w x
          · exact False.elim (good ⟨x,e,yes⟩)
          · rfl
        exact False.elim (away (antisym S le (min u hu)))
  have valid : Consistent S f := by
    intro u v
    by_cases uw : u=w
    · subst u
      by_cases vw : v=w
      · subst v; exact ⟨S.origin,by simp [f,S.zero],by simp [f,S.zero]⟩
      · simpa [f,vw] using withWall v vw
    · by_cases vw : v=w
      · subst v; obtain ⟨x,a,b⟩ := withWall u uw; exact ⟨x,by simp [f,uw,b],by simp [f,a]⟩
      · simpa [f,uw,vw] using p.consistent u v
  have finite : FiniteSupport f := by
    obtain ⟨xs,all⟩ := p.finite
    refine ⟨xs,?_⟩; intro a ha
    by_cases eq : a=w
    · simp [f,eq] at ha
    · exact all a (by simpa [f,eq] using ha)
  exact ⟨⟨f,valid,finite⟩,w,hw,by simp [f],fun u h => by simp [f,h]⟩

theorem down_depth {p q : Vertex S} (edge : Down S p q) : depth S q+1=depth S p := by
  obtain ⟨w,yes,no,others⟩ := edge
  have spec := support_spec S q
  have missing : w ∉ support S q := fun hw => by have e := (spec.2 w).mp hw; rw [no] at e; contradiction
  have size := depth_exact S (v := p) (w::support S q) (List.nodup_cons.mpr ⟨missing,spec.1⟩) (by
    intro u; by_cases eq : u=w
    · subst u; simp [yes]
    · simp [eq,spec.2,others u eq])
  exact size.symm

theorem unique_down {p q r : Vertex S} (one : Down S p q) (two : Down S p r) : q=r := by
  obtain ⟨u,pu,qu,sameQ⟩ := one; obtain ⟨v,pv,rv,sameR⟩ := two
  have eq : u=v := by
    by_cases equal : u=v
    · exact equal
    · have qv : q.ori v=true := (sameQ v (Ne.symm equal)).symm.trans pv
      have ru : r.ori u=true := (sameR u equal).symm.trans pu
      obtain ⟨x,xu,xv⟩ := q.consistent u v
      obtain ⟨y,yu,yv⟩ := r.consistent u v
      rcases compare S pu pv with uv | vu
      · have conflict := uv y (yu.trans ru); rw [yv,rv] at conflict; contradiction
      · have conflict := vu x (xv.trans qv); rw [xu,qu] at conflict; contradiction
  subst v; apply Vertex.ext; intro w
  by_cases wu : w=u
  · subst w; exact qu.trans rv.symm
  · exact (sameQ _ wu).symm.trans (sameR _ wu)

noncomputable def parent (p : Vertex S) : Vertex S := by
  classical
  exact if nonroot : p≠origin S then Classical.choose (descend S p nonroot) else p

theorem parent_down {p : Vertex S} (nonroot : p≠origin S) : Down S p (parent S p) := by
  classical
  simpa [parent,nonroot] using Classical.choose_spec (descend S p nonroot)

noncomputable def tree : MullerSchupp.GroupTree.Rooted (Vertex S) where
  root := origin S
  parent := parent S
  height := depth S
  root_zero := (zero_iff S _).mpr rfl
  zero_root p := (zero_iff S p).mp
  lower _p hp := down_depth S (parent_down S hp)

def Flip (p q : Vertex S) := ∃ w, p.ori w≠q.ori w ∧ ∀ v, v≠w → p.ori v=q.ori v

theorem flip_iff (p q : Vertex S) : Flip S p q ↔ (tree S).Adj p q := by
  have edge {p q : Vertex S} (down : Down S p q) : p≠(tree S).root ∧ (tree S).parent p=q := by
    have size := down_depth S down
    have nonroot : p≠origin S := fun eq => by rw [(zero_iff S p).mpr eq] at size; omega
    exact ⟨nonroot,unique_down S (parent_down S nonroot) down⟩
  have flip {p q : Vertex S} (down : Down S p q) : Flip S p q := by
    obtain ⟨w,one,zero,same⟩ := down; exact ⟨w,by simp [one,zero],same⟩
  constructor
  · rintro ⟨w,diff,same⟩
    cases a : p.ori w <;> cases b : q.ori w
    · simp [a,b] at diff
    · exact Or.inr (edge ⟨w,b,a,fun v hv => (same v hv).symm⟩)
    · exact Or.inl (edge ⟨w,a,b,same⟩)
    · simp [a,b] at diff
  · rintro (⟨nr,rfl⟩ | ⟨nr,rfl⟩)
    · exact flip (parent_down S nr)
    · obtain ⟨w,diff,same⟩ := flip (parent_down S nr)
      exact ⟨w,diff.symm,fun v hv => (same v hv).symm⟩

end MullerSchupp.NestedWallTree

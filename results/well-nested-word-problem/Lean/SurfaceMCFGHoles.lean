import SurfaceMCFGReach

/-! Filling finite components beyond a finite vertex set. Finiteness follows
from finite valence: every disconnected exterior component has a representative
at the endpoint of an edge incident to the original set. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches.Mesh
variable {P : Mesh V E}

def Outside (P : Mesh V E) (k : List V) (e : E) := P.atEnd e true∉k ∧ P.atEnd e false∉k

def Escapes (P : Mesh V E) (k : List V) (x : V) := ∀l : List V,∃y,y∉l ∧ P.Reach (P.Outside k) x y

def Exposed (P : Mesh V E) (k : List V) := ∀x,x∉k→P.Escapes k x

theorem Reach.big_only {A B : E→Prop} {o x y : V} (r : P.Reach A x y)
    (lift : ∀e,A e→P.Reach A o (P.atEnd e true)→B e) (begin_ : P.Reach A o x) : P.Reach B x y := by
  induction r with
  | refl => exact .refl _
  | edge e he => exact .edge e (lift e he begin_)
  | symm r ih => exact .symm (ih (.trans begin_ (.symm r)))
  | trans r _ i j => exact .trans (i begin_) (j (.trans begin_ r))

theorem Reach.proposition {A : E→Prop} (r : P.Reach A x y) (f : V→Prop)
    (h : ∀e,A e→(f (P.atEnd e true) ↔ f (P.atEnd e false))) : f x↔f y :=
  Iff.of_eq (r.invariant f (fun e he => propext (h e he)))

theorem escape_iff {k : List V} (r : P.Reach (P.Outside k) x y) : P.Escapes k x ↔ P.Escapes k y := by
  constructor
  · intro from_ l; obtain ⟨w,away,p⟩ := from_ l; exact ⟨w,away,.trans (.symm r) p⟩
  · intro from_ l; obtain ⟨w,away,p⟩ := from_ l; exact ⟨w,away,.trans r p⟩

theorem outside_iff {k : List V} (r : P.Reach (P.Outside k) x y) : x∉k↔y∉k :=
  r.proposition (fun w => w∉k) (fun _ h => ⟨fun _ => h.2,fun _ => h.1⟩)

noncomputable def fringe (P : Mesh V E) (k : List V) := P.ends (P.star k)

theorem fringe_origin {k : List V} {o v : V} (ho : o∈k) (out : v∉k) (whole : P.Reach (fun _ => True) o v) :
    ∃x∈P.fringe k,P.Reach (P.Outside k) x v := by
  let I := fun u => u∈k ∨ ∃x∈P.fringe k,P.Reach (P.Outside k) x u
  have side (e : E) (t : P.Touch k e) (b : Bool) : I (P.atEnd e b) :=
    Or.inr ⟨_,(P.mem_ends ..).mpr ⟨e,(P.mem_star ..).mpr t,b,rfl⟩,.refl _⟩
  have cross (e : E) (_ : True) : I (P.atEnd e true) ↔ I (P.atEnd e false) := by
    by_cases t : P.Touch k e
    · exact ⟨fun _ => side e t false,fun _ => side e t true⟩
    · have h : P.Outside k e := ⟨fun yes => t (Or.inl yes),fun yes => t (Or.inr yes)⟩
      have one (b : Bool) (prev : I (P.atEnd e b)) : I (P.atEnd e (!b)) := by
        rcases prev with yes | ⟨w,hw,r⟩
        · cases b with | false => exact False.elim (h.2 yes) | true => exact False.elim (h.1 yes)
        · exact Or.inr ⟨_,hw,.trans r (.step b e h)⟩
      exact ⟨one true,one false⟩
  exact ((whole.proposition I cross).mp (Or.inl ho)).resolve_left out

theorem fringe_join {k : List V} {x : V} (p : x∈P.fringe k) :
    ∃e b,P.Touch k e ∧ x=P.atEnd e b := by
  obtain ⟨e,he,b,eq⟩ := (P.mem_ends ..).mp p
  exact ⟨e,b,(P.mem_star ..).mp he,eq⟩

theorem filled {k : List V} (kn : k.Nodup) (conn : P.Connected k) {o : V} (ho : o∈k)
    (whole : ∀v,P.Reach (fun _ => True) o v) :
    ∃K : List V,K.Nodup ∧ k⊆K ∧ P.Connected K ∧ P.Exposed K ∧ (P.border K)⊆P.border k := by
  classical
  let near := P.fringe k
  let live := fun v => v∉k ∧ P.Escapes k v
  have bounded (x : V) : ∃l : List V,¬P.Escapes k x→∀y,P.Reach (P.Outside k) x y→y∈l := by
    by_cases escapes : P.Escapes k x
    · exact ⟨[],fun h => False.elim (h escapes)⟩
    · have h : ∃l : List V,∀y,P.Reach (P.Outside k) x y→y∈l := by
        apply Classical.byContradiction
        intro fail
        apply escapes
        intro l
        apply Classical.byContradiction
        intro none
        exact fail ⟨l,fun y r => Classical.byContradiction (fun out => none ⟨y,out,r⟩)⟩
      exact ⟨h.choose,fun _ => h.choose_spec⟩
  let loc := fun x => (bounded x).choose
  let raw := k++near.flatMap loc
  let K := (Cells.unique raw).filter (fun v => decide (¬live v))
  have exactK (v : V) : v∈K ↔ ¬live v := by
    constructor
    · intro h; exact of_decide_eq_true (List.mem_filter.mp h).2
    · intro no
      apply List.mem_filter.mpr
      refine ⟨(Cells.mem_unique ..).mpr ?_,decide_eq_true no⟩
      by_cases inside : v∈k
      · exact List.mem_append_left _ inside
      · obtain ⟨x,hx,r⟩ := fringe_origin ho inside (whole v)
        have dead : ¬P.Escapes k x := fun yes => no ⟨inside,(escape_iff r).mp yes⟩
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,(bounded x).choose_spec dead v r⟩)
  have sub : k⊆K := fun v hv => (exactK v).mpr (fun h => h.1 hv)
  have stable {x y} (r : P.Reach (P.Outside k) x y) : x∈K ↔ y∈K := by
    rw [exactK,exactK]; exact not_congr (and_congr (outside_iff r) (escape_iff r))
  have subreach {x y} (r : P.Reach (P.Internal k) x y) : P.Reach (P.Internal K) x y :=
    r.mono (fun _ h => ⟨sub h.1,sub h.2⟩)
  have start (v : V) (hv : v∈K) : P.Reach (P.Internal K) o v := by
    by_cases inside : v∈k
    · exact subreach (conn o ho v inside)
    · obtain ⟨x,hx,r⟩ := fringe_origin ho inside (whole v)
      have hxK := (stable r).mpr hv
      have last := r.big_only (o := x) (B := P.Internal K) (fun e he p =>
        ⟨(stable p).mp hxK,(stable (.trans p (.edge e he))).mp hxK⟩) (.refl x)
      obtain ⟨e,b,touch,eq⟩ := fringe_join hx
      have hop (a : Bool) (here : P.atEnd e a∈k) : P.Reach (P.Internal K) o x := by
        have reach := subreach (conn o ho _ here)
        rw [eq] at hxK ⊢
        cases a <;> cases b <;> first | exact reach | exact .trans reach (.edge e ⟨sub here,hxK⟩) | exact .trans reach (.symm (.edge e ⟨hxK,sub here⟩))
      exact .trans (touch.elim (hop true) (hop false)) last
  refine ⟨K,List.Pairwise.filter _ (Cells.unique_nodup _),sub,fun v hv w hw => .trans (.symm (start v hv)) (start w hw),?_,?_⟩
  · intro v out l
    have alive : live v := Classical.byContradiction (fun dead => out ((exactK v).mpr dead))
    obtain ⟨w,away,r⟩ := alive.2 l
    exact ⟨w,away,r.big_only (o := v) (fun e he path =>
      ⟨fun inside => out ((stable path).mpr inside),fun inside => out ((stable (.trans path (.edge e he))).mpr inside)⟩) (.refl v)⟩
  · intro e mem
    obtain ⟨touch,notall⟩ := (P.mem_border K e).mp mem
    apply (P.mem_border k e).mpr
    refine ⟨?_,fun h => notall ⟨sub h.1,sub h.2⟩⟩
    apply Classical.byContradiction
    intro none
    have ext : P.Outside k e := ⟨fun h => none (Or.inl h),fun h => none (Or.inr h)⟩
    have eq := stable (.edge e ext)
    exact touch.elim (fun h => notall ⟨h,eq.mp h⟩) (fun h => notall ⟨eq.mpr h,h⟩)

end WellNestedWordProblem.SurfaceMCFG.Patches.Mesh

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The barycentric graph of a bipartite incidence diagram is a
forest when each attaching edge has a separating vertex potential. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
open SimpleGraph
variable {A B U K:Type}
inductive Point (A B U:Type) where
  | left (a:A)
  | right (b:B)
  | middle (u:U)

variable (src:U→A) (dst:U→B)

inductive Touch : Point A B U→Point A B U→Prop where
  | left (u:U):Touch (.left (src u)) (.middle u)
  | right (u:U):Touch (.right (dst u)) (.middle u)
  | fromLeft (u:U):Touch (.middle u) (.left (src u))
  | fromRight (u:U):Touch (.middle u) (.right (dst u))

def graph : SimpleGraph (Point A B U) where
  Adj:=Touch src dst
  symm:=⟨by rintro _ _ (u|u|u|u); exacts [.fromLeft u,.fromRight u,.left u,.right u]⟩
  loopless:=⟨fun x e=>by cases x <;> cases e⟩

def value (l:A→K) (r:B→K) (m:U→K):Point A B U→K
  | .left a=>l a
  | .right b=>r b
  | .middle u=>m u

variable {src dst}

theorem constant_walk {V:Type} {G:SimpleGraph V} (f:V→K) (h:∀{a b},G.Adj a b→f a=f b)
    {a b:V} (w:G.Walk a b):f a=f b:=by
  induction w with
  | nil=>rfl
  | cons e _ ih=>exact (h e).trans ih

theorem bridge {V:Type} (G:SimpleGraph V) {x y:V} (f:V→K) (distinct:f x≠f y)
    (same:∀{a b},G.Adj a b→s(a,b)≠s(x,y)→f a=f b):G.IsBridge s(x,y):=by
  rw [isBridge_iff]
  rintro ⟨w⟩
  exact distinct (constant_walk (G:=G.deleteEdges {s(x,y)}) f
    (fun {a b} h=>same h.1 (fun eq=>h.2 ⟨eq,h.1.ne⟩)) w)

theorem left_bridge (u:U) (l:A→K) (r:B→K) (distinct:l (src u)≠r (dst u))
    (same:∀v,v≠u→l (src v)=r (dst v)):
    (graph src dst).IsBridge s(.left (src u),.middle u):=by
  let f:=value l r (fun v=>r (dst v))
  apply bridge (graph src dst) (x:=.left (src u)) (y:=.middle u) f distinct
  intro a b h ne
  cases h with
  | left v=>exact same v (fun e=>ne (e ▸ rfl))
  | right _=>rfl
  | fromLeft v=>exact (same v (fun e=>ne (e ▸ Sym2.eq_swap))).symm
  | fromRight _=>rfl

theorem right_bridge (u:U) (l:A→K) (r:B→K) (distinct:l (src u)≠r (dst u))
    (same:∀v,v≠u→l (src v)=r (dst v)):
    (graph src dst).IsBridge s(.right (dst u),.middle u):=by
  let f:=value l r (fun v=>l (src v))
  apply bridge (graph src dst) (x:=.right (dst u)) (y:=.middle u) f (Ne.symm distinct)
  intro a b h ne
  cases h with
  | left _=>rfl
  | right v=>exact (same v (fun e=>ne (e ▸ rfl))).symm
  | fromLeft _=>rfl
  | fromRight v=>exact same v (fun e=>ne (e ▸ Sym2.eq_swap))

theorem forest (cuts:∀u:U,∃l:A→K,∃r:B→K,l (src u)≠r (dst u) ∧ ∀v,v≠u→l (src v)=r (dst v)):
    (graph src dst).IsAcyclic:=by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b h
  cases h with
  | left u=>obtain ⟨l,r,ne,h⟩:=cuts u; exact left_bridge u l r ne h
  | right u=>obtain ⟨l,r,ne,h⟩:=cuts u; exact right_bridge u l r ne h
  | fromLeft u=>obtain ⟨l,r,ne,h⟩:=cuts u; rw [Sym2.eq_swap]; exact left_bridge u l r ne h
  | fromRight u=>obtain ⟨l,r,ne,h⟩:=cuts u; rw [Sym2.eq_swap]; exact right_bridge u l r ne h

#print axioms forest
end WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph


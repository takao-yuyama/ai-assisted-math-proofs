import Mathlib.Data.List.Perm.Basic
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {I:Type}
abbrev Lit (I:Type) := I×Bool
abbrev Word (I:Type) := List (Lit I)
def flip (x:Lit I) : Lit I := (x.1,!x.2)
@[simp] theorem flip_twice (x:Lit I) : flip (flip x)=x := by cases x; simp [flip]
theorem different (x:Lit I) : flip x≠x := by rcases x with ⟨x,b⟩; cases b <;> simp [flip]
theorem signs {x y:Lit I} (e:y.1=x.1) : y=x ∨ y=flip x := by
  rcases x with ⟨x,a⟩; rcases y with ⟨y,b⟩; dsimp at e; subst y; cases a <;> cases b <;> simp [flip]

def uses (w:Word I) (i:I) := ∃s:Bool,(i,s)∈w
theorem uses_mem {w:Word I} {s:Lit I} (h:s∈w) : uses w s.1 := ⟨s.2,h⟩
theorem uses_append (u v:Word I) (i:I) : uses (u++v) i ↔ uses u i ∨ uses v i := by
  simp only [uses,List.mem_append,exists_or]

structure Quadratic (w:Word I) : Prop where
  simple : w.Nodup
  paired : ∀x∈w,flip x∈w

theorem Quadratic.perm {w u:Word I} (h:Quadratic w) (p:w.Perm u) : Quadratic u :=
  ⟨p.nodup_iff.mp h.simple,fun x hx=>p.mem_iff.mp (h.paired x (p.mem_iff.mpr hx))⟩

theorem remove_pair {w:Word I} {a:Lit I} (h:Quadratic (a::flip a::w)) : Quadratic w ∧ ¬uses w a.1 := by
  have noA := (List.nodup_cons.mp h.simple).1
  have rem := (List.nodup_cons.mp h.simple).2
  have noB := (List.nodup_cons.mp rem).1
  have not_used : ¬uses w a.1 := by
    rintro ⟨b,mem⟩
    rcases signs (x:=a) (y:=(a.1,b)) rfl with eq|eq
    · exact noA (List.mem_cons_of_mem _ (eq ▸ mem))
    · exact noB (eq ▸ mem)
  refine ⟨⟨(List.nodup_cons.mp rem).2,?_⟩,not_used⟩
  intro x hx
  have y := h.paired x (by simp [hx])
  rcases List.mem_cons.mp y with eq|ht
  · have e := congrArg Prod.fst eq
    have key : x.1=a.1 := e
    exact False.elim (not_used (key ▸ uses_mem (s:=x) hx))
  rcases List.mem_cons.mp ht with eq|ht
  · have e := congrArg Prod.fst eq
    have key : x.1=a.1 := e
    exact False.elim (not_used (key ▸ uses_mem (s:=x) hx))
  · exact ht

theorem isolated {u v:Word I} (h:Quadratic (u++v)) (none:¬∃x∈u,flip x∈v) :
    Quadratic u ∧ Quadratic v ∧ ∀i,uses u i→¬uses v i := by
  have left (x) (hx:x∈u) : flip x∈u := (List.mem_append.mp (h.paired x (List.mem_append_left _ hx))).resolve_right (fun e=>none ⟨x,hx,e⟩)
  have d := List.nodup_append.mp h.simple
  have right (x) (hx:x∈v) : flip x∈v := by
    apply (List.mem_append.mp (h.paired x (List.mem_append_right _ hx))).resolve_left
    intro e; exact none ⟨flip x,e,by simpa using hx⟩
  refine ⟨⟨d.1,left⟩,⟨d.2.1,right⟩,?_⟩
  rintro i ⟨p,hp⟩ ⟨q,hq⟩
  rcases signs (x:=(i,p)) (y:=(i,q)) rfl with eq|eq
  · exact d.2.2 _ hp _ hq eq.symm
  · exact none ⟨(i,p),hp,eq ▸ hq⟩

inductive Cut (w:Word I) : Type
  | empty (h:w=[])
  | apart (a:Lit I) (L R:Word I) (reads:w=a::(L++flip a::R))
      (first:Quadratic L) (last:Quadratic R) (outside:¬uses (L++R) a.1)
      (separate:∀i,uses L i→¬uses R i)
  | cross (a b:Lit I) (L M N P:Word I) (reads:w=a::(L++b::(M++flip a::(N++flip b::P))))
      (smaller:Quadratic (N++M++L++P)) (a_out:¬uses (N++M++L++P) a.1)
      (b_out:¬uses (N++M++L++P) b.1) (different:a.1≠b.1)

theorem cuts (w:Word I) (h:Quadratic w) : Nonempty (Cut w) := by
  classical
  cases w with
  | nil => exact ⟨.empty rfl⟩
  | cons a tail =>
    have matched := h.paired a (by simp)
    have ins := (List.mem_cons.mp matched).resolve_left (different a)
    obtain ⟨L,R,rfl⟩ := List.append_of_mem ins
    have halves : (a::(L++flip a::R)).Perm (a::flip a::(L++R)) := List.perm_middle.cons a
    obtain ⟨q,aa⟩ := remove_pair (h.perm halves)
    by_cases cross:∃x∈L,flip x∈R
    · obtain ⟨b,inL,inR⟩ := cross
      obtain ⟨l,m,rfl⟩ := List.append_of_mem inL
      obtain ⟨n,p,rfl⟩ := List.append_of_mem inR
      have rotate : ((l++b::m)++(n++flip b::p)).Perm (b::flip b::(n++m++l++p)) := by
        apply List.perm_iff_count.mpr; intro i
        simp [List.count_append,List.count_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      obtain ⟨rest,bb⟩ := remove_pair (q.perm rotate)
      have moved {i:I} (u:uses (n++m++l++p) i) : uses ((l++b::m)++(n++flip b::p)) i := by
        obtain ⟨s,hs⟩ := u; exact ⟨s,rotate.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))⟩
      refine ⟨.cross a b l m n p (by simp only [List.append_assoc,List.cons_append]) rest (fun e=>aa (moved e)) bb ?_⟩
      intro eq
      apply aa
      rw [eq]
      exact uses_mem (by simp : b∈(l++b::m)++(n++flip b::p))
    · obtain ⟨ql,qr,apart⟩ := isolated q cross
      exact ⟨.apart a L R rfl ql qr aa apart⟩

#print axioms cuts
end WellNestedWordProblem.SurfaceGraph.Polygon

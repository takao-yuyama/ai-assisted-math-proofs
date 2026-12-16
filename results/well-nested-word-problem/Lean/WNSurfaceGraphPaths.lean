import WNSurfaceGraphImmersions
/-! Edge paths with vertex-group coefficients in an arbitrary marked
graph of groups. No Bass--Serre tree for the source is assumed. -/
namespace WellNestedWordProblem.BassSerre.PathImmersion
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G H V D:Type} [Group G] [Group H] {t:Rooted D}

structure Diagram (V G:Type) [Group G] where
  arc : V→V→Type
  localGroup : V→Subgroup G
  jump : ∀{u v},arc u v→G

variable (A:Diagram V G)
inductive Word : V→V→Type
  | vertex {v} (p:A.localGroup v) : Word v v
  | step {u v w} (p:A.localGroup u) (e:A.arc u v) (tail:Word v w) : Word u w

namespace Word
variable {A}
def value : {v w:V}→Word A v w→G
  | _,_,.vertex p => p
  | _,_,.step p e tail => p*A.jump e * tail.value
def length : {v w:V}→Word A v w→ℕ
  | _,_,.vertex _ => 0
  | _,_,.step _ _ tail => tail.length+1

def front (p:A.localGroup v) : Word A v w→Word A v w
  | .vertex q => .vertex (p*q)
  | .step q e tail => .step (p*q) e tail

theorem front_value (p:A.localGroup v) (x:Word A v w) : (front p x).value=p*x.value := by
  cases x with
  | vertex => rfl
  | step => simp [front,value,mul_assoc]

theorem front_length (p:A.localGroup v) (x:Word A v w) : (front p x).length=x.length := by cases x <;> rfl
end Word

structure Target (A:Diagram V G) (a:Action H D t) (φ:G→*H) where
  site : V→D
  fixed : ∀v (p:A.localGroup v),a.act (φ (p:G)) (site v)=site v
  adjacency : ∀ {u v} (e:A.arc u v),t.Adj (site u) (a.act (φ (A.jump e)) (site v))
  fold : ∀ {u v w} (e:A.arc u v) (k:A.localGroup v) (d:A.arc v w),
    a.act (φ (A.jump e*k*A.jump d)) (site w)=site u →
      u=w ∧ A.jump e*k*A.jump d∈A.localGroup u

variable {A} {a:Action H D t} {φ:G→*H} (m:Target A a φ)

def dest (A:Diagram V G) {u v} (_:A.arc u v) := v

def avoids (e:A.arc u v) : Word A v w→Prop
  | .vertex _ => True
  | .step k d _ => a.act (φ (A.jump e*k*A.jump d)) (m.site (dest A d))≠m.site u

def Clean : {u v:V}→Word A u v→Prop
  | _,_,.vertex _ => True
  | _,_,.step _ e tail => avoids m e tail ∧ Clean tail

theorem shorten (x:Word A u v) : Clean m x ∨ ∃y:Word A u v,y.value=x.value ∧ y.length<x.length := by
  induction x with
  | vertex => exact Or.inl trivial
  | step p e z ih =>
    rcases ih with ok | ⟨y,same,len⟩
    · by_cases keep:avoids m e z
      · exact Or.inl ⟨keep,ok⟩
      · right
        cases z with
        | vertex => exact False.elim (keep trivial)
        | step k d tail =>
          have hit : a.act (φ (A.jump e*k*A.jump d)) (m.site (dest A d))=m.site _ := Classical.byContradiction keep
          obtain ⟨eq,localHit⟩ := m.fold e k d hit
          cases eq
          let s := A.jump e*k*A.jump d
          refine ⟨Word.front (p*⟨s,localHit⟩) tail,?_,?_⟩
          · rw [Word.front_value]
            change ((p:G)*(A.jump e*k*A.jump d))*_=_
            simp [Word.value,mul_assoc]
          · simp [Word.front_length,Word.length]
    · exact Or.inr ⟨.step p e y,congrArg ((p:G)*A.jump e*·) same,Nat.add_lt_add_right len 1⟩

theorem normalize (x:Word A u v) : ∃y:Word A u v,Clean m y ∧ y.value=x.value := by
  rcases shorten m x with yes | ⟨z,same,less⟩
  · exact ⟨x,yes,rfl⟩
  · obtain ⟨y,hy,eq⟩ := normalize z
    exact ⟨y,hy,eq.trans same⟩
termination_by x.length

#print axioms normalize
end WellNestedWordProblem.BassSerre.PathImmersion

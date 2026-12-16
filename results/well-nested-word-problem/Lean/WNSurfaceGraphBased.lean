import WNSurfaceGraphDevelopment
namespace WellNestedWordProblem.BassSerre.PathImmersion
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G H V D:Type} [Group G] [Group H] {t:Rooted D} {A:Diagram V G}

def concat : Word A u v→Word A v w→Word A u w
  | .vertex p,y => Word.front p y
  | .step p e q,y => .step p e (concat q y)

theorem concat_value (x:Word A u v) (y:Word A v w) : (concat x y).value=x.value*y.value := by
  induction x with
  | vertex => exact Word.front_value .. 
  | step p e q ih => simpa only [concat,Word.value,ih,mul_assoc]

structure Reverse (A:Diagram V G) where
  rev : ∀{u v},A.arc u v→A.arc v u
  inverse : ∀{u v} (e:A.arc u v),A.jump (rev e)=(A.jump e)⁻¹

def flip (d:Reverse A) : Word A u v→Word A v u
  | .vertex p => .vertex p⁻¹
  | .step p e q => concat (flip d q) (.step 1 (d.rev e) (.vertex p⁻¹))

theorem flip_value (d:Reverse A) (x:Word A u v) : (flip d x).value=x.value⁻¹ := by
  induction x with
  | vertex => rfl
  | step p e q ih => simp [flip,concat_value,Word.value,d.inverse,ih,mul_assoc]

def based (d:Reverse A) (o:V) : Subgroup G where
  carrier := {g | ∃x:Word A o o,x.value=g}
  one_mem' := ⟨.vertex 1,rfl⟩
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨concat x y,concat_value ..⟩
  inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨flip d x,flip_value ..⟩

def generators (A:Diagram V G) : Set G :=
  {x | (∃v,x∈A.localGroup v) ∨ ∃u v,∃e:A.arc u v,A.jump e=x}

theorem all_based (d:Reverse A) (o:V) (reaches:∀v,∃x:Word A o v,x.value=1)
    (generate:Subgroup.closure (generators A)=⊤) (g:G) : ∃x:Word A o o,x.value=g := by
  have insert (u v:V) (w:Word A u v) : w.value∈based d o := by
    obtain ⟨x,hx⟩ := reaches u
    obtain ⟨y,hy⟩ := reaches v
    exact ⟨concat (concat x w) (flip d y),by simp only [concat_value,flip_value,hx,hy,inv_one,one_mul,mul_one]⟩
  have incl : generators A⊆based d o := by
    intro x hx
    rcases hx with ⟨v,mem⟩|⟨u,v,e,rfl⟩
    · exact insert v v (.vertex ⟨x,mem⟩)
    · have w := insert u v (.step 1 e (.vertex 1)); simpa [Word.value] using w
  have all := (Subgroup.closure_le _).mpr incl
  rw [generate] at all
  exact all (Subgroup.mem_top g)

theorem presentation_injective {a:Action H D t} {φ:G→*H} (m:Target A a φ) (d:Reverse A)
    (o:V) (root:m.site o=t.root) (reaches:∀v,∃x:Word A o v,x.value=1)
    (generate:Subgroup.closure (generators A)=⊤)
    (faithful:∀p:A.localGroup o,φ (p:G)=1→(p:G)=1) : Function.Injective φ :=
  develop_injective m o root (all_based d o reaches generate) faithful
#print axioms presentation_injective
end WellNestedWordProblem.BassSerre.PathImmersion

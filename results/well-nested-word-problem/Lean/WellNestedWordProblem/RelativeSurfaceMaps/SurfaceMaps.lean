import WNBassGeometricSourceFamily
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance
namespace Relative
variable {I J₀ H K:Type} [Group H] [Group K]
/-- A π₁-injective map of connected group pairs that injects the marked
peripheral cosets, in the algebraic sense of Wilton §1.1. -/
structure Hom (target:I→H) (rim:J₀→K) where
  hom:K→*H
  faithful:Function.Injective hom
  port:J₀→I
  degree:J₀→ℕ
  positive:∀j,0<degree j
  sign:J₀→Bool
  turn:J₀→H
  reads:∀j,hom (rim j)=turn j*(signed (sign j) (target (port j)))^(degree j)*(turn j)⁻¹
  essential:∀i j x,port i=port j→(turn j)⁻¹*hom x*turn i∈Subgroup.zpowers (target (port j))→
    i=j ∧ x∈Subgroup.zpowers (rim j)
inductive Surface (target:I→H) : Type 1 where
  | orient (g b:ℕ) (K:Type) [grp:Group K] (m:Model K g (b+1)) (map:Hom target m.generators.boundary)
  | cross (r b:ℕ) (map:Hom target (fun j:Crosscap.Faces b=>value FreeGroup.of (Crosscap.rims (r+1) b j)))
variable {target:I→H}
def Surface.J (S:Surface target):Type:=by cases S with | orient _ b _ _ _=>exact Fin (b+1) | cross _ b _=>exact Crosscap.Faces b
instance instFintypeJ (S:Surface target):Fintype S.J:=by cases S <;> dsimp [Surface.J] <;> infer_instance
def Surface.port (S:Surface target):S.J→I:=by cases S with | orient _ _ _ _ f=>exact f.port | cross _ _ f=>exact f.port
def Surface.degree (S:Surface target):S.J→ℕ:=by cases S with | orient _ _ _ _ f=>exact f.degree | cross _ _ f=>exact f.degree
structure Admissible (target:I→H) where
  V:Type
  [finite:Fintype V]
  piece:V→Surface target
  sheets:ℕ
  pos:0<sheets
  uniform:∀i,total (fun j:(v:V)×(piece v).J=>(piece j.1).port j.2) (fun j=>(piece j.1).degree j.2) i=sheets
attribute [instance] Admissible.finite
/-- The noncyclic case of the existence assertion in Wilton 5.11, expressed
solely for finite-rank marked free groups and their peripheral maps. -/
def Existence:Prop:=∀(H I E:Type) [Group H] [Fintype I] [Fintype E] [DecidableEq E] [Nontrivial E]
    (u:H≃*FreeGroup E) (target:I→H), (∀i,target i≠1) →
    ¬HasFreeSplitting (fun i=>(u (target i)).toWord) → Nonempty (Admissible target)

variable {G:Type} [Group G] {A:BassSerre.CyclicVertex.CylinderAtlas G} {l:A.Old}
local notation "periph" => BassSerre.CyclicVertex.valueAtPort A.d l.val A.z
def Hom.atOld {rim:J₀→K} (f:Hom periph rim):PeripheralData A l rim:=
  ⟨f.hom,f.faithful,f.port,f.degree,f.positive,f.sign,f.turn,f.reads,f.essential⟩
def Surface.localized (S:Surface periph):Source A l:=by
  cases S with
  | orient g b K m f=>exact .orient g b K m f.atOld
  | cross r b f=>exact .cross r b f.atOld
def Surface.names (S:Surface periph):S.J≃S.localized.J:=by cases S <;> exact Equiv.refl _
theorem Surface.port_local (S:Surface periph) (j:S.J):S.localized.port (S.names j)=S.port j:=by cases S <;> rfl
theorem Surface.degree_local (S:Surface periph) (j:S.J):S.localized.degree (S.names j)=S.degree j:=by cases S <;> rfl
end Relative
end WellNestedWordProblem.RelativeSurfaceMaps

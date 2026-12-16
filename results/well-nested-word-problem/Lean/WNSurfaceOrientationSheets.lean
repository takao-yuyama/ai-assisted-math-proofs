import WNSurfaceOrientationPresentation

namespace WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley
variable {G:Type} [Group G]
attribute [local instance] WNPlane.projectInstance

scoped instance sheetsMath (G:Type) [Group G] : Group (SurfaceMCFG.Cayley.Sheets G) :=
  @WNPlane.mathGroup _ (@SurfaceMCFG.Cayley.sheetGroup G (WNPlane.projectLaw G))

def coordList (k:ℕ) := detach 1 (standardPairs k)
def decoded (k:ℕ) := tabulate k (coordList k)

theorem decoded_all (k:ℕ) : List.ofFn (decoded k)=coordList k :=
  ofFn_tabulate _ (by simp [coordList,standardPairs,detach_length])

theorem balanced (k:ℕ) : direct (coordList k)=opposite (coordList k) := by
  have h := clash_eq (1:SurfaceMCFG.Cayley.Vertex k) (coordList k)
  rw [coordList,attach_detach,standard_rel] at h
  exact eq_of_mul_inv_eq_one (by simpa [conj,coordList] using h.symm)

def firstTwo (k:ℕ) := (direct (coordList k))⁻¹

def sheetLetter (k:ℕ) : Option (Fin k)→SurfaceMCFG.Cayley.Sheets (SurfaceMCFG.Cayley.Vertex k)
  | none => SurfaceMCFG.Cayley.exchange 1 (firstTwo k)
  | some i => SurfaceMCFG.Cayley.exchange (decoded k i).1 (decoded k i).2

private theorem product_fixed (w:List (G×G)) :
    (w.map (fun p=>SurfaceMCFG.Cayley.fixed p.1 p.2)).prod=SurfaceMCFG.Cayley.fixed ((w.map Prod.fst).prod) ((w.map Prod.snd).prod) := by
  induction w with
  | nil => rfl
  | cons p w ih => simp only [List.map_cons,List.prod_cons]; rw [ih]; rfl

theorem squares_sheets (k:ℕ) : squares (sheetLetter k)=1 := by
  have x (p:SurfaceMCFG.Cayley.Vertex k×SurfaceMCFG.Cayley.Vertex k) : (SurfaceMCFG.Cayley.exchange p.1 p.2)^2=SurfaceMCFG.Cayley.fixed (p.1*p.2) (p.2*p.1) := by rw [pow_two]; rfl
  have y : (SurfaceMCFG.Cayley.exchange (1:SurfaceMCFG.Cayley.Vertex k) (firstTwo k))^2=SurfaceMCFG.Cayley.fixed (firstTwo k) (firstTwo k) := by
    rw [pow_two]
    change SurfaceMCFG.Cayley.fixed (1*firstTwo k) (firstTwo k*1)=_
    simp
  have all : List.ofFn (fun i:Fin k=>sheetLetter k (some i)^2) =
      (coordList k).map (fun p=>SurfaceMCFG.Cayley.fixed (p.1*p.2) (p.2*p.1)) := by
    rw [←decoded_all,List.map_ofFn]
    exact congrArg List.ofFn (funext (fun i=>x (decoded k i)))
  have flatten (w:List (SurfaceMCFG.Cayley.Vertex k×SurfaceMCFG.Cayley.Vertex k)) :
      (w.map (fun p=>SurfaceMCFG.Cayley.fixed (p.1*p.2) (p.2*p.1))).prod=SurfaceMCFG.Cayley.fixed (direct w) (opposite w) := by
    have h := product_fixed (w.map (fun p=>(p.1*p.2,p.2*p.1)))
    simpa [List.map_map,Function.comp_def,direct,opposite] using h
  rw [squares,all,flatten,show sheetLetter k none=SurfaceMCFG.Cayley.exchange 1 (firstTwo k) from rfl,y]
  change SurfaceMCFG.Cayley.fixed (firstTwo k*direct (coordList k)) (firstTwo k*opposite (coordList k))=1
  rw [←balanced,firstTwo,inv_mul_cancel]; rfl

noncomputable def schreier (k:ℕ) : Square k→*SurfaceMCFG.Cayley.Sheets (SurfaceMCFG.Cayley.Vertex k) := squareHom _ (squares_sheets k)

theorem record_side (k:ℕ) (i:Option (Fin k)) : schreier k (side k i)=sheetLetter k i := square_value .. 

def evenSheets (G:Type) [Group G] : Subgroup (SurfaceMCFG.Cayley.Sheets G) where
  carrier := {s | s.flip=false}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change (a.flip^^b.flip)=false; change a.flip=false at ha; change b.flip=false at hb; rw [ha,hb]; rfl
  inv_mem' {a} ha := ha

def first (G:Type) [Group G] : evenSheets G→*G where
  toFun x := x.val.first
  map_one' := rfl
  map_mul' x y := by
    change x.val.first*(if x.val.flip then y.val.second else y.val.first)=x.val.first*y.val.first
    rw [show x.val.flip=false from x.property]; rfl

noncomputable def evenPart (k:ℕ) : Subgroup (Square k) := (evenSheets (SurfaceMCFG.Cayley.Vertex k)).comap (schreier k)
noncomputable def recover (k:ℕ) : evenPart k→*SurfaceMCFG.Cayley.Vertex k :=
  (first (SurfaceMCFG.Cayley.Vertex k)).comp {
    toFun := fun x:evenPart k=>⟨schreier k x.val,x.property⟩
    map_one' := Subtype.ext (schreier k).map_one
    map_mul' := fun x y=>Subtype.ext ((schreier k).map_mul x.val y.val) }

def raw (k:ℕ) (i:Fin k) : Square k×Square k :=
  (side k (some i)*(side k none)⁻¹,side k none*side k (some i))

theorem raw_sheets (k:ℕ) (i:Fin k) :
    schreier k (raw k i).1=SurfaceMCFG.Cayley.fixed (decoded k i).1 ((decoded k i).2*(firstTwo k)⁻¹) ∧
    schreier k (raw k i).2=SurfaceMCFG.Cayley.fixed (decoded k i).2 (firstTwo k*(decoded k i).1) := by
  simp only [raw,map_mul,map_inv,record_side,sheetLetter]
  constructor
  · change SurfaceMCFG.Cayley.fixed ((decoded k i).1*(1:SurfaceMCFG.Cayley.Vertex k)⁻¹) ((decoded k i).2*(firstTwo k)⁻¹)=_; simp
  · change SurfaceMCFG.Cayley.fixed ((1:SurfaceMCFG.Cayley.Vertex k)*(decoded k i).2) (firstTwo k*(decoded k i).1)=_; simp

def liftPair (k:ℕ) (i:Fin k) : evenPart k×evenPart k :=
  (⟨(raw k i).1,by change (schreier k (raw k i).1).flip=false; rw [(raw_sheets k i).1]; rfl⟩,
   ⟨(raw k i).2,by change (schreier k (raw k i).2).flip=false; rw [(raw_sheets k i).2]; rfl⟩)

theorem recover_pair (k:ℕ) (i:Fin k) : pairMap (recover k) (liftPair k i)=decoded k i := by
  apply Prod.ext
  · change (schreier k (raw k i).1).first=_; rw [(raw_sheets k i).1]; rfl
  · change (schreier k (raw k i).2).first=_; rw [(raw_sheets k i).2]; rfl

#print axioms recover_pair
end WellNestedWordProblem.SurfaceOrientation

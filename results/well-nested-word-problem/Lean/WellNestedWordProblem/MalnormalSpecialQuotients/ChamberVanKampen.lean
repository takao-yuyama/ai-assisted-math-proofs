import WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentReadings

/-! Van Kampen for two upward closed parts of a face order.
Every comparable pair, and every composable pair of face arrows,
lies on at least one side. Compatible group-valued readings on
the two fundamental groupoids therefore glue uniquely. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
open CategoryTheory
noncomputable section
variable {C K:Type} [Preorder C] [Group K]

structure Reading (C K:Type) [Preorder C] [Group K] where
  read : ∀{x y:C},x≤y→K
  one : ∀x:C,read (le_refl x)=1
  mul : ∀{x y z:C} (h:x≤y) (k:y≤z),read (h.trans k)=read k*read h

def Reading.functor (r:Reading C K) : C⥤SingleObj K where
  obj _:=SingleObj.star _
  map h:=r.read (leOfHom h)
  map_id x:=r.one x
  map_comp h k:=r.mul (leOfHom h) (leOfHom k)

def readOf (F:FreeGroupoid C⥤SingleObj K):Reading C K where
  read h:=F.map (FreeGroupoid.homMk (homOfLE h))
  one x:=by
    change F.map ((FreeGroupoid.of C).map (𝟙 x))=1
    exact (congrArg F.map ((FreeGroupoid.of C).map_id x)).trans (F.map_id _)
  mul h k:=by
    have eq:FreeGroupoid.homMk (homOfLE (h.trans k))=FreeGroupoid.homMk (homOfLE h)≫FreeGroupoid.homMk (homOfLE k):=
      (FreeGroupoid.of C).map_comp _ _
    rw [eq]
    exact F.map_comp _ _

variable (P Q:C→Prop) (upP:∀{x y},x≤y→P x→P y) (upQ:∀{x y},x≤y→Q x→Q y) (cover:∀x,P x∨Q x)
variable (s:Reading {x//P x} K) (t:Reading {x//Q x} K)

def sideRead {x y:C} (r:Reading {x//P x} K) (px:P x) (py:P y) (h:x≤y) : K:=
  r.read (x:=⟨x,px⟩) (y:=⟨y,py⟩) h

def Match:Prop:=∀{x y:C} (px:P x) (qx:Q x) (py:P y) (qy:Q y) (h:x≤y),
    sideRead P s px py h=sideRead Q t qx qy h

variable (fit:Match P Q s t)

def combined {x y:C} (h:x≤y) : K:=by
  classical
  exact if yes:P x then sideRead P s yes (upP h yes) h else
    sideRead Q t ((cover x).resolve_left yes) (upQ h ((cover x).resolve_left yes)) h

theorem first {x y:C} (h:x≤y) (p:P x) :
    combined P Q upP upQ cover s t h=sideRead P s p (upP h p) h := by classical simp [combined,p]

include fit in
theorem second {x y:C} (h:x≤y) (q:Q x) :
    combined P Q upP upQ cover s t h=sideRead Q t q (upQ h q) h := by
  classical
  by_cases p:P x
  · exact (first P Q upP upQ cover s t h p).trans (fit p q _ _ h)
  · simp [combined,p]

def merged : Reading C K where
  read:=combined P Q upP upQ cover s t
  one x:=by
    rcases cover x with p|q
    · rw [first P Q upP upQ cover s t _ p]; exact s.one ⟨_,p⟩
    · rw [second P Q upP upQ cover s t fit _ q]; exact t.one ⟨_,q⟩
  mul {x y z} h k:=by
    rcases cover x with p|q
    · rw [first P Q upP upQ cover s t _ p,first P Q upP upQ cover s t k (upP h p),first P Q upP upQ cover s t h p]
      exact s.mul (x:=⟨x,p⟩) (y:=⟨y,upP h p⟩) (z:=⟨z,upP k (upP h p)⟩) h k
    · rw [second P Q upP upQ cover s t fit _ q,second P Q upP upQ cover s t fit k (upQ h q),second P Q upP upQ cover s t fit h q]
      exact t.mul (x:=⟨x,q⟩) (y:=⟨y,upQ h q⟩) (z:=⟨z,upQ k (upQ h q)⟩) h k

variable (S:FreeGroupoid {x//P x}⥤SingleObj K) (T:FreeGroupoid {x//Q x}⥤SingleObj K)

def fromPart (F:C→Prop):FreeGroupoid {x//F x}⥤FreeGroupoid C :=
  FreeGroupoid.map (show Monotone (fun x:{x//F x}=>x.val) from fun _ _ h=>h).functor

def Amalgamates (H:FreeGroupoid C⥤SingleObj K) := (∀{x y:FreeGroupoid {x//P x}} (p:x⟶y),(H.map ((fromPart P).map p):K)=S.map p) ∧
    ∀{x y:FreeGroupoid {x//Q x}} (p:x⟶y),(H.map ((fromPart Q).map p):K)=T.map p

include upP upQ cover in
theorem pushout (fit_:Match P Q (readOf S) (readOf T)) :
    ∃H:FreeGroupoid C⥤SingleObj K,Amalgamates P Q S T H ∧
      ∀J,Amalgamates P Q S T J → ∀{x y:FreeGroupoid C} (f:x⟶y),(J.map f:K)=H.map f := by
  let r:=merged P Q upP upQ cover (readOf S) (readOf T) fit_
  let H:=FreeGroupoid.lift r.functor
  have h1:∀{x y:FreeGroupoid {x//P x}} (p:x⟶y),(H.map ((fromPart P).map p):K)=S.map p:=by
    apply Attachments.all_arrows (fromPart P⋙H) S
    intro a b f
    exact (FreeGroupoid.lift_map_homMk r.functor (homOfLE (show a.val≤b.val from leOfHom f))).trans
      (first P Q upP upQ cover (readOf S) (readOf T) _ a.property)
  have h2:∀{x y:FreeGroupoid {x//Q x}} (p:x⟶y),(H.map ((fromPart Q).map p):K)=T.map p:=by
    apply Attachments.all_arrows (fromPart Q⋙H) T
    intro a b f
    exact (FreeGroupoid.lift_map_homMk r.functor (homOfLE (show a.val≤b.val from leOfHom f))).trans
      (second P Q upP upQ cover (readOf S) (readOf T) fit_ _ a.property)
  refine ⟨H,⟨h1,h2⟩,?_⟩
  intro J hj
  apply Attachments.all_arrows J H
  intro a b p
  rcases cover a with p₁|p₂
  · let f:=FreeGroupoid.homMk (homOfLE (show (⟨a,p₁⟩:{x//P x})≤⟨b,upP (leOfHom p) p₁⟩ from leOfHom p))
    exact (hj.1 f).trans (h1 f).symm
  · let f:=FreeGroupoid.homMk (homOfLE (show (⟨a,p₂⟩:{x//Q x})≤⟨b,upQ (leOfHom p) p₂⟩ from leOfHom p))
    exact (hj.2 f).trans (h2 f).symm

#print axioms pushout
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing


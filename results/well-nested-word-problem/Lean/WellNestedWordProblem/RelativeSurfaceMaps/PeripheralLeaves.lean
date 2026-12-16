import WellNestedWordProblem.RelativeSurfaceMaps.DevelopedCosets
namespace WellNestedWordProblem.BassSerre.PathImmersion.Peripheral
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G H V U I:Type} [Group G] [Group H] {t:Rooted U}
variable {A:Diagram V G} {a:Action H U t} {φ:G→*H}
variable (A) (v:I→V)
inductive Arc:(V⊕I)→(V⊕I)→Type
  | old {w z:V} (e:A.arc w z):Arc (.inl w) (.inl z)
  | enter {w:V} (j:I) (at_:w=v j):Arc (.inl w) (.inr j)
  | leave {w:V} (j:I) (at_:w=v j):Arc (.inr j) (.inl w)

def enlarged (r:I→G):Diagram (V⊕I) G where
  arc:=Arc A v
  localGroup:=Sum.elim A.localGroup (fun j=>Subgroup.zpowers (r j))
  jump:=fun e=>match e with
    | .old h=>A.jump h
    | .enter ..| .leave ..=>1

variable {A v} (m:Target A a φ)
structure LeafData (v:I→V) (r:I→G) (point:I→U) where
  belongs:∀i,r i∈A.localGroup (v i)
  fixed:∀i,a.act (φ (r i)) (point i)=point i
  adjacent:∀i,t.Adj (m.site (v i)) (point i)
  incoming:∀{w u} (e:A.arc w u) (j:I),u=v j→∀k:A.localGroup u,
    a.act (φ (A.jump e*k)) (point j)≠m.site w
  outgoing:∀{w u} (e:A.arc w u) (j:I),w=v j→∀k:A.localGroup w,
    a.act (φ ((k:G)*A.jump e)) (m.site u)≠point j
  separated:∀i j (u:V),u=v i→u=v j→∀k:A.localGroup u,
    a.act (φ (k:G)) (point j)=point i→i=j ∧ (k:G)∈Subgroup.zpowers (r i)

variable {r:I→G} {point:I→U}
noncomputable def attach (D:LeafData m v r point):Target (enlarged A v r) a φ where
  site:=Sum.elim m.site point
  fixed:=by
    rintro (w|j) k
    · exact m.fixed w k
    · obtain ⟨p,n,hn⟩:=k
      change a.act (φ p) (point j)=point j
      change (r j)^n=p at hn
      have f:φ (r j)∈WNPlane.FreeFactors.Fix a (point j):=D.fixed j
      rw [←hn,map_zpow];exact (WNPlane.FreeFactors.Fix a _).zpow_mem f n
  adjacency:=by
    intro u w e; cases e with
    | old e=>exact m.adjacency e
    | enter j at_=>cases at_;simpa [enlarged,act_one] using D.adjacent j
    | leave j at_=>cases at_;simpa [enlarged,act_one] using (D.adjacent j).symm
  fold:=by
    intro u w z e k f hit
    cases e with
    | old e=>
      cases f with
      | old f=>obtain ⟨eq,mem⟩:=m.fold e k f hit; exact ⟨congrArg Sum.inl eq,mem⟩
      | enter j at_=>
        exact (D.incoming e j at_ k (by simpa [enlarged] using hit)).elim
    | enter j hin=>
      cases f with
      | leave j hout=>
        refine ⟨congrArg Sum.inl (hin.trans hout.symm),?_⟩
        simp only [enlarged,one_mul,mul_one,Sum.elim_inl]
        rw [hin];exact (Subgroup.zpowers_le.mpr (D.belongs j)) k.property
    | leave i hin=>
      cases f with
      | old e=>exact (D.outgoing e i hin k (by simpa [enlarged] using hit)).elim
      | enter j hout=>
        obtain ⟨eq,mem⟩:=D.separated i j _ hin hout k (by simpa [enlarged] using hit)
        exact ⟨congrArg Sum.inr eq,by simpa [enlarged] using mem⟩

def oldWord {u z:V}:(w:Word A u z)→Word (enlarged A v r) (.inl u) (.inl z)
  | .vertex p=>.vertex p
  | .step p e w=>.step p (.old e) (oldWord w)
theorem old_value {u z:V} (w:Word A u z):(oldWord (v:=v) (r:=r) w).value=w.value:=by
  induction w with
  | vertex=>rfl
  | step p e w ih=>simp only [oldWord,Word.value,ih];rfl

theorem marked_cosets (D:LeafData m v r point) (i j:I) (w:Word A (v i) (v j))
    (hit:a.act (φ w.value) (point j)=point i):i=j ∧ w.value∈Subgroup.zpowers (r i):=by
  let B:=enlarged A v r
  let tail:Word B (.inl (v j)) (.inr j):=.step 1 (.enter j rfl) (.vertex 1)
  let path:Word B (.inr i) (.inr j):=.step 1 (.leave i rfl) (concat (oldWord w) tail)
  have val:path.value=w.value:=by
    change 1*1*(concat (oldWord w) tail).value=_
    rw [concat_value,old_value]
    change 1*1*(w.value*(1*1*1))=w.value
    simp
  obtain ⟨eq,mem⟩:=(attach m D).vertex_coset path (by change a.act (φ path.value) (point j)=point i;rw [val,hit])
  change path.value∈Subgroup.zpowers (r i) at mem
  exact ⟨Sum.inr.inj eq,val ▸ mem⟩

#print axioms marked_cosets
end WellNestedWordProblem.BassSerre.PathImmersion.Peripheral

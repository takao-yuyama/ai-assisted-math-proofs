import WellNestedWordProblem.MalnormalSpecialQuotients.GroupoidLetters
import WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentReadings

/-! Each peripheral based group may be filled independently.
Remaining vertex-frame and attaching-edge letters are free. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Attachments WellNestedWordProblem.MalnormalSpecialQuotients.Frames WellNestedWordProblem.MalnormalSpecialQuotients.Terminal Monoid
noncomputable section
variable {B R U:Type} [Preorder R] (A:Ports B R U)
abbrev Red:=FreeGroupoid R
abbrev Index (R:Type) [Preorder R]:=Component (FreeGroupoid R)
abbrev LocalGroup (i:Index R):=End (origin i)
abbrev Large (A:Ports B R U):=FreeGroupoid (Sites A)
abbrev redIn : Red (R:=R)⥤Large A:=FreeGroupoid.map (redFunctor A)
variable (N:(i:Index R)→Subgroup (LocalGroup i)) [∀i,(N i).Normal]
abbrev FinPart (i:Index R):=LocalGroup i ⧸ N i
abbrev Words:=Whole (FinPart N) ((FreeGroupoid R)⊕U)

def freeGen (j:(FreeGroupoid R)⊕U) : Words N (U:=U):=includeFree (FinPart N) j (Multiplicative.ofAdd (1:ℤ))
def factor (i:Index R) : LocalGroup i→*Words N (U:=U):=(includeFinite (FinPart N) i).comp (QuotientGroup.mk' (N i))
def redReading : FreeGroupoid R⥤SingleObj (Words N (U:=U)) :=
  diagram (fun x=>freeGen N (.inl x)) (factor N)
def reading : Large A⥤SingleObj (Words N (U:=U)) :=
  FreeGroupoid.lift (extend A (FreeGroupoid.of R⋙redReading N) (fun _=>SingleObj.star _) (fun u=>freeGen N (.inr u)))

theorem reads_red {r s:FreeGroupoid R} (g:r⟶s) :
    ((reading A N).map ((redIn A).map g):Words N)=(redReading N).map g := by
  apply all_arrows ((redIn A)⋙reading A N) (redReading N) _ g
  intro x y h
  change (FreeGroupoid.lift _).map ((FreeGroupoid.map (redFunctor A)).map (FreeGroupoid.homMk h))=_
  exact (FreeGroupoid.lift_map_homMk _ ((redFunctor A).map h)).trans (on_red A _ _ _ h)

theorem reads_port (u:U) : ((reading A N).map (FreeGroupoid.homMk (homOfLE (attaches A u))):Words N)=freeGen N (.inr u) := by
  rw [reading,FreeGroupoid.lift_map_homMk]
  exact on_port ..

variable (o:Large A)
def localAt (i:Index R) : LocalGroup i→*End o:=atBase (redIn A⋙transport o) (origin i)
abbrev nucleus := Subgroup.normalClosure (⋃i,((N i).map (localAt A o i):Set (End o)))

theorem kills {g:End o} (hg:g∈nucleus A N o) : (reading A N).map g=(1:Words N (U:=U)) := by
  let κ:=atBase (reading A N) o
  have sub:nucleus A N o≤κ.ker:=by
    apply Subgroup.normalClosure_le_normal
    rintro a ha
    obtain ⟨i,n,hn,rfl⟩:=Set.mem_iUnion.mp ha
    let h:=(redIn A).map n
    change (reading A N).map (value o h)=(1:Words N (U:=U))
    by_cases yes:Seen o ((redIn A).obj (origin i))
    · rw [value_seen o h yes yes]
      rw [Functor.map_comp,Functor.map_comp]
      have vanish: (reading A N).map h=(1:Words N (U:=U)):=(reads_red A N n).trans
        (kills_normal (fun x=>freeGen N (.inl x)) (factor N) N
          (fun j u hu=>by change includeFinite (FinPart N) j (QuotientGroup.mk' (N j) u)=(1:Words N (U:=U))
                          have trivial:QuotientGroup.mk' (N j) u=1:=(QuotientGroup.eq_one_iff u).mpr hu
                          rw [trivial,map_one]) i hn)
      change @HMul.hMul (Words N (U:=U)) _ _ _ (@HMul.hMul (Words N (U:=U)) _ _ _ ((reading A N).map (Groupoid.inv (route o _ yes))) ((reading A N).map h)) ((reading A N).map (route o _ yes))=1
      rw [read_inv,vanish,mul_one,inv_mul_cancel]
    · rw [value_unseen o _ yes]
      exact (reading A N).map_id _
  exact sub hg

def encoded : End o ⧸ nucleus A N o →* Words N (U:=U):=
  QuotientGroup.lift _ (atBase (reading A N) o) (fun g h=>kills A N o h)

#print axioms encoded
end
end WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph


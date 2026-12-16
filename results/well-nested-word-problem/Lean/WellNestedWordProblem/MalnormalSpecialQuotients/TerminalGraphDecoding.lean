import WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraphEncoding

/-! Reconstruct a reading from the quotient peripheral factors and
the free frame and attachment letters. At the category level this
works for every group-valued reading killing the specified kernels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Attachments WellNestedWordProblem.MalnormalSpecialQuotients.Frames WellNestedWordProblem.MalnormalSpecialQuotients.Terminal Monoid
noncomputable section
variable {B R U K:Type} [Preorder R] [Group K] (A:Ports B R U)
variable (N:(i:Index R)→Subgroup (LocalGroup i)) [∀i,(N i).Normal]
variable (T:Large A⥤SingleObj K)
abbrev redTarget:=redIn A⋙T
variable (kill:∀i,N i≤(atBase (redTarget A T) (origin i)).ker)

def returnLoop (i:Index R) : FinPart N i →* K :=
  QuotientGroup.lift _ (atBase (redTarget A T) (origin i)) (kill i)

def returnFree : (FreeGroupoid R⊕U)→K
  | .inl r=>(redTarget A T).map (path r)
  | .inr u=>T.map (FreeGroupoid.homMk (homOfLE (attaches A u)))

def piece (j:Index R⊕(FreeGroupoid R⊕U)) : Terminal.Factor (FinPart N) (FreeGroupoid R⊕U) j→*K:=by
  cases j with
  | inl j=>exact returnLoop A N T kill j
  | inr j=>exact zpowersHom _ (returnFree A T j)

def decoder : Words N (U:=U)→*K:=CoprodI.lift (piece A N T kill)

theorem dec_loop (i:Index R) (g:LocalGroup i) :
    decoder A N T kill (factor N i g)=(redTarget A T).map g :=
  CoprodI.lift_of (piece A N T kill) (i:=.inl i) (QuotientGroup.mk' (N i) g)

theorem dec_free (j:FreeGroupoid R⊕U):decoder A N T kill (freeGen N j)=returnFree A T j := by
  have e:=CoprodI.lift_of (piece A N T kill) (i:=.inr j) (Multiplicative.ofAdd (1:ℤ))
  change decoder A N T kill (freeGen N j)=(returnFree A T j)^(1:ℤ) at e
  simpa only [zpow_one] using e

theorem dec_red {x y:FreeGroupoid R} (g:x⟶y) :
    decoder A N T kill ((redReading N).map g)=(redTarget A T).map g := by
  apply recovers origin (factor N) (fun r=>freeGen N (.inl r)) (redTarget A T) (decoder A N T kill)
    (same g) (path x) (path y) g (dec_loop A N T kill) (dec_free A N T kill (.inl x)) (dec_free A N T kill (.inl y))

theorem decoded {x y:Large A} (g:x⟶y) : decoder A N T kill ((reading A N).map g)=T.map g := by
  let F:=reading A N⋙SingleObj.mapHom _ _ (decoder A N T kill)
  apply all_arrows F T _ g
  apply agree A (FreeGroupoid.of _⋙F) (FreeGroupoid.of _⋙T)
  · intro u v h
    change decoder A N T kill ((reading A N).map ((redIn A).map (FreeGroupoid.homMk h)))=(redTarget A T).map (FreeGroupoid.homMk h)
    exact (congrArg (decoder A N T kill) (reads_red A N _)).trans (dec_red A N T kill _)
  · intro u
    exact (congrArg (decoder A N T kill) (reads_port A N u)).trans (dec_free A N T kill (.inr u))

#print axioms decoded
end
end WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph


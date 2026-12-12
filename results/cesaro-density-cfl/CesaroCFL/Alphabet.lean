import CesaroCFL.BracketWeights
import CesaroCFL.Blocks

namespace CesaroCFL

abbrev Inner := Red ⊕ Red

/-- The outer sign is the sum tag. The other three fields are the inner sign and
the red and blue labels, with the selected label first on each side. -/
abbrev Input := (Inner × Blue) ⊕ (Blue × Inner)

def inputLanguage : Language Input :=
  {w | MatchesWords (Brackets.unmatchedCloses ((Brackets.unmatchedCloses w).map Prod.fst))
    ((Brackets.unmatchedOpens w).map Prod.fst)}

end CesaroCFL

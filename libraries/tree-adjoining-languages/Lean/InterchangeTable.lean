import Std

namespace TreeAdjoiningLanguages.InterchangeTable

abbrev Row := Fin 5
abbrev Bits (m : Nat) := Row → Fin m → Bool

def tableWord {T : Type} {m : Nat} (order : Row → List (Fin m))
    (code : Row → Fin m → Bool → List T) (bits : Bits m) : List T :=
  (List.finRange 5).flatMap fun r => (order r).flatMap fun c => code r c (bits r c)

def columnConstant {m : Nat} (bits : Bits m) := ∀ r c, bits r c = bits 0 c

end TreeAdjoiningLanguages.InterchangeTable

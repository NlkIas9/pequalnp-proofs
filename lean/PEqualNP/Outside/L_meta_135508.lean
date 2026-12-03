import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135508
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (8645836980036103404 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135508

open PEqualNP.Outside.L_meta_135508 in
theorem PEqualNP.Outside.L_meta_135508 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8645836980036103404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
) := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    exact checkRows _ _ _ _ _ _

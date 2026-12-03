import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135610
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 12]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (400693426225409228 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135610

open PEqualNP.Outside.L_meta_135610 in
theorem PEqualNP.Outside.L_meta_135610 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (400693426225409228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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

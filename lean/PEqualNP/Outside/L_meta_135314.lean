import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135314
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18374349814331919637 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135314

open PEqualNP.Outside.L_meta_135314 in
theorem PEqualNP.Outside.L_meta_135314 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374349814331919637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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

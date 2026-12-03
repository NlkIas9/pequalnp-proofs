import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133124
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.not, [12]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (11596403920155246572 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_133124

open PEqualNP.Outside.L_meta_133124 in
theorem PEqualNP.Outside.L_meta_133124 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11596403920155246572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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

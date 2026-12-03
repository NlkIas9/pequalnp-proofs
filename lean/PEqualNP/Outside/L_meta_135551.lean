import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135551
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (6379449732372650922 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135551

open PEqualNP.Outside.L_meta_135551 in
theorem PEqualNP.Outside.L_meta_135551 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6379449732372650922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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

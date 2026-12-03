import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134462
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18374967265239006335 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134462

open PEqualNP.Outside.L_meta_134462 in
theorem PEqualNP.Outside.L_meta_134462 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967265239006335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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

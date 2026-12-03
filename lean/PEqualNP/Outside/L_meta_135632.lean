import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135632
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (3963228137490887418 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_135632

open PEqualNP.Outside.L_meta_135632 in
theorem PEqualNP.Outside.L_meta_135632 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3963228137490887418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134850
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17217261379211440947 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134850

open PEqualNP.Outside.L_meta_134850 in
theorem PEqualNP.Outside.L_meta_134850 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217261379211440947 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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

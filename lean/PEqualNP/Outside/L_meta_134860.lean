import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134860
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (14974340718572845875 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134860

open PEqualNP.Outside.L_meta_134860 in
theorem PEqualNP.Outside.L_meta_134860 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974340718572845875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134228
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [4, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18446650270765875975 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134228

open PEqualNP.Outside.L_meta_134228 in
theorem PEqualNP.Outside.L_meta_134228 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650270765875975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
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

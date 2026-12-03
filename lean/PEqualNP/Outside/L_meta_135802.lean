import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [10, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [13, 18]⟩, ⟨.not, [17]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [16, 21]⟩, ⟨.or, [22, 20]⟩, ⟨.and, [23, 24]⟩], 25⟩

theorem legal : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem fewNot : PEqualNP.NotBracket.notCount witness ≤ 1 := by decide

end PEqualNP.Outside.L_meta_135802_aux

theorem PEqualNP.Outside.L_meta_135802 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6525897758 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135802_aux.witness, PEqualNP.Outside.L_meta_135802_aux.legal, ?_, PEqualNP.Outside.L_meta_135802_aux.fewNot, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel

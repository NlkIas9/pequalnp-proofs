import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120076_aux
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩,
      ⟨GateOp.not, [1]⟩,
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [13, 9]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [12, 15]⟩,
      ⟨GateOp.and, [9, 11]⟩,
      ⟨GateOp.and, [17, 10]⟩,
      ⟨GateOp.or, [16, 18]⟩], 19⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.L_meta_120076_aux

open PEqualNP.Outside.L_meta_120076_aux in
theorem PEqualNP.Outside.L_meta_120076 : (
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366945 (5 * i.val + j.val)) C
    ) := ⟨wit, legal, earlier, by decide, by decide +kernel⟩

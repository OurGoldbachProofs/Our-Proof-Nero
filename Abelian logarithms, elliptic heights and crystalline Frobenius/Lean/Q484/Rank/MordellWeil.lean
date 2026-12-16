import Q484.Rank.Tensor

namespace Q484.Rank

/-- For the group of rational points, the external Mordell–Weil input is
finite generation over ℤ (Milne 1986, p. 149, Remark 20.11).
Base change to ℚ then gives the finite-dimensional rational point space. -/
theorem mordellWeil_finiteDimensional (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    FiniteDimensional ℚ (TensorProduct ℤ ℚ G) := by
  infer_instance

end Q484.Rank

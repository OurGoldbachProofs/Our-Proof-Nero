import Q484.Upper.Actual
import Q484.Tensor.Index

namespace Q484.NodeVary

open Q484.Upper

theorem frequency {V : Type*} [AddCommGroup V] [Finite V] (S W : AddSubgroup V) :
    FrequencyBudget S W (S ⊔ W).index :=
  ⟨le_rfl, (Q484.Tensor.intersection_frequencies S W).symm.le,
    (Q484.Tensor.intersection_index_mul S W).le⟩

end Q484.NodeVary

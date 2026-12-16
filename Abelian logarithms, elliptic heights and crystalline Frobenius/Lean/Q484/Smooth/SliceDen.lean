import Q484.Smooth.Ideal
import Q484.Smooth.KSlice

namespace Q484.Smooth

variable {R K I J S W : Type*} [CommRing R] [Field K] [Algebra R K]
    [Fintype I] [DecidableEq I] {D E : Ideal R}

theorem sliceInput_den (A : S → Matrix I I K) (input : Matrix I J K)
    (ha : ∀ t i j, IdealClears E (A t i j))
    (hi : ∀ i j, IdealClears D (input i j)) (v : List S) :
    ∀ i j, IdealClears (E ^ v.length * D) (((v.map A).prod * input) i j) := by
  induction v with
  | nil =>
    simpa only [List.length_nil, pow_zero, one_mul, Matrix.one_mul, List.map_nil, List.prod_nil] using hi
  | cons t v ih =>
    intro i j
    rw [List.length_cons, pow_succ', mul_assoc, List.map_cons, List.prod_cons,
      Matrix.mul_assoc, Matrix.mul_apply]
    exact IdealClears.sum fun k _ => (ha t i k).mul (ih k j)

theorem sliceK_den (A : S → Matrix I I K) (word : W → List S)
    (out : Matrix J I K) (input : Matrix I J K)
    (ha : ∀ t i j, IdealClears E (A t i j))
    (ho : ∀ i j, IdealClears D (out i j))
    (hi : ∀ i j, IdealClears D (input i j)) (x : W × J × J) :
    IdealClears (D * (E ^ (word x.1).length * D)) (sliceK A word out input x) := by
  unfold sliceK
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact IdealClears.sum fun k _ =>
    (ho x.2.1 k).mul (sliceInput_den A input ha hi (word x.1) k x.2.2)

end Q484.Smooth

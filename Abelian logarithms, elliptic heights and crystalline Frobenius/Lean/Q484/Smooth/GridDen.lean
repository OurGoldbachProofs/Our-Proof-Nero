import Q484.Smooth.SliceDen
import Q484.Smooth.SliceWord
import Q484.Smooth.StationDen

namespace Q484.Smooth

theorem grid_common_den {R K I J T : Type*} [CommRing R] [Field K] [Algebra R K]
    [Fintype I] [DecidableEq I] {D E : Ideal R} {n : ℕ}
    (s : Finset T) (v : Fin n × Bool → T → K) (A : Fin n × Bool → T → Matrix I I K)
    (C : Fin n × Bool → Matrix I I K)
    (out : Matrix J I K) (input : Matrix I J K)
    (hv : ∀ t k, IdealClears D (v t k))
    (ha : ∀ t k, k ∈ s → ∀ i j, IdealClears E (A t k i j))
    (hc : ∀ t i j, IdealClears (D ^ 2) (C t i j))
    (ho : ∀ i j, IdealClears D (out i j))
    (hi : ∀ i j, IdealClears D (input i j))
    (x : (Fin n → Bool) × J × J) :
    IdealClears (D * ((D^2 * E)^n * D))
      (sliceK ((fun t => ∑ k ∈ s, v t k • A t k) + C) word out input x) := by
  simpa only [word_length] using sliceK_den
    ((fun t => ∑ k ∈ s, v t k • A t k) + C) word out input
    (E := D^2 * E)
    (fun t => stationDen s (v t) (A t) (C t) (fun k _ => hv t k) (ha t) (hc t))
    ho hi x

end Q484.Smooth

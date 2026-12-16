import Q484.Crystal.TraceTransportPathAtlas

namespace Q484.Crystal
variable {R B T U S : Type*} [CommRing R] [CommRing B] [CommRing T] [CommRing U]
  [CommRing S] [Algebra R B] [Algebra R T] [Algebra R U] [Algebra R S]
  [Algebra B T] [Algebra U S] {L J : Type*} {I : Ideal U} {K : Ideal S} {N : ℕ}

theorem trace_transport_open_points
    (P : TracePathAtlas R U B I N L) (Q : TracePathAtlas R S T K N J)
    (l : L → J) (t z : B) (x y : T)
    (ht : algebraMap B T t = x * algebraMap B T z)
    (hz : y * algebraMap B T z = 1)
    (X Y D : J → S) (vals : ∀ j, Q.f j x = X j ∧ Q.f j y = Y j)
    (inv : ∀ j, Y j * D j = 1)
    (right : ∀ i, X (l i) * D (l i) = algebraMap U S (P.f i t) ∧
      D (l i) = algebraMap U S (P.f i z)) :
    ∀ i, Q.f (l i) (algebraMap B T t) = algebraMap U S (P.f i t) ∧
      Q.f (l i) (algebraMap B T z) = algebraMap U S (P.f i z) := by
  intro i
  have h := congrArg (Q.f (l i)) hz
  rw [map_mul,map_one,(vals _).2] at h
  have he : Q.f (l i) (algebraMap B T z) = D (l i) := by
    linear_combination D (l i) * h - Q.f (l i) (algebraMap B T z) * inv (l i)
  refine ⟨?_,he.trans (right i).2⟩
  rw [ht,map_mul,(vals _).1,he,(right i).1]

end Q484.Crystal


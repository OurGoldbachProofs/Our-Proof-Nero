import Mathlib

namespace Q473Plus.Volume

/-- Local calculation on an integral root chart. The contraction of
the coordinate prime is the least prime over the boundary equation,
even where other boundary components meet it. -/
theorem kummer_coordinate_prime {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S))
    (x : R) (t : S) (n : ℕ) (hn : 0 < n)
    (heq : algebraMap R S x = t ^ n)
    (ht : (Ideal.span ({t} : Set S)).IsPrime) :
    IsLeast {P : Ideal R | P.IsPrime ∧ x ∈ P}
      ((Ideal.span ({t} : Set S)).under R) := by
  constructor
  · refine ⟨ht.comap (algebraMap R S), ?_⟩
    change algebraMap R S x ∈ Ideal.span ({t} : Set S)
    rw [heq]
    exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton t)) n hn
  · intro P hP
    have : P.IsPrime := hP.1
    have hker : RingHom.ker (algebraMap R S) ≤ P := by
      intro z hz
      have hz0 : algebraMap R S z = 0 := hz
      rw [hinj (hz0.trans (map_zero _).symm)]
      exact P.zero_mem
    obtain ⟨Q, hQ, hcon⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S) P hker
    have hpow : t ^ n ∈ Q := by
      rw [← heq]
      change x ∈ Q.under R
      rw [hcon]
      exact hP.2
    have hle : Ideal.span ({t} : Set S) ≤ Q := by
      apply Ideal.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hQ.mem_of_pow_mem n hpow
    rw [← hcon]
    intro z hz
    exact hle (show algebraMap R S z ∈ Ideal.span ({t} : Set S) from hz)

/-- Each component through a point indexes a distinct minimal prime of
the local boundary. Thus two distinct components cannot meet there. -/
theorem kummer_components_unique {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S))
    (x : R) (t : S) (n : ℕ) (hn : 0 < n)
    (heq : algebraMap R S x = t ^ n)
    (ht : (Ideal.span ({t} : Set S)).IsPrime)
    {P Q : Ideal R}
    (hp : Minimal (fun J : Ideal R => J.IsPrime ∧ x ∈ J) P)
    (hq : Minimal (fun J : Ideal R => J.IsPrime ∧ x ∈ J) Q) : P = Q := by
  have h := kummer_coordinate_prime hinj x t n hn heq ht
  have hp' := h.2 hp.1
  have hq' := h.2 hq.1
  exact le_antisymm ((hp.2 h.1 hp').trans hq') ((hq.2 h.1 hq').trans hp')

/-- On the whole scheme-theoretic pullback, the marked support is
open and closed. This argument uses only the underlying topological
space and hence also works in the presence of nilpotents. -/
theorem marked_support_clopen {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (component : ι → Set X) (closed : ∀ i, IsClosed (component i))
    (cover : ∀ x, ∃ i, x ∈ component i)
    (unique : ∀ x i j, x ∈ component i → x ∈ component j → i = j)
    (marked : Set ι) : IsClopen (⋃ i ∈ marked, component i) := by
  have eq : (⋃ i ∈ marked, component i)ᶜ = ⋃ i ∈ markedᶜ, component i := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := cover x
      exact ⟨i, fun h => hx ⟨i, h, hi⟩, hi⟩
    · rintro ⟨i, hi, hxi⟩ ⟨j, hj, hxj⟩
      exact hi ((unique x i j hxi hxj).symm ▸ hj)
  refine ⟨marked.toFinite.isClosed_biUnion (fun i _ => closed i), ?_⟩
  rw [← isClosed_compl_iff, eq]
  exact markedᶜ.toFinite.isClosed_biUnion (fun i _ => closed i)

end Q473Plus.Volume

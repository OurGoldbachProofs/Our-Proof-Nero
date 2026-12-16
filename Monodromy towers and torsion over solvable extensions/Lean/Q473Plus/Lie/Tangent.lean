import Q473Plus.Lie.DeriveRadical

namespace Q473Plus.Lie
open MvPolynomial

theorem stable_span {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (S : Set A) (h : ∀ a ∈ S, D a ∈ Ideal.span S) :
    ∀ a ∈ Ideal.span S, D a ∈ Ideal.span S := by
  let I := Ideal.span S
  let J : Ideal A :=
    { carrier := {x | x ∈ I ∧ D x ∈ I}
      zero_mem' := ⟨I.zero_mem, by rw [map_zero]; exact I.zero_mem⟩
      add_mem' := by
        intro x y hx hy
        exact ⟨I.add_mem hx.1 hy.1, by rw [map_add]; exact I.add_mem hx.2 hy.2⟩
      smul_mem' := by
        intro r x hx
        refine ⟨I.smul_mem r hx.1, ?_⟩
        rw [smul_eq_mul,D.leibniz]
        exact I.add_mem (I.smul_mem r hx.2) (I.mul_mem_right _ hx.1) }
  have hj : I ≤ J := Ideal.span_le.mpr fun a ha => ⟨Ideal.subset_span ha,h a ha⟩
  exact fun _ ha => (hj ha).2

theorem tangent_zero {K σ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (S : Set (MvPolynomial σ K)) (hd : ∀ a ∈ S, D a ∈ Ideal.span S)
    (f : MvPolynomial σ K) (hf : ∀ x : σ → K, (∀ a ∈ S, aeval x a = 0) → aeval x f = 0)
    (x : σ → K) (hx : ∀ a ∈ S, aeval x a = 0) : aeval x (D f) = 0 := by
  have h : f ∈ (Ideal.span S).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),mem_vanishingIdeal_iff]
    exact fun y hy => hf y fun a ha => hy a (Ideal.subset_span ha)
  have dh := derive_radical D _ (stable_span D S hd) h
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),mem_vanishingIdeal_iff] at dh
  have hle : Ideal.span S ≤ RingHom.ker (aeval x : MvPolynomial σ K →ₐ[K] K).toRingHom :=
    Ideal.span_le.mpr fun a ha => hx a ha
  exact dh x (fun _ ha => hle ha)

end Q473Plus.Lie

import Q484.Local.IncidenceCertificate

namespace Q484.Crystal
open MvPolynomial

variable {σ I J S L : Type*} [Finite σ] [Fintype I] [Fintype J]
    [CommRing S] [Field L]

/-- Polynomial implications allow one extra inequation, the product
of all denominators and chord differences. -/
def validOn (g : S →+* L) (P : I → MvPolynomial σ S) (D : MvPolynomial σ S)
    (H : J → MvPolynomial σ S) : Prop :=
  ∀ z : σ → L, (∀ i, eval z (MvPolynomial.map g (P i)) = 0) →
    eval z (MvPolynomial.map g D) ≠ 0 → ∀ j, eval z (MvPolynomial.map g (H j)) = 0

theorem generic_certificate [IsAlgClosed L] (g : S →+* L)
    (P : I → MvPolynomial σ S) (D : MvPolynomial σ S)
    (H : J → MvPolynomial σ S) (law : validOn g P D H) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : J → I → MvPolynomial σ L, ∀ j,
      (MvPolynomial.map g (D * H j)) ^ n =
        ∑ i, a j i * MvPolynomial.map g (P i) := by
  obtain ⟨n,hn,a,ha⟩ := Q484.Local.incidence_certificate L ⊥
    (fun i => MvPolynomial.map g (P i)) (fun j => MvPolynomial.map g (D * H j)) (by
      intro z _ hz j
      rw [map_mul,map_mul]
      by_cases h : eval z (MvPolynomial.map g D) = 0
      · exact mul_eq_zero_of_left (by simpa [MvPolynomial.aeval_eq_eval] using h) _
      · exact mul_eq_zero_of_right _ (by
          simpa [MvPolynomial.aeval_eq_eval] using law z (by
            simpa [MvPolynomial.aeval_eq_eval] using hz) h j))
  exact ⟨n,hn,a,fun j => sub_eq_zero.mp (Ideal.mem_bot.mp (ha j))⟩

theorem specialize_certificate {B k : Type*} [CommRing B] [Field k]
    (g : S →+* L) (φ : S →+* B) (b : B →+* L) (hb : Function.Injective b)
    (comm : b.comp φ = g) (s : B →+* k)
    (P : I → MvPolynomial σ S) (D : MvPolynomial σ S) (H : J → MvPolynomial σ S)
    (n : ℕ) (a : J → I → MvPolynomial σ B)
    (cert : ∀ j, (MvPolynomial.map g (D * H j)) ^ n =
      ∑ i, MvPolynomial.map b (a j i) * MvPolynomial.map g (P i)) :
    validOn (s.comp φ) P D H := by
  intro z hz hd j
  have h : (MvPolynomial.map φ (D * H j)) ^ n =
      ∑ i, a j i * MvPolynomial.map φ (P i) := by
    apply MvPolynomial.map_injective b hb
    simpa only [map_pow,map_sum,map_mul,MvPolynomial.map_map,comm] using cert j
  have he := congrArg ((eval z).comp (MvPolynomial.map s)) h
  simp only [RingHom.comp_apply,map_pow,map_sum,map_mul,MvPolynomial.map_map,hz,
    mul_zero,Finset.sum_const_zero] at he
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero he)).resolve_left hd

end Q484.Crystal


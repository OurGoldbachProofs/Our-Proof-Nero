import Q484.Crystal.TraceTransportOpen

namespace Q484.Crystal
variable {S L M : Type*} [CommRing S]

theorem trace_transport_overlap_points (I : Ideal S) (nil : ∀ r ∈ I, IsNilpotent r)
    (W : WeierstrassCurve.Affine S) (q : ℕ) (x y z : S) (h : y*z = 1)
    (X Y : L → S) (T Z : M → S)
    (left : ∀ i, W.Equation (X i) (Y i) ∧
      Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (x^q) ∧
      Ideal.Quotient.mk I (Y i) = Ideal.Quotient.mk I (y^q))
    (right : ∀ j, pdInfinityEq W (T j) (Z j) = 0 ∧
      Ideal.Quotient.mk I (T j) = Ideal.Quotient.mk I ((x*z)^q) ∧
      Ideal.Quotient.mk I (Z j) = Ideal.Quotient.mk I (z^q)) :
    ∃ U V D : L ⊕ M → S, (∀ i, W.Equation (U i) (V i)) ∧
      (∀ i, V i * D i = 1) ∧ (∀ i j, U j - U i ∈ I) ∧ (∀ i j, V j - V i ∈ I) ∧
      (∀ i, U (.inl i) = X i ∧ V (.inl i) = Y i) ∧
      (∀ j, U (.inr j) * D (.inr j) = T j ∧ D (.inr j) = Z j) := by
  have hz : z*y = 1 := (mul_comm _ _).trans h
  choose A ha using fun i => trace_transport_open_pow I nil W q x y z (X i) (Y i)
    h (left i).1 (left i).2.1 (left i).2.2
  have lift (j : M) : ∃ b : S, Z j * b = 1 ∧
      Ideal.Quotient.mk I b = Ideal.Quotient.mk I (y^q) := by
    apply trace_transport_open_lift I nil
    rw [(right j).2.2, ← map_mul, ← mul_pow, hz, one_pow, map_one]
  choose B hb using lift
  let U : L ⊕ M → S := Sum.elim X (fun j => T j * B j)
  let V : L ⊕ M → S := Sum.elim Y B
  let D : L ⊕ M → S := Sum.elim A Z
  have hu (i : L ⊕ M) : Ideal.Quotient.mk I (U i) = Ideal.Quotient.mk I (x^q) := by
    cases i with
    | inl i => exact (left i).2.1
    | inr j =>
      change Ideal.Quotient.mk I (T j * B j) = _
      rw [map_mul, (right j).2.1, (hb j).2, ← map_mul, ← mul_pow, mul_assoc, hz, mul_one]
  have hv (i : L ⊕ M) : Ideal.Quotient.mk I (V i) = Ideal.Quotient.mk I (y^q) := by
    cases i with
    | inl i => exact (left i).2.2
    | inr j => exact (hb j).2
  refine ⟨U,V,D,?_,?_,?_,?_,fun i => ⟨rfl,rfl⟩,?_⟩
  · rintro (i | j)
    · exact (left i).1
    · exact (trace_transport_open_reverse W (T j) (Z j) (B j) (hb j).1).mp (right j).1
  · rintro (i | j)
    · exact (ha i).1
    · exact (mul_comm (B j) (Z j)).trans (hb j).1
  · intro i j
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,hu,hu,sub_self]
  · intro i j
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,hv,hv,sub_self]
  · intro j
    refine ⟨?_,rfl⟩
    change T j * B j * Z j = T j
    rw [mul_assoc,mul_comm (B j), (hb j).1,mul_one]

end Q484.Crystal

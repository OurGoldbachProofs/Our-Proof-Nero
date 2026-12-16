import Q473Plus.Exact.RealizationPlane

namespace Q473Plus.Exact.Words

variable {n : ℕ} {A : Type*} [AddCommGroup A]

theorem depth_index (p t : ℕ) [NeZero p] (hn : 0 < n)
    (f : A →+ (((i : Fin n) → ZMod (p ^ rowDepth (t / n) n (t % n) i.val)) ×
      ((j : Fin n) → ZMod (p ^ colDepth (t / n) (t % n) j.val))))
    (sur : Function.Surjective f) :
    f.ker.index = p ^ (2*t) := by
  have e := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv
  rw [show f.ker.index = _ from e, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card,
    Finset.prod_pow_eq_pow_sum, ← pow_add]
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, total_depth n t hn]

variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K] [Finite K]

/-- The lattice-index formula with the two residue maps specified. The kernel
condition identifies the actual integral readout on the deep lattice. -/
theorem word_index (f : R →+* K) (sur : Function.Surjective f)
    (p : R) (hp : f p = 0) (hne : p ≠ 0) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (h : ℕ)
    (ht : n ≤ r * 2 ^ h)
    (D J : AddSubgroup A) (hD : J ≤ D) (dep : D.index = Nat.card K ^ (2*(r*2^h)))
    (red : A →+ ((Fin n → K) × (Fin n → K))) (rs : Function.Surjective red)
    (norm : D →+ ((Fin n → K) × (Fin n → K))) (ns : Function.Surjective norm)
    (deep : ∀ x ∈ D, red x = 0)
    (image_eq : ∀ first last middle : Fin n, first.val = 0 → last.val = n - 1 →
      middle.val = (n + 1) / 2 - 1 → ∀ x : D, x.val ∈ J ↔
        integralImage f p ((r * 2 ^ h) / n) ((r * 2 ^ h) % n) first last middle (norm x)) :
    ∃ first last middle : Fin n, first.val = 0 ∧ last.val = n - 1 ∧
      middle.val = (n + 1) / 2 - 1 ∧
      J.relIndex ((planeMap first last middle).range.comap red) =
        Nat.card K ^ (2*(r*2^h) - (2*n-2) + w h) := by
  obtain ⟨first,last,middle,H,hf,hl,hm,mem,card⟩ :=
    integral_word f sur p hp hne bits period hq cop hu hun hr frac h
  have hn := (denominator hq hu hun cop frac).2
  have ne : middle ≠ last := by
    intro e
    rw [e] at hm
    omega
  have eq : J.addSubgroupOf D = H.comap norm := by
    ext x
    exact (image_eq first last middle hf hl hm x).trans (mem (norm x)).symm
  refine ⟨first,last,middle,hf,hl,hm,?_⟩
  apply twisted_index _ hD (Nat.card K) (r*2^h) (w h) Nat.card_pos ht _ dep
  · change (J.addSubgroupOf D).index = _
    rw [eq, pullback_index norm ns]
    exact card
  · intro x hx
    change red x ∈ (planeMap first last middle).range
    rw [deep x (hD hx)]
    exact AddSubgroup.zero_mem _
  · rw [pullback_index red rs, plane_index K first last middle ne]

end Q473Plus.Exact.Words

import Mathlib

namespace Q484.Crystal

open DividedPowers

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {I : Ideal R} {J : Ideal S} {L : Ideal T}

/-- On an extended ideal, the identity of the lifting algebra satisfies
the relative PD envelope universal property. -/
theorem relativePDEnvelope (h : DividedPowers I) (k : DividedPowers J)
    (f : R →+* S) (hj : J = I.map f) (hf : h.IsDPMorphism k f)
    (l : DividedPowers L) (g : S →+* T) (hg : h.IsDPMorphism l (g.comp f)) :
    ∃! u : DPMorphism k l, u.toRingHom = g := by
  have hu := IsDPMorphism.of_comp h k l f g hj hf hg
  refine ⟨DPMorphism.mk' hu, rfl, ?_⟩
  intro v hv
  apply DFunLike.coe_injective
  exact congrArg (fun q : S →+* T => (q : S → T)) hv

theorem inducedPD_unique (h : DividedPowers I) (k k' : DividedPowers J)
    (f : R →+* S) (hj : J = I.map f) (hf : h.IsDPMorphism k f)
    (hf' : h.IsDPMorphism k' f) : k = k' := by
  have eq := IsDPMorphism.of_comp h k k' f (RingHom.id S) hj hf hf'
  exact DividedPowers.ext k k' (fun n _ hx => eq.map_dpow (n := n) hx)

private theorem principalPD_aux (h : DividedPowers I) (p : R) (hp : I = Ideal.span {p})
    (f : R →+* S) (n : ℕ) (a b : S) (hab : a * f p = b * f p) :
    a ^ n * f (h.dpow n p) = b ^ n * f (h.dpow n p) := by
  by_cases hn : n = 0
  · simp [hn]
  have hmem : p ∈ I := hp.symm ▸ Ideal.subset_span (Set.mem_singleton p)
  have hd : p ∣ h.dpow n p := Ideal.mem_span_singleton.mp
    ((le_of_eq hp : I ≤ Ideal.span {p}) (h.dpow_mem hn hmem))
  obtain ⟨c, hc⟩ := hd
  have he : a ^ n * f p = b ^ n * f p := by
    obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow a b n
    apply sub_eq_zero.mp
    rw [← sub_mul, hd, mul_right_comm, sub_mul, hab, sub_self, zero_mul]
  rw [hc, map_mul, ← mul_assoc, ← mul_assoc, he]

/-- No cancellation by p is used. This applies in particular to the
affine lifting rings modulo p^a of the comparison in line 2665. -/
theorem principalPD_exists (h : DividedPowers I) (p : R) (hp : I = Ideal.span {p})
    (f : R →+* S) (hj : J = I.map f) :
    ∃ k : DividedPowers J, h.IsDPMorphism k f := by
  classical
  have hmem : p ∈ I := by rw [hp]; exact Ideal.subset_span (Set.mem_singleton p)
  have he : J = Ideal.span {f p} := by rw [hj, hp, Ideal.map_span, Set.image_singleton]
  have rep : ∀ x ∈ J, ∃ a, x = a * f p := by
    intro x hx
    rw [he, Ideal.mem_span_singleton] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, ha.trans (mul_comm _ _)⟩
  let γ (n : ℕ) (x : S) := if hx : x ∈ J then
    (rep x hx).choose ^ n * f (h.dpow n p) else 0
  have val (n : ℕ) (a : S) : γ n (a * f p) = a ^ n * f (h.dpow n p) := by
    have ha : a * f p ∈ J := by
      rw [he, Ideal.mem_span_singleton]
      exact dvd_mul_left _ _
    unfold γ
    rw [dite_eq_left ha]
    exact principalPD_aux h p hp f n _ _ (rep _ ha).choose_spec.symm
  have compat (n : ℕ) (x : R) (hx : x ∈ I) : γ n (f x) = f (h.dpow n x) := by
    rw [hp, Ideal.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [mul_comm p, map_mul, val, h.dpow_mul hmem, map_mul, map_pow]
  have mem {n : ℕ} {x : S} (hn : n ≠ 0) (hx : x ∈ J) : γ n x ∈ J := by
    obtain ⟨a, rfl⟩ := rep x hx
    rw [val, hj]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f (h.dpow_mem hn hmem))
  let k : DividedPowers J := {
    dpow := γ
    dpow_null := by intro n x hx; exact dite_eq_right hx
    dpow_zero := by
      intro x hx
      obtain ⟨a, rfl⟩ := rep x hx
      rw [val, pow_zero, h.dpow_zero hmem, map_one, one_mul]
    dpow_one := by
      intro x hx
      obtain ⟨a, rfl⟩ := rep x hx
      rw [val, pow_one, h.dpow_one hmem]
    dpow_mem := mem
    dpow_add := by
      intro n x y hx hy
      obtain ⟨a, rfl⟩ := rep x hx
      obtain ⟨b, rfl⟩ := rep y hy
      rw [← add_mul, val, add_pow, Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (f := fun i j => γ i (a * f p) * γ j (b * f p))]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hm := congrArg f (h.mul_dpow (m := i) (n := n-i) hmem)
      rw [Nat.add_sub_of_le hi', map_mul, map_mul, map_natCast] at hm
      rw [val, val]
      linear_combination -(a ^ i * b ^ (n-i)) * hm
    dpow_mul := by
      intro n a x hx
      obtain ⟨b, rfl⟩ := rep x hx
      rw [← mul_assoc, val, val, mul_pow, mul_assoc]
    mul_dpow := by
      intro m n x hx
      obtain ⟨a, rfl⟩ := rep x hx
      have hm := congrArg f (h.mul_dpow (m := m) (n := n) hmem)
      rw [map_mul, map_mul, map_natCast] at hm
      rw [val, val, val, pow_add]
      linear_combination (a ^ m * a ^ n) * hm
    dpow_comp := by
      intro m n x hn hx
      obtain ⟨a, rfl⟩ := rep x hx
      have ht := h.dpow_mem hn hmem
      obtain ⟨c, hc⟩ := rep _ (show f (h.dpow n p) ∈ J by
        rw [hj]; exact Ideal.mem_map_of_mem f ht)
      have ht' := compat m _ ht
      rw [hc, val] at ht'
      rw [val, hc, ← mul_assoc, val, mul_pow, mul_assoc, ht', h.dpow_comp hn hmem,
        map_mul, map_natCast, val, ← pow_mul, Nat.mul_comm n m]
      ring }
  exact ⟨k, le_of_eq hj.symm, fun {n} x hx => compat n x hx⟩

end Q484.Crystal

import Q473Plus.Volume.PartialBoundary

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [IsDomain S] {d : ℕ}

theorem crossing_divisibility (z : Fin d → S) (s : Finset (Fin d))
    (hp : ∀ j ∈ s, Prime (z j))
    (hd : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ¬ z j ∣ z k)
    (m : ℕ) (a : S) (ha : ∀ j ∈ s, z j ^ m ∣ a) :
    (∏ j ∈ s, z j) ^ m ∣ a := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨b, rfl⟩ := ha i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi, mul_pow]
    apply mul_dvd_mul_left
    apply ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    intro j hj
    have hj' : j ∈ insert i s := Finset.mem_insert_of_mem hj
    apply (hp j hj').pow_dvd_of_dvd_mul_left m _ (ha j hj')
    intro h
    exact hd j hj' i (Finset.mem_insert_self _ _) (by rintro rfl; contradiction)
      ((hp j hj').dvd_of_dvd_pow h)

theorem canonical_crossing_extension [Algebra ℂ S] [IsLocalRing S]
    (D : Fin d → Derivation ℂ S S)
    (w : Fin d → Fin d → ℕ) (z : Fin d → S) (u : Fin d → Sˣ)
    (hz : ∀ j, D j (z j) = 1) (ho : ∀ j k, k ≠ j → D j (z k) = 0)
    (hm : ∀ j, IsLocalRing.residue S (z j) = 0)
    (hw : (Matrix.of fun i j => (w i j : ℤ)).det ≠ 0)
    (s : Finset (Fin d))
    (smooth : ∀ j ∉ s, toricCoordinates w z (fun k => ↑(u k)) j = z j)
    (hp : ∀ j ∈ s, Prime (z j))
    (m : ℕ) (a : S) (ha : ∀ j ∈ s, z j ^ m ∣ a) :
    (∏ i ∈ s, toricCoordinates w z (fun k => ↑(u k)) i) ^ m ∣
      (Matrix.of fun i j => D j (toricCoordinates w z (fun k => ↑(u k)) i)).det ^ m * a := by
  have hd : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ¬ z j ∣ z k := by
    intro j _ k _ hjk h
    obtain ⟨t, ht⟩ := h
    have he := hz k
    rw [ht, (D k).leibniz, ho k j hjk, smul_zero, add_zero, smul_eq_mul] at he
    have hr := congrArg (IsLocalRing.residue S) he
    rw [map_mul, hm, zero_mul, map_one] at hr
    exact zero_ne_one hr
  obtain ⟨b, hb⟩ := partial_boundary_power D w z u hz ho hm hw s smooth m
  obtain ⟨y, hy⟩ := crossing_divisibility z s hp hd m a ha
  refine ⟨(b : S) ^ m * y, ?_⟩
  rw [hy, ← mul_assoc, hb, mul_assoc]

end Q473Plus.Volume.Cartier

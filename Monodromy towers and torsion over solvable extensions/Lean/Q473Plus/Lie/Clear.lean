import Q473Plus.Lie.Noetherian

namespace Q473Plus.Lie.Greenberg

theorem natPadic {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ¬ (p : ℤ_[p]) ^ (n+1) ∣ (n : ℤ_[p]) := by
  intro h
  have ht := map_dvd (PadicInt.toZModPow (p := p) (n+1)) h
  rw [map_pow,map_natCast,map_natCast,← Nat.cast_pow,ZMod.natCast_self,zero_dvd_iff,
    ZMod.natCast_eq_zero_iff] at ht
  have hle := Nat.le_of_dvd hn ht
  have hl : n+1 < p^(n+1) := Nat.lt_pow_self hp.out.one_lt
  exact hl.not_ge (hle.trans (Nat.le_succ n))

theorem clear_uniform {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B]
    (hm : ∀ a ∈ M, ∃ n : ℕ, 0 < n ∧ a = n)
    {I : Type*} {X : I → Type*} (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (ev : ∀ i, A →+* (X i → ℤ_[p i])) (F : Set A) (a : A)
    (ha : algebraMap A B a ∈ rational (algebraMap A B) F) :
    ∃ c : ℕ, ∀ i, ∃ u : ℤ_[p i], ¬ (p i : ℤ_[p i])^(c+1) ∣ u ∧
      (fun x => u * ev i a x) ∈ Ideal.span (ev i '' F) := by
  rw [rational,← Ideal.map_span,IsLocalization.algebraMap_mem_map_algebraMap_iff M B] at ha
  obtain ⟨d,hd,ha⟩ := ha
  obtain ⟨n,hn,rfl⟩ := hm d hd
  refine ⟨n,fun i => ⟨n,natPadic hn,?_⟩⟩
  have h := Ideal.mem_map_of_mem (ev i) ha
  rw [Ideal.map_span,map_mul,map_natCast] at h
  exact h

end Q473Plus.Lie.Greenberg

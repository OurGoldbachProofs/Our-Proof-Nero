import Q484.Signed.CMFreeMarks

namespace Q484.Signed
open Q484.Rank

theorem cm_physical_free {I : Type*} {ι : I → Type*} {G : Type*} [AddCommGroup G]
    (P : (Σ i, ι i) → G)
    (hP : LinearIndependent ℚ (fun a => rationalTensor G (P a))) :
    (∀ a b, ∀ m : ℕ, 0 < m → m • (P a + P b) ≠ 0) ∧
    (∀ a b : Σ i, ι i, a.1 ≠ b.1 → ∀ m : ℕ, 0 < m → m • P b ≠ m • P a) := by
  refine ⟨fun a b => cm_free_marks P hP a b _ (.inr (.inr rfl)),?_⟩
  intro a b hab m hm e
  have hz : rationalTensor G (P b - P a) = 0 :=
    (rationalTensor_eq_zero_iff _).mpr
      ⟨(m : ℤ), Int.ofNat_ne_zero.mpr hm.ne', by
        have h : m • (P b - P a) = 0 := by rw [smul_sub,e,sub_self]
        simpa using h⟩
  rw [map_sub,sub_eq_zero] at hz
  exact hab (congrArg Sigma.fst (hP.injective hz.symm))

theorem cm_physical_source {I : Type*} {ι : I → Type*} {G : Type*} [AddCommGroup G]
    {A : I → Type*} [∀ i, AddCommGroup (A i)]
    (v : ∀ i, ι i → A i) (f : ∀ i, A i →+ G)
    (hP : LinearIndependent ℚ (fun a : Σ i, ι i => rationalTensor G (f a.1 (v a.1 a.2)))) :
    ∀ i, LinearIndependent ℚ (fun j => rationalTensor (A i) (v i j)) := by
  intro i
  apply LinearIndependent.of_comp ((f i).toIntLinearMap.baseChange ℚ)
  exact hP.comp (fun j => (⟨i,j⟩ : Σ i, ι i)) (by
    intro a b h
    simpa using h)

end Q484.Signed

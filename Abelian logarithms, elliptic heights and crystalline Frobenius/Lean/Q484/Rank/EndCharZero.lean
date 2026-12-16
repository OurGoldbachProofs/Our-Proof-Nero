import Q484.Rank.FaithfulRows
import Q484.Rank.Milne

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

private theorem point_scalar_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {v : V} (hv : v ≠ 0) {a b : ℚ} (h : a • v = b • v) : a = b := by
  apply sub_eq_zero.mp
  exact (smul_eq_zero.mp (show (a - b) • v = 0 by rw [sub_smul, h, sub_self])).resolve_right hv

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]

theorem endRing_charZero [Nontrivial (A.pointsOver K)]
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : A.pointsOver K => n • z)) :
    CharZero (endRing A K) := by
  have hone : (1 : endRing A K) ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : A.pointsOver K)
    exact fun h => hx (congrArg (fun s : endRing A K => s.val x) h)
  have hu := endRing_tensor_ne_zero A K hsurj 1 hone
  constructor
  intro m n h
  have he := congrArg (rationalTensor (endRing A K)) h
  rw [← nsmul_one, ← nsmul_one n, map_nsmul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n] at he
  have eq : (m : ℚ) = n := point_scalar_eq hu he
  exact_mod_cast eq

/-- The descent input says that an additive factor of multiplication
through a rational isogeny is induced by a rational group morphism. -/
theorem endRing_inverse
    (hiso : ∀ s : endRing A K, s ≠ 0 → Function.Surjective s.val ∧ Finite s.val.ker)
    (hdesc : ∀ s : endRing A K, s ≠ 0 → ∀ (u : AddMonoid.End (A.pointsOver K)) (n : ℕ),
      (∀ x, u (s.val x) = n • x) → u ∈ endRing A K) :
    ∀ s : endRing A K, s ≠ 0 → ∃ (t : endRing A K) (n : ℕ), 0 < n ∧
      s * t = n • (1 : endRing A K) ∧ t * s = n • (1 : endRing A K) := by
  intro s hs
  obtain ⟨hsurj, hfin⟩ := hiso s hs
  let _ : Finite s.val.ker := hfin
  obtain ⟨n, u, hn, hu⟩ := inverse_multiple s.val hsurj
  refine ⟨⟨u, hdesc s hs u n hu⟩, n, hn, ?_, ?_⟩
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change s.val (u (s.val x)) = n • s.val x
    exact (congrArg s.val (hu x)).trans (map_nsmul s.val n x)
  · apply Subtype.ext
    apply AddMonoidHom.ext
    exact hu

end Q484.Rank

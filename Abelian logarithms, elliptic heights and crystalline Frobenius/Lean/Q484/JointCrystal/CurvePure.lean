import Q484.JointCrystal.CurvePureOpen

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] primeFact

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]

private theorem columnAction (E : WeierstrassCurve.Affine K) (p : Nat.Primes)
    (b : killedBy p.val (Point (E.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (g : L ≃ₐ[K] L) (A : Mat2 (ZMod p.val))
    (compare : ∀ j : Fin 2,
      ellipticColumn E p b g (if j = 0 then (1,0) else (0,1)) = (A 0 j,A 1 j))
    (S : Mat2 (ZMod p.val)) : ellipticColumns E p b g S = A * S := by
  have h₀ := compare 0
  have h₁ := compare 1
  simp only [ite_true, one_ne_zero, ite_false] at h₀ h₁
  ext i j
  have decomp : (S 0 j, S 1 j) = S 0 j • ((1,0) : ZMod p.val × ZMod p.val) +
      S 1 j • ((0,1) : ZMod p.val × ZMod p.val) := by
    apply Prod.ext <;> simp
  simp only [ellipticColumns, Matrix.of_apply, decomp, map_add, map_smul,
    h₀, h₁, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [mul_comm] <;> ring

theorem curvePure (E D : WeierstrassCurve.Affine K)
    (b : ∀ p : Nat.Primes, killedBy p.val (Point (E.baseChange L)) ≃+
      (ZMod p.val × ZMod p.val))
    (c : ∀ p : Nat.Primes, killedBy p.val (Point (D.baseChange L)) ≃+
      (ZMod p.val × ZMod p.val))
    (r s : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (image : (IsOpen (Set.range r) ∧ ∀ g h, s g * s h = s h * s g) ∨
      ∃ t : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]),
        IsOpen (Set.range t) ∧ ∀ g p, (t g p).val = (r g p,s g p))
    (hr : ∀ p g, ∀ j : Fin 2,
      ellipticColumn E p (b p) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (r g p)).val 0 j,(glReduction p.val (r g p)).val 1 j))
    (hs : ∀ p g, ∀ j : Fin 2,
      ellipticColumn D p (c p) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (s g p)).val 0 j,(glReduction p.val (s g p)).val 1 j)) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, (2 : ZMod p.val) ≠ 0 →
      ∀ A : Mat2 (ZMod p.val), A.det = 1 → ∃ g : L ≃ₐ[K] L,
        ∀ S T : Mat2 (ZMod p.val),
          (ellipticColumns E p (b p) g S, ellipticColumns D p (c p) g T) = (A * S,T) := by
  have h : ∀ᶠ p : Nat.Primes in Filter.cofinite, (2 : ZMod p.val) ≠ 0 →
      ∀ A : Mat2 (ZMod p.val), A.det = 1 →
      ∃ g, (glReduction p.val (r g p)).val = A ∧ glReduction p.val (s g p) = 1 := by
    rcases image with ⟨ho,hc⟩ | ⟨t,ho,ht⟩
    · exact cmOpenPure r s ho hc
    filter_upwards [jointOpenPure t ho] with p hp
    intro _ A ha
    obtain ⟨g,hg⟩ := hp A ha
    rw [ht] at hg
    exact ⟨g,hg⟩
  filter_upwards [h] with p hp
  intro h2 A ha
  obtain ⟨g,hg,hg'⟩ := hp h2 A ha
  refine ⟨g,?_⟩
  intro S T
  rw [columnAction E p (b p) g _ (hr p g) S, columnAction D p (c p) g _ (hs p g) T,
    hg,hg',Units.val_one,one_mul]

end Q484.JointCrystal


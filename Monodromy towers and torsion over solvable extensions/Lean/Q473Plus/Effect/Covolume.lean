import Q473.Polar.Bridge

namespace Q473Plus.Effect.Coleman

open Q473.Polar

/-- If bases of the integral scaled intersections correspond under the
    isometry of the original intersections, the Gram matrices obtained by
    clearing both denominators agree. Their determinant identity compares
    the two indices, without making a choice of Haar measure. -/
theorem scaled_indices {I : Type*} [Fintype I] [DecidableEq I]
    (A B G : Matrix I I ℝ) (hG : G.det ≠ 0) (p q : ℕ)
    (h : (q : ℝ) ^ 2 • (A.transpose * G * A) =
        (p : ℝ) ^ 2 • (B.transpose * G * B)) :
    |A.det| * (q : ℝ) ^ Fintype.card I =
      |B.det| * (p : ℝ) ^ Fintype.card I := by
  have he := congrArg Matrix.det h
  simp only [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose] at he
  have hsq : (|A.det| * (q : ℝ) ^ Fintype.card I) ^ 2 =
      (|B.det| * (p : ℝ) ^ Fintype.card I) ^ 2 := by
    apply mul_right_cancel₀ hG
    rw [mul_pow, mul_pow, sq_abs, sq_abs, ← pow_mul, ← pow_mul,
      Nat.mul_comm (Fintype.card I) 2, pow_mul, pow_mul]
    convert he using 1 <;> ring
  nlinarith [abs_nonneg A.det, abs_nonneg B.det,
    show 0 ≤ |A.det| * (q : ℝ) ^ Fintype.card I by positivity,
    show 0 ≤ |B.det| * (p : ℝ) ^ Fintype.card I by positivity]

noncomputable def relativeVolume {i P : ℕ} (D : IntersectionCoordinates i) (s : PolarPrime P) :=
  ((intersectionLattice s.p D.j D.Z).index : ℝ) / (s.p : ℝ) ^ (4*i)

theorem relativeVolume_eq {i P : ℕ} (D : IntersectionCoordinates i)
    (s t : PolarPrime P) (A B G : Matrix (Fin (4*i)) (Fin (4*i)) ℝ)
    (hG : G.det ≠ 0)
    (ha : ((intersectionLattice s.p D.j D.Z).index : ℝ) = |A.det|)
    (hb : ((intersectionLattice t.p D.j D.Z).index : ℝ) = |B.det|)
    (h : (t.p : ℝ) ^ 2 • (A.transpose * G * A) =
        (s.p : ℝ) ^ 2 • (B.transpose * G * B)) :
    relativeVolume D s = relativeVolume D t := by
  have hs := s.prime.pos
  have ht := t.prime.pos
  unfold relativeVolume
  rw [ha, hb, div_eq_div_iff (by positivity) (by positivity)]
  simpa using scaled_indices A B G hG s.p t.p h

theorem marked_of_gram {i P : ℕ} (D : IntersectionCoordinates i)
    {V Y : Type*} [NormedAddCommGroup V] [Module ℚ V] (L : AddSubgroup V) (r : ℝ)
    (point : PolarPrime P → Y)
    (matching : ∀ s t, point s = point t →
      ∃ F : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V),
        (∀ x, ∑ j, ‖F x j‖ ^ 2 = ∑ j, ‖x j‖ ^ 2) ∧
        (∀ x : Fin 4 → V, (∀ a, x a ∈ L) → ∀ j, (s.p * t.p) • F x j ∈ L) ∧
        ((Submodule.pi Set.univ (fun _ : Fin 4 => shortSpan L r)).map F.toLinearMap =
          Submodule.pi Set.univ (fun _ : Fin 4 => shortSpan L r) →
          ∃ A B G : Matrix (Fin (4*i)) (Fin (4*i)) ℝ, G.det ≠ 0 ∧
            ((intersectionLattice s.p D.j D.Z).index : ℝ) = |A.det| ∧
            ((intersectionLattice t.p D.j D.Z).index : ℝ) = |B.det| ∧
            (t.p : ℝ) ^ 2 • (A.transpose * G * A) =
              (s.p : ℝ) ^ 2 • (B.transpose * G * B))) :
    Nonempty (MarkedIntersections Y L i P r) := by
  refine ⟨⟨D, point, relativeVolume D, 1, one_pos, ?_, ?_⟩⟩
  · intro s
    have hs := s.prime.pos
    rw [mul_one, relativeVolume]
    field_simp
  · intro s t he
    obtain ⟨F, hf, hc, h⟩ := matching s t he
    refine ⟨F, hf, hc, ?_⟩
    intro hstable
    obtain ⟨A,B,G,hG,ha,hb,hm⟩ := h hstable
    exact relativeVolume_eq D s t A B G hG ha hb hm

end Q473Plus.Effect.Coleman

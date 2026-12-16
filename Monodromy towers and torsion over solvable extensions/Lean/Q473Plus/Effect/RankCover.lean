import Q473Plus.Effect.RankCoordinates

namespace Q473Plus.Effect.RankTables

open Matrix
universe u v

variable {R : Type u} [Ring R] {k : ℕ}

structure MinimaData (b : Fin k → R) (M r : ℕ) (L : Type v) [AddCommGroup L]
    [Module R L] where
  μ : ℕ → ℝ
  positive : ∀ i < r, 0 < μ i
  mono : Monotone μ
  small : ∀ i, i + 1 < r → μ (i + 1) ≤ M * μ i
  a : ℕ
  volume : ℝ
  product : ℝ
  hv : 0 < volume
  minkowski : product ≤ (r : ℝ) ^ r * volume
  index : (↑(a + 1 : ℕ) : ℝ) * volume ≤ product
  T : Fin k × Fin r × Fin r → ℤ
  cramer : ∀ i, |(T i : ℝ) / (↑(a + 1 : ℕ) : ℝ)| * (volume * μ i.2.1.val) ≤
      (M : ℝ) * μ i.2.2.val * product
  j : L →+ (Fin r → ℤ)
  inj : Function.Injective j
  contains : ∀ z, (a + 1) • z ∈ j.range
  compat : ∀ i x, SmallGap.matrixOf T i *ᵥ j x = (a + 1) • j (b i • x)

structure SplitData (R : Type u) [Ring R] (r : ℕ) (L : Type v) [AddCommGroup L]
    [Module R L] where
  V : Type v
  [addV : AddCommGroup V]
  [modV : Module R V]
  π : L →ₗ[R] V
  t : V →+ L
  ht : ∀ v, π (t v) = v
  i : ℕ
  j : ℕ
  hi : i < r
  hj : j < r
  sum : i + j = r
  kerBasis : Nonempty (LinearMap.ker π ≃+ (Fin i → ℤ))
  quotBasis : Nonempty (V ≃+ (Fin j → ℤ))

attribute [instance] SplitData.addV SplitData.modV

theorem cover (b : Fin k → R) (tr : R →+ ℤ)
    (expansion : ∀ x : R, ∃ c : Fin k → ℤ, x = ∑ i, c i • b i)
    (cyclic : ∀ x y, tr (x * y) = tr (y * x))
    (Δ : ℕ) [NeZero Δ] (hd : (TraceDual.gram b tr).det.natAbs = Δ)
    (coeff : Fin k → Fin k → Fin k → ℤ)
    (mult : ∀ j i, b j * b i = ∑ k, coeff j k i • b k)
    (regular : ∀ j, tr (b j) = ∑ i, coeff j i i)
    (M : ℕ) (hM : 1 ≤ M)
    (branch : ∀ (r : ℕ) (L : Type v) [AddCommGroup L] [Module R L],
      Nonempty (L ≃+ (Fin r → ℤ)) →
      Nonempty (MinimaData b M r L) ∨ Nonempty (SplitData R r L)) :
    ∀ (fuel r : ℕ), r ≤ fuel → ∀ (L : Type v) [AddCommGroup L] [Module R L],
      Nonempty (L ≃+ (Fin r → ℤ)) →
      ∃ Y ∈ tables k M Δ fuel r, ∃ E : L ≃+ (Fin r → ℤ),
        ∀ i x, E (b i • x) = Y i *ᵥ E x := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro r hr L _ _ hb
    rcases branch r L hb with hp | hp
    · obtain ⟨p⟩ := hp
      have hm := SmallGap.from_minima p.μ hM p.positive p.mono p.small p.T
        p.volume p.product p.hv p.minkowski p.index p.cramer p.j.range p.contains
      obtain ⟨Y, hY, hE⟩ := SmallGap.cover p.T p.j p.inj (fun i x => b i • x) p.compat hm
      exact ⟨Y, of_small hY, hE⟩
    · obtain ⟨p⟩ := hp
      have hi := p.hi
      have hj := p.hj
      cases fuel with
      | zero => omega
      | succ n =>
        obtain ⟨A, hA, E, hE⟩ := ih n (Nat.lt_succ_self n) p.i (by omega)
          (LinearMap.ker p.π) p.kerBasis
        obtain ⟨B, hB, F, hF⟩ := ih n (Nat.lt_succ_self n) p.j (by omega) p.V p.quotBasis
        have hinj : Function.Injective (fun x : L => Δ • x) := by
          obtain ⟨G⟩ := hb
          intro x y he
          apply G.injective
          have hg := congrArg G he
          change G (Δ • x) = G (Δ • y) at hg
          rw [map_nsmul, map_nsmul] at hg
          exact BasisCertificate.cancel_scale hg
        have hT := joint_action p.sum b E F A B hE hF
        have hm := LargeGap.complete b tr expansion cyclic Δ hd coeff mult regular
          p.π p.t p.ht hinj (joint p.sum E F) (combine p.sum A B) hT
        obtain ⟨Y, hY, hG⟩ := LargeGap.cover b (joint p.sum E F) (combine p.sum A B) hT hm
        exact ⟨Y, of_large hi hj p.sum hA hB hY, hG⟩

end Q473Plus.Effect.RankTables
